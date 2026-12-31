//! Finds, reads and parses source files. The directory of the entry file is the module root;
//! `imports a.b` names `a/b.pudding` beneath it. Files are identified by canonical path and
//! loaded once, so cycles of imports are harmless.

use crate::codes;
use pudding_syntax::ast::{DeclKind, File};
use pudding_util::{Diagnostic, FileId, Span};
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Component, Path, PathBuf};

pub const EXTENSION: &str = "pudding";
const MAIN: &str = "main.pudding";

/// File system access, so that sources can also come from memory.
pub trait SourceFs {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>>;
    /// Absolute path without links. Fails if nothing is there.
    fn canonicalize(&self, path: &Path) -> io::Result<PathBuf>;
    fn is_dir(&self, path: &Path) -> bool;
}

pub struct RealFs;
impl SourceFs for RealFs {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        std::fs::read(path)
    }
    fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        std::fs::canonicalize(path)
    }
    fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }
}

/// Sources by path, such as `main.pudding` and `store/ledger.pudding`.
#[derive(Clone, Debug, Default)]
pub struct MemoryFs {
    files: BTreeMap<PathBuf, Vec<u8>>,
    links: BTreeMap<PathBuf, PathBuf>,
}
impl MemoryFs {
    pub fn new<P: Into<PathBuf>, S: Into<String>>(files: impl IntoIterator<Item = (P, S)>) -> MemoryFs {
        let files = files.into_iter().map(|(p, s)| (normal(&p.into()), s.into().into_bytes())).collect();
        MemoryFs { files, links: BTreeMap::new() }
    }
    /// Make `path` a symbolic link.
    pub fn link(&mut self, path: impl Into<PathBuf>, target: impl Into<PathBuf>) {
        self.links.insert(normal(&path.into()), normal(&target.into()));
    }
}
impl SourceFs for MemoryFs {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files.get(&self.canonicalize(path)?).cloned().ok_or_else(|| io::ErrorKind::NotFound.into())
    }
    fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        let path = normal(path);
        let path = self.links.get(&path).cloned().unwrap_or(path);
        let found = self.files.contains_key(&path) || self.is_dir(&path);
        found.then_some(path).ok_or_else(|| io::ErrorKind::NotFound.into())
    }
    fn is_dir(&self, path: &Path) -> bool {
        let path = normal(path);
        self.files.keys().any(|f| f != &path && f.starts_with(&path))
    }
}

/// Resolve `.` and `..` without touching a file system.
fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir | Component::RootDir | Component::Prefix(_) => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(p) => out.push(p),
        }
    }
    out
}

/// A loaded source file, indexed by [`FileId`]. The entry is file 0.
#[derive(Clone, Debug)]
pub struct Source {
    /// Canonical location.
    pub path: PathBuf,
    /// Relative to the module root, with `/`.
    pub name: String,
    pub text: String,
}

pub(crate) struct Loaded {
    pub sources: Vec<Source>,
    /// By file. `None` after a syntax error.
    pub files: Vec<Option<File>>,
    /// The file each import resolves to, by the position of the import path.
    pub imports: HashMap<Span, FileId>,
    pub diagnostics: Vec<Diagnostic>,
}

pub(crate) fn load(fs: &dyn SourceFs, entry: &Path) -> Loaded {
    let mut l = Loaded { sources: vec![], files: vec![], imports: HashMap::new(), diagnostics: vec![] };
    let entry = if fs.is_dir(entry) { entry.join(MAIN) } else { entry.to_path_buf() };
    let unreadable = |e: &dyn std::fmt::Display| {
        Diagnostic::error(codes::ENTRY_UNREADABLE, Span::default(), format!("cannot read `{}`: {e}", entry.display()))
    };
    let path = match fs.canonicalize(&entry) {
        Ok(path) => path,
        Err(e) => {
            l.diagnostics.push(unreadable(&e));
            return l;
        }
    };
    let root = path.parent().map(Path::to_path_buf).unwrap_or_default();
    let mut ids: HashMap<PathBuf, FileId> = HashMap::new();
    if let Err(e) = l.add(fs, &root, path.clone(), &mut ids) {
        l.diagnostics.push(unreadable(&e));
        return l;
    }
    // Files are appended while we go through them.
    let mut next = 0;
    while next < l.files.len() {
        let imports: Vec<_> = l.files[next]
            .iter()
            .flat_map(|f| &f.decls)
            .filter_map(|d| match &d.kind {
                DeclKind::Import(i) => Some(i.path.clone()),
                _ => None,
            })
            .collect();
        next += 1;
        for path in imports {
            let mut wanted = root.clone();
            wanted.extend(path.segments.iter().map(|s| &s.text));
            wanted.set_extension(EXTENSION);
            let shown = relative(&root, &wanted);
            let missing = |e: &dyn std::fmt::Display| {
                Diagnostic::error(
                    codes::IMPORT_UNREADABLE,
                    path.span,
                    format!("cannot read `{shown}` for import `{path}`: {e}"),
                )
                .with_help("module paths start at the directory of the entry file")
            };
            let found = match fs.canonicalize(&wanted) {
                Ok(found) => found,
                Err(e) => {
                    l.diagnostics.push(missing(&e));
                    continue;
                }
            };
            if !found.starts_with(&root) {
                l.diagnostics.push(Diagnostic::error(
                    codes::PATH_ESCAPE,
                    path.span,
                    format!("import `{path}` leads outside the module root, to `{}`", found.display()),
                ));
                continue;
            }
            match l.add(fs, &root, found, &mut ids) {
                Ok(id) => {
                    l.imports.insert(path.span, id);
                }
                Err(e) => l.diagnostics.push(missing(&e)),
            }
        }
    }
    l
}

impl Loaded {
    fn add(
        &mut self,
        fs: &dyn SourceFs,
        root: &Path,
        path: PathBuf,
        ids: &mut HashMap<PathBuf, FileId>,
    ) -> io::Result<FileId> {
        if let Some(id) = ids.get(&path) {
            return Ok(*id);
        }
        let text = String::from_utf8(fs.read(&path)?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "the file is not valid UTF-8"))?;
        let id = FileId(self.sources.len() as u32);
        let parsed = pudding_syntax::parse(&text, id);
        self.diagnostics.extend(parsed.diagnostics);
        self.files.push(parsed.ast);
        self.sources.push(Source { name: relative(root, &path), path: path.clone(), text });
        ids.insert(path, id);
        Ok(id)
    }
}

fn relative(root: &Path, path: &Path) -> String {
    let path = path.strip_prefix(root).unwrap_or(path);
    path.iter().map(|p| p.to_string_lossy()).collect::<Vec<_>>().join("/")
}
