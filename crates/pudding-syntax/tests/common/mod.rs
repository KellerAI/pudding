#![allow(dead_code)]
use pudding_syntax::{ast::File, parse, print};
use pudding_util::FileId;
use std::path::PathBuf;

pub fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// `(name, source)` of every `.pudding` file directly in `dir`, sorted.
pub fn sources(dir: PathBuf) -> Vec<(String, String)> {
    let mut out: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "pudding"))
        .map(|p| (p.file_stem().unwrap().to_str().unwrap().to_string(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    out.sort();
    out
}

/// The specification's 29 examples. Other sources may be added to `examples/` later.
pub fn published() -> Vec<(String, String)> {
    let all = sources(examples_dir().join("spec"));
    assert_eq!(all.len(), 29);
    all
}

pub fn example(name: &str) -> String {
    std::fs::read_to_string(examples_dir().join(format!("{name}.pudding"))).unwrap()
}

pub fn migrated() -> Vec<(String, String)> {
    published()
        .into_iter()
        .map(|(name, _)| {
            let src = example(&name);
            (name, src)
        })
        .collect()
}

pub fn codes(src: &str) -> Vec<&'static str> {
    parse(src, FileId(0)).diagnostics.iter().map(|d| d.code).collect()
}

#[track_caller]
pub fn accept(src: &str) -> File {
    let result = parse(src, FileId(0));
    assert!(result.diagnostics.is_empty(), "{:#?}\n{src}", result.diagnostics);
    let ast = result.ast.expect("no errors, so there is a tree");
    round_trip(src, &ast);
    ast
}

/// Printing keeps the tree and every comment, and is a fixed point.
#[track_caller]
pub fn round_trip(src: &str, ast: &File) {
    let printed = print(ast);
    let again = parse(&printed, FileId(0));
    assert!(again.diagnostics.is_empty(), "{:#?}\nfrom:\n{src}\nprinted:\n{printed}", again.diagnostics);
    let again = again.ast.unwrap();
    assert!(again == *ast, "tree changed\nfrom:\n{src}\nprinted:\n{printed}");
    let texts = |f: &File| f.comments.iter().map(|c| c.text.clone()).collect::<Vec<_>>();
    assert_eq!(texts(&again), texts(ast), "comments changed\n{printed}");
    assert_eq!(print(&again), printed, "printing is not stable");
}

#[track_caller]
pub fn reject(src: &str, code: &str) {
    let result = parse(src, FileId(0));
    assert!(result.ast.is_none(), "accepted:\n{src}");
    assert_eq!(
        result.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
        [code],
        "{:#?}\n{src}",
        result.diagnostics
    );
}
