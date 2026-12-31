//! Front end of Pudding v0.1: lexer with layout, parser, syntax tree and canonical printer.
//!
//! ```
//! use pudding_syntax::{parse, print};
//! use pudding_util::FileId;
//!
//! let result = parse("entity Job:\n    pass\n", FileId(0));
//! assert!(result.diagnostics.is_empty());
//! assert_eq!(print(&result.ast.unwrap()), "entity Job:\n    pass\n");
//! ```

pub mod ast;
pub mod codes;
mod lexer;
mod parser;
mod printer;
mod token;
pub mod visit;

pub use lexer::{lex, LexResult};
pub use parser::{parse, ParseResult};
pub use printer::{print, print_expr, print_pattern};
pub use token::{Comment, Kw, Tok, Token};
