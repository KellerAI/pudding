//! Shared utilities: files, spans and diagnostics, JSON, SHA-256, TOML.
pub mod files;
pub mod json;
pub mod profile;
pub mod sha256;
pub mod span;
pub mod toml_lite;
pub use json::{Json, JsonError};
pub use span::{Diagnostic, FileId, LineIndex, Severity, Span};
