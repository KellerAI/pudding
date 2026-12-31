//! Stable diagnostic codes of the front end. Codes are never reused or renumbered.

macro_rules! codes {
    ($($name:ident = $code:literal, $text:literal;)*) => {
        $(#[doc = $text] pub const $name: &str = $code;)*
        /// Every code with a one-line description, in numeric order.
        pub const ALL: &[(&str, &str)] = &[$(($code, $text)),*];
    };
}

codes! {
    // Lexing and layout. When any of these is reported, parsing does not start.
    INVALID_CHARACTER = "E0001", "character that cannot appear outside a string or comment";
    TAB = "E0002", "tab outside a comment or string";
    UNTERMINATED_STRING = "E0003", "string literal not closed on its line";
    INVALID_STRING = "E0004", "invalid JSON escape or raw control character in a string";
    INVALID_NUMBER = "E0005", "number that is zero, has a leading zero or is too large";
    INDENTED_START = "E0006", "first declaration does not start at column one";
    BAD_DEDENT = "E0007", "dedent to a column that no enclosing suite uses";
    CONTINUATION_INDENT = "E0008", "continuation of an incomplete line is not indented deeper";
    UNCLOSED_DELIMITER = "E0009", "parenthesis or bracket never closed";

    // Parsing.
    UNEXPECTED_TOKEN = "E0101", "a different token was expected";
    EXPECTED_EXPRESSION = "E0102", "an expression was expected";
    RESERVED_WORD = "E0103", "reserved word used as a name";
    ASSUMES_RETIRED = "E0104", "`assumes` is not part of v0.1; use `ensures` with `:: assumption`";
    EXPECTED_SUITE = "E0105", "a header without its indented suite";
    UNEXPECTED_INDENT = "E0106", "indented lines under a statement that takes no suite";
    MISPLACED_ANNOTATION = "E0107", "annotation that is not last in its suite or has nothing to attach to";
    UNKNOWN_ANNOTATION = "E0108", "`::` not followed by a known annotation form";
    AMBIGUOUS_RETURN_FILTER = "E0109", "`if` after a return filter needs parentheses to be unambiguous";
    INVOKES_OPERAND = "E0110", "relational `invokes` applied to something other than a selector";
    CHAINED_OPERATOR = "E0111", "comparison or observation suffix chained without parentheses";
    WILDCARD_IN_EXPRESSION = "E0112", "`*` used as a value";
    ACCESS_NOT_ALLOWED = "E0113", "`private` or `guarded` on something that has no access boundary";
    PASS_NOT_ALONE = "E0114", "`pass` next to other statements";
    TOO_DEEP = "E0115", "nesting exceeds the supported depth";
    UNKNOWN_STATEMENT = "E0116", "line does not start a statement that is allowed here";
    FRAME_TARGET = "E0117", "frame target is neither a `~` attribute nor a `new` location";
    METHOD_RETIRED = "E0118", "`method` is the old word for `action`";
    ATTRIBUTE_MODIFIERS = "E0119", "`abstract` or `static` after `attribute`; modifiers stand before it";
    SELECTS_RETIRED = "E0120", "`selects implementation R = C` is the old form of `uses C as R`";
    SOMETIME_RETIRED = "E0121", "`sometime` is the old word for `reachable`";
    FACT_VERB = "E0122", "`reads`, `writes` or `changes` as if facts had access control";
    FACT_ACCESS = "E0123", "`private` or `guarded` on an attribute; a fact has no access boundary";
    ENVIRONMENT_POSITION = "E0124", "`environment` where it is not the source of an invocation, a creation or an emission";
}
