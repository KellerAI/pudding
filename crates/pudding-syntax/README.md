# pudding-syntax

Front end of Pudding v0.1: lexer with layout, recursive-descent parser, syntax tree, canonical printer.

```rust
parse(src, file) -> ParseResult { ast: Option<File>, diagnostics }  // `ast` is present iff there is no error
lex(src, file) -> LexResult { tokens, comments, blanks, diagnostics }
print(&File) -> String          // canonical; reparses to an equal tree
print_expr(&Expr), print_pattern(&Pattern)
visit::{Visitor, walk_*}        // read-only traversal
```

Lexical and layout errors are reported alone. After a syntax error the parser skips that statement and its indented lines and continues, so independent errors in one file are all reported. Nesting is limited (`E0115`), so no input can exhaust the stack.

## Syntax tree

`File.decls` is a list of `Decl { kind, notes, header, span }`. `Method.body` holds `Clause`s, which have the same shape; every other suite holds `Decl`s, which `Decl::members()` returns uniformly.

- `notes` has the `::` annotations of that node: child-aligned ones that close its suite, or the indented ones below a statement without a suite. Rows of grouped policies and direct inventories carry their own.
- `header` is the first logical line; `span` also covers suite and annotations.
- `==` ignores spans, comments, blank lines and redundant parentheses (`Expr::parenthesized`).
- `And` and `Or` are n-ary. Precedence, loosest first: `if` (right-associative), `or`, `and`, relational `invokes`, comparison, `before`/`after`, `!`. Quantifiers and temporal prefixes extend to the enclosing delimiter.
- A `Ref` is `root.member…` as written. Splitting declaration path from projection is the resolver's job. `Name.mutable` records the `~`.
- `pass` stays in the tree as `DeclKind::Pass` / `ClauseKind::Pass`.

The parser accepts what the grammar accepts, even when a context rule forbids it, so that the checker can explain the problem: unnamed claims at file, model or entity level, access modifiers on claims and `given`, `permits tree`, `for some unique self`, repeated or misplaced `self`, `exhaustive citation`, wildcard or missing arguments in supplied evidence, `Set` parameters on attributes, concrete actions without a suite, `fallible` together with `otherwise`, and declarations in the wrong kind of owner.

## Error codes

| Code | Meaning |
| --- | --- |
| E0001 | character that cannot appear outside a string or comment |
| E0002 | tab outside a comment or string |
| E0003 | string literal not closed on its line |
| E0004 | invalid JSON escape or raw control character in a string |
| E0005 | number that is zero, has a leading zero or is too large |
| E0006 | first declaration does not start at column one |
| E0007 | dedent to a column that no enclosing suite uses |
| E0008 | continuation of an incomplete line is not indented deeper |
| E0009 | parenthesis or bracket never closed |
| E0101 | a different token was expected |
| E0102 | an expression was expected |
| E0103 | reserved word used as a name |
| E0104 | `assumes` is not part of v0.1; use `ensures` with `:: assumption` |
| E0105 | a header without its indented suite |
| E0106 | indented lines under a statement that takes no suite |
| E0107 | annotation that is not last in its suite or has nothing to attach to |
| E0108 | `::` not followed by a known annotation form |
| E0109 | `if` after a return filter needs parentheses to be unambiguous |
| E0110 | relational `invokes` applied to something other than a selector |
| E0111 | comparison or observation suffix chained without parentheses |
| E0112 | `*` used as a value |
| E0113 | `private` or `guarded` on something that has no access boundary |
| E0114 | `pass` next to other statements |
| E0115 | nesting exceeds the supported depth |
| E0116 | line does not start a statement that is allowed here |
| E0117 | frame target is neither a `~` attribute nor a `new` location |
| E0118 | `method` is the old word for `action` |
| E0119 | `abstract` or `static` after `attribute`; modifiers stand before it |
| E0120 | `selects implementation R = C` is the old form of `uses C as R` |
| E0121 | `sometime` is the old word for `reachable` |
| E0122 | `reads`, `writes` or `changes` as if facts had access control |
| E0123 | `private` or `guarded` on an attribute; a fact has no access boundary |
| E0124 | `environment` where it is not the source of an invocation, a creation or an emission |

## Differences from `grammar.ebnf` and `syntax.py`

Rejected here, accepted there:

- `assumes` (Q4). It is no longer reserved, so it can be used as a name. The same holds for `method`, `selects` and `sometime` (D75, D77, D78). Each is recognized where no name can stand, to say how it is spelled now. One exception: `sometime(x)` at the start of a formula is always read as the old operator.
- A return clause with `where` and more than one readable `if` (Q16). `where P if Q if R` counts as ambiguous too. Parentheses resolve it.
- `pass` next to other statements, in a suite or at file level. The specification says to use it alone.
- Lone surrogate escapes in strings, which denote no Unicode text.
- Nesting beyond the depth limit, and line numbers beyond 64 bits.

Accepted here, rejected there:

- Continuation after any token that leaves a formula incomplete (`before`, `invokes`, `for all`, `~`, …) and inside any open delimiter, not only after the listed operators (Q16). A line may not start with a binary operator unless a delimiter is open.
- A quantifier colon at the end of a line in a state header (Q16). The lexer pairs each `for` with its colon, so the header's own colon still opens the suite.
- Bare `~name` in selectors and frames, as in `changes only ~paused()` (Q16).
- Tabs in comments and strings, and one leading byte order mark (Q16).

Line ends are LF or CRLF. A lone carriage return is an error, also in a comment, because many viewers would show the text after it as source.
