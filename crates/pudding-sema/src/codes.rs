//! Stable diagnostic codes of the static semantics. Codes are never reused or renumbered.

macro_rules! codes {
    ($($name:ident = $code:literal, $text:literal;)*) => {
        $(#[doc = $text] pub const $name: &str = $code;)*
        /// Every code with a one-line description.
        pub const ALL: &[(&str, &str)] = &[$(($code, $text)),*];
        const NAMES: &[&str] = &[$(stringify!($name)),*];
    };
}

codes! {
    // Loading and linking.
    ENTRY_UNREADABLE = "E1000", "the entry cannot be read (an environment failure, not invalid source)";
    IMPORT_UNREADABLE = "E1001", "an imported file does not exist or cannot be read";
    PATH_ESCAPE = "E1002", "an import resolves to a file outside the module root";
    IMPORT_COLLISION = "E1003", "an import binds a name that is already bound to something else";
    DUPLICATE_NAME = "E1004", "two declarations with the same name in one scope";
    UNRESOLVED_NAME = "E1005", "a name that is not declared or not visible here";
    WRONG_KIND = "E1006", "a name of a different kind of declaration than required";
    INCLUSION_CYCLE = "E1007", "a model includes itself, directly or through others";
    INACTIVE_REFERENCE = "E1008", "a reference to a declaration that is not active in the selected design";
    ROOT_NOT_FOUND = "E1009", "the selected root model does not exist";
    SHADOWING = "E1010", "a name that hides another visible name";
    ROLE_CONFLICT = "E1011", "a role is bound to two implementations";
    ROLE_UNRESOLVED = "E1012", "no unique implementation for a required role";
    ROLE_INCOMPATIBLE = "E1013", "an implementation that does not fit its role";
    ROLE_CYCLE = "E1014", "roles bound to each other without a concrete implementation";
    INHERITANCE_CYCLE = "E1015", "an entity is its own ancestor";
    INVALID_PARENT = "E1016", "a parent that cannot be extended by this entity";
    MISSING_REALIZATION = "E1017", "a concrete owner lacks a declaration for an abstract slot";
    SLOT_MISMATCH = "E1018", "a realization or override whose signature differs from its slot";
    REDEFINITION = "E1019", "a concrete or opaque member of a parent declared again";
    OVERRIDE = "E1020", "`override` missing, or without an action to override";
    SEAL_VIOLATED = "E1021", "a declaration outside a complete list";
    DEFINITION_CYCLE = "E1022", "a definition that depends on itself";
    FINAL_PARENT = "E1023", "an entity that extends a `final` one";

    // Placement and form of declarations.
    MISPLACED = "E2001", "a declaration that its scope does not admit";
    ABSTRACT_OWNER = "E2002", "an abstract declaration in an owner that is not abstract";
    ATTRIBUTE_FORM = "E2003", "an attribute without a right side, or an abstract one with it";
    METHOD_BODY = "E2004", "a concrete action without a body";
    RECEIVER_PARAMETER = "E2005", "`self` missing, repeated or not allowed in a parameter list";
    UNNAMED_CLAIM = "E2006", "a file, model or entity claim without a name";
    ACCESS_MODIFIER = "E2007", "an access modifier on a claim or `given`";
    STATIC_MODIFIER = "E2008", "`static` outside an entity";
    SET_PARAMETER = "E2009", "a `Set` parameter on an attribute";
    EVIDENCE_FORM = "E2010", "malformed evidence";
    INVENTORY_ROW = "E2011", "an inventory row outside its header";

    // Types and names in formulas.
    TYPE_MISMATCH = "E2101", "incompatible types";
    NOT_BOOLEAN = "E2102", "a condition that is not Boolean";
    ARGUMENT_COUNT = "E2103", "wrong number of arguments";
    ARGUMENT_LIST = "E2104", "missing or superfluous parentheses";
    MARKER = "E2105", "a reference whose `~` differs from its declaration";
    NOT_A_VALUE = "E2106", "a name that does not denote a value or formula here";
    NO_RECEIVER = "E2107", "`self` where no object or model is current, or an instance member without one";
    RESULT_UNAVAILABLE = "E2108", "`result` where no result exists";
    BINDER = "E2109", "a binder form that is not allowed";
    RETURN_CLAUSE = "E2110", "a return clause that does not fit the action's result";
    BINDING = "E2111", "`binds` on a call without a result, or a repeated binding";
    CALL_TARGET = "E2112", "a call or selector whose target is not an action or effect of the right kind";
    FRAME_TARGET = "E2113", "a `changes` target that cannot be written";
    OUTSIDE_AMONG = "E2114", "an allowed pattern outside the `among` scope";
    BINDING_CYCLE = "E2115", "call bindings that need each other";
    CALL_CYCLE = "E2116", "required calls that lead back to the same action";
    GIVEN_SCOPE = "E2117", "a `given` read outside its declaring entity or model";
    LATE_VALUE = "E2118", "a restriction fixed at entry that mentions a later value";

    // Time.
    MISSING_MARKER = "E2201", "a declaration that depends on the world without `~`";
    EXTRA_MARKER = "E2202", "a declaration with `~` that does not depend on the world";
    NO_CHANGE = "E2203", "`enters` or `leaves` on a predicate that cannot change";
    UNANCHORED = "E2204", "a changing read in a step or event body without `before` or `after`";
    BOUNDARY_NOT_ALLOWED = "E2205", "`first`, `new`, `old`, a crossing or `generated` where it has no meaning";
    BEHAVIOR_NOT_ALLOWED = "E2206", "a behavioral formula that would shape the behavior it describes";
    NESTED_OBSERVATION = "E2207", "nested `old`, `new` in `old`, or nested temporal search";
    ENTRY_READ = "E2208", "an entry read that mentions a result, a binding or a new object";

    // Policy.
    INVALID_ISSUER = "E3001", "a grant from someone with no say over the pair, or for a private gate of another owner";
    THIRD_PARTY_BLOCK = "E3002", "a prohibition on unrelated actors and resources";
    TREE_FORM = "E3003", "`tree` outside an action's `blocks`";
    POLICY_TARGET = "E3004", "a policy or inventory target that does not fit the verb";
    GIVEN_POLICY = "E3005", "a policy target that is a `given`";
    GATE_NOT_ON_PATH = "E3006", "an `at` gate that does not lie on the way to every target";
    GATE_KIND = "E3007", "an `at` that names a fact, which has no gate";

    // Warnings.
    DORMANT_PATTERN = "W1001", "a policy pattern that names an inactive declaration";
    NEVER_NEW = "W2001", "`new(self)` in an instance postcondition is always false";
    PARTIAL_GRANT = "W3001", "a wildcard grant that cannot open some private gates";
    UNUSABLE_FRAME = "W3002", "a frame entry that nothing in the action's reach may change";
    UNUSABLE_BOUND = "W3003", "an entry of `invokes only` or `generates only` that is never authorized";
    REDUNDANT_GRANT = "W3004", "redundant-local-grant: a grant to those whom its owner admits anyway";
    CONDITION_WRITE = "W3005", "permission-condition-write: an actor may itself change what its own permission depends on";
    INEFFECTIVE_EXCEPTION = "W3006", "ineffective-exception: an exception that keeps nobody out";
    INEFFECTIVE_GRANT = "W3007", "ineffective-grant: a grant that opens no gate";
    ASSUMPTION_TARGET = "W2002", "an assumption on something that is not a constraint";
}

/// Every warning, with its code and a stable name: the word before the colon of its description if it
/// has one, otherwise that of its constant, as in `partial-grant`.
pub fn warnings() -> impl Iterator<Item = (&'static str, String)> {
    let word = |s: &&str| s.contains('-') && s.chars().all(|c| c.is_ascii_lowercase() || c == '-');
    let name = move |text: &'static str, constant: &str| {
        let given = text.split_once(':').map(|(w, _)| w).filter(word);
        given.map_or_else(|| constant.to_ascii_lowercase().replace('_', "-"), String::from)
    };
    let all = ALL.iter().zip(NAMES).filter(|((code, _), _)| code.starts_with('W'));
    all.map(move |((code, text), constant)| (*code, name(text, constant)))
}
