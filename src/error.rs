pub type Result<T> = std::result::Result<T, Error>;

/// Stable machine-readable category of a kernel rejection, emitted as the
/// `error_kind` field of the diag `error` event (and mirrored in its `kind`
/// field) so external harnesses can match semantic rejection categories
/// without parsing the human-readable message. Only kernel-origin
/// categories live here; elaborator-originated ones are the frontend's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrKind {
    /// A value's inferred type is not definitionally equal to the declared
    /// type (including argument and let-value mismatches).
    TypeMismatch,
    /// A constant was applied to the wrong number of universe levels.
    UniverseArity,
    /// A declaration reuses an already-declared name.
    DuplicateDeclaration,
    /// A declaration's universe parameter list repeats a name.
    DuplicateUniverseParameter,
    /// A universe level mentions a parameter not declared by the constant.
    UndeclaredUniverseParameter,
    /// A theorem's type is not a proposition (`Sort 0`).
    TheoremNotProp,
    /// A constructor field mentions the inductive negatively.
    NonPositive,
}

impl ErrKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            ErrKind::TypeMismatch => "type_mismatch",
            ErrKind::UniverseArity => "universe_arity",
            ErrKind::DuplicateDeclaration => "duplicate_declaration",
            ErrKind::DuplicateUniverseParameter => "duplicate_universe_parameter",
            ErrKind::UndeclaredUniverseParameter => "undeclared_universe_parameter",
            ErrKind::TheoremNotProp => "theorem_not_prop",
            ErrKind::NonPositive => "non_positive",
        }
    }
}

/// A checker error: a human-readable message plus, when the failure is one
/// of the semantic kernel categories, its stable `ErrKind` code.
#[derive(Debug, Clone)]
pub struct Error {
    pub message: String,
    pub kind: Option<ErrKind>,
}

impl Error {
    pub fn new(message: String) -> Self {
        Error {
            message,
            kind: None,
        }
    }

    pub fn kinded(kind: ErrKind, message: impl Into<String>) -> Self {
        Error {
            message: message.into(),
            kind: Some(kind),
        }
    }

    /// Prepend a prefix (typically a line-number decoration) to the message,
    /// keeping the category.
    pub fn with_prefix(mut self, prefix: &str) -> Self {
        let message = std::mem::take(&mut self.message);
        self.message = format!("{prefix}{message}");
        self
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Error {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kind_codes_are_stable() {
        assert_eq!(ErrKind::TypeMismatch.as_str(), "type_mismatch");
        assert_eq!(ErrKind::UniverseArity.as_str(), "universe_arity");
        assert_eq!(
            ErrKind::DuplicateDeclaration.as_str(),
            "duplicate_declaration"
        );
        assert_eq!(
            ErrKind::DuplicateUniverseParameter.as_str(),
            "duplicate_universe_parameter"
        );
        assert_eq!(
            ErrKind::UndeclaredUniverseParameter.as_str(),
            "undeclared_universe_parameter"
        );
        assert_eq!(ErrKind::TheoremNotProp.as_str(), "theorem_not_prop");
        assert_eq!(ErrKind::NonPositive.as_str(), "non_positive");
    }

    #[test]
    fn prefix_keeps_kind_and_display_is_message() {
        let err = Error::kinded(ErrKind::TypeMismatch, "type mismatch in f")
            .with_prefix("line 3: ");
        assert_eq!(err.kind, Some(ErrKind::TypeMismatch));
        assert_eq!(err.to_string(), "line 3: type mismatch in f");
        assert_eq!(Error::new("boom".to_string()).kind, None);
    }
}
