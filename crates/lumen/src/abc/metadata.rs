//! Compiler-emitted metadata classification.
//!
//! The ASC compiler stamps position markers (`__go_to_definition_help`,
//! `__go_to_ctor_definition_help`) onto traits so IDE navigation can find the source
//! location. These are rebuild noise, not program semantics, so the diff and decompiler
//! paths treat them differently from any other metadata. The whitelist is deliberately
//! conservative: a marker entry carrying unexpected keys stays semantic.

/// The two compiler position markers, shared by the ASC evaluator (which emits them) and
/// the consumers above (which fold or skip them).
pub const GO_TO_DEFINITION_HELP: &str = "__go_to_definition_help";
pub const GO_TO_CTOR_DEFINITION_HELP: &str = "__go_to_ctor_definition_help";

/// Keys the compiler ever writes on a position marker.
pub const POSITION_KEYS: [&str; 2] = ["pos", "file"];

/// How a metadata entry relates to program semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetadataKind {
    /// A compiler position marker: safe to fold in diffs and hide in decompiled output.
    CompilerLocation,
    /// Anything else, including a marker with unexpected keys: semantic, always shown.
    Semantic,
}

impl MetadataKind {
    pub fn is_compiler_location(self) -> bool {
        self == Self::CompilerLocation
    }
}

/// Classifies one metadata entry by its resolved name and key strings. Only exact
/// marker names with a non-empty key set drawn entirely from `["pos", "file"]` count as
/// compiler locations; every other shape is semantic.
pub fn classify_metadata(name: &str, keys: &[&str]) -> MetadataKind {
    let marker = name == GO_TO_DEFINITION_HELP || name == GO_TO_CTOR_DEFINITION_HELP;
    let keys_known = !keys.is_empty() && keys.iter().all(|key| POSITION_KEYS.contains(key));
    if marker && keys_known {
        MetadataKind::CompilerLocation
    } else {
        MetadataKind::Semantic
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn markers_with_known_keys_are_compiler_locations() {
        assert!(classify_metadata("__go_to_definition_help", &["pos"]).is_compiler_location());
        assert!(classify_metadata("__go_to_ctor_definition_help", &["pos", "file"]).is_compiler_location());
        assert!(classify_metadata("__go_to_ctor_definition_help", &["file"]).is_compiler_location());
    }

    #[test]
    fn everything_else_is_semantic() {
        assert_eq!(classify_metadata("__go_to_definition_help", &[]), MetadataKind::Semantic);
        assert_eq!(classify_metadata("__go_to_definition_help", &["line"]), MetadataKind::Semantic);
        assert_eq!(classify_metadata("__go_to_definition_help", &["pos", "custom"]), MetadataKind::Semantic);
        assert_eq!(classify_metadata("Probe", &["pos"]), MetadataKind::Semantic);
        assert_eq!(classify_metadata("", &["pos"]), MetadataKind::Semantic);
    }
}
