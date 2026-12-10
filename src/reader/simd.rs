// Keep the parser choice behind a single entry point.
pub(super) fn parse(bytes: &[u8]) -> serde_json::Result<super::schema::Declaration> {
    serde_json::from_slice(bytes)
}
