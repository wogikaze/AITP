use aitp::scheduler;
use std::io::Cursor;

#[test]
fn string_literals_require_the_string_constructor() {
    // Lean Kernel Arena bad-prelude cases, truncated at the literal definition.
    for input in [
        include_str!("fixtures/str-empty-type-lit.ndjson"),
        include_str!("fixtures/str-wrong-ctor-lit.ndjson"),
    ] {
        let start = input.rfind("\n{\"def\"").unwrap();
        scheduler::check(Cursor::new(&input[..=start])).unwrap();
        assert!(scheduler::check(Cursor::new(input)).is_err());
    }
}
