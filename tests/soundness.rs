//! Wrong verdicts of the past and their relatives.
//!
//! `soundness/accept` must be accepted and `soundness/reject` rejected (not
//! declined); `soundness/*.lean` are the sources of those that are not copies
//! of the arena's tests. Other cases are generated here.

use aitp::scheduler;
use std::{fs, io::Cursor, path::Path};

/// `None` if accepted, or the error.
fn check(data: Vec<u8>) -> Option<String> {
    scheduler::check(Cursor::new(data)).err().map(|e| e.to_string())
}

fn is_reject(error: &Option<String>) -> bool {
    error.as_ref().is_some_and(|e| {
        !e.contains(": unsupported:")
            && !e.ends_with("kernel resource limit exceeded")
            && !e.ends_with("kernel recursion limit exceeded")
    })
}

fn replay(verdict: &str, right: impl Fn(&Option<String>) -> bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness").join(verdict);
    let mut paths: Vec<_> = fs::read_dir(&dir).unwrap().map(|entry| entry.unwrap().path()).collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures in {}", dir.display());
    let wrong: Vec<_> = paths
        .iter()
        .map(|path| (path.file_name().unwrap().to_string_lossy(), check(fs::read(path).unwrap())))
        .filter(|(_, error)| !right(error))
        .collect();
    assert!(wrong.is_empty(), "expected {verdict} for {wrong:?}");
}

#[test]
fn accepted() {
    replay("accept", Option::is_none);
}

#[test]
fn rejected() {
    replay("reject", is_reject);
}
