//! Replays the regression inputs that are not produced by the Lean-driven
//! `tests/spec-diff` cases: reader/schema and Susz 3.2 inputs, unsafe
//! inductives, large telescopes, Nat.pow guards and the PR #539 scaling cases.
//! `regression/accept` must be accepted and `regression/reject` rejected.

use aitp::scheduler;
use std::{fs, io::Cursor, path::Path};

fn replay(verdict: &str, accept: bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/regression")
        .join(verdict);
    let mut paths: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_file())
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no inputs in {}", dir.display());
    let wrong: Vec<_> = paths
        .iter()
        .filter(|path| {
            let data = fs::read(path).unwrap();
            scheduler::check(Cursor::new(data)).is_ok() != accept
        })
        .map(|path| path.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    assert!(wrong.is_empty(), "expected {verdict} for {wrong:?}");
}

#[test]
fn regression_cases_accepted() {
    replay("accept", true);
}

#[test]
fn regression_cases_rejected() {
    replay("reject", false);
}
