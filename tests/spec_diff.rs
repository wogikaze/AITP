//! Replays the exports of `tests/spec-diff/*.lean` saved by
//! `scripts/spec-diff.py --save`: edge cases of the kernel's specification
//! on which AITP agrees with the official kernel and Lean4Lean (issue #12).
//! `fixtures/accept` must be accepted and `fixtures/reject` rejected.

use aitp::scheduler;
use std::{fs, io::Cursor, path::Path};

fn replay(verdict: &str, accept: bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/spec-diff/fixtures").join(verdict);
    let mut paths: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "ndjson"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures in {}", dir.display());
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
fn spec_cases_accepted() {
    replay("accept", true);
}

#[test]
fn spec_cases_rejected() {
    replay("reject", false);
}
