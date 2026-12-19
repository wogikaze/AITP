//! The interchangeable conversion parts (`--features conv`, issue #10) on
//! the spec-diff fixtures: with `AITP_CONV=ext,trans` and
//! `AITP_CONV_CHECK=1` every verdict stays, except that unit-like eta under
//! binders and inside structures (`Eta.probe_unit_like_*`, rejected by Lean's
//! kernel) is accepted. Without the feature the variables are ignored.
#![cfg(feature = "conv")]

use aitp::scheduler;
use std::{fs, io::Cursor, path::Path};

/// Accepted by `ext` only: Lean's kernel looks for unit-like types at the
/// head alone.
const EXT_ACCEPTS: [&str; 5] = [
    "Eta.probe_unit_like_fn",
    "Eta.probe_unit_like_struct_of_units",
    "Eta.probe_unit_like_proof_field",
    "Eta.probe_unit_like_nested",
    "Eta.probe_unit_like_sigma",
];

#[test]
fn conv_parts_keep_verdicts() {
    // SAFETY: the only test of this binary; set before any check reads them.
    unsafe {
        std::env::set_var("AITP_CONV", "ext,trans");
        std::env::set_var("AITP_CONV_CHECK", "1");
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/spec-diff/fixtures");
    let mut wrong = Vec::new();
    let mut seen = 0;
    for verdict in ["accept", "reject"] {
        for entry in fs::read_dir(root.join(verdict)).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            let accept = verdict == "accept" || EXT_ACCEPTS.contains(&name.as_str());
            seen += usize::from(EXT_ACCEPTS.contains(&name.as_str()));
            let data = fs::read(&path).unwrap();
            if scheduler::check(Cursor::new(data)).is_ok() != accept {
                wrong.push(name);
            }
        }
    }
    assert_eq!(seen, EXT_ACCEPTS.len(), "unit-like fixtures missing");
    assert!(wrong.is_empty(), "wrong verdicts with AITP_CONV=ext,trans: {wrong:?}");
}
