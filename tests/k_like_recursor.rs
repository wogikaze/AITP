//! K-like recursors (`Eq.rec`) reduce without their major premise only when
//! the indices are the constructor's. `cast_good.ndjson` is
//! `@Eq.rec Nat 1 (fun _ _ => Bool) true 1 ax11 = true` exported from
//! `KRec.lean` (with an axiom `ax11 : 1 = 1`); `cast_bad.ndjson` adds the
//! same statement with the index `2` and an axiom `ax12 : 1 = 2`, which the
//! kernel cannot reduce, so the proof `rfl` must be rejected.

use aitp::scheduler;
use std::io::Cursor;

#[test]
fn cast_along_axiom_with_equal_indices_is_accepted() {
    let data = include_str!("k_like/cast_good.ndjson");
    assert!(scheduler::check(Cursor::new(data.as_bytes())).is_ok());
}

#[test]
fn cast_along_axiom_with_different_indices_is_rejected() {
    let data = include_str!("k_like/cast_bad.ndjson");
    assert!(scheduler::check(Cursor::new(data.as_bytes())).is_err());
}
