//! Derived rules are computed on parameters of unknown type. When these were
//! given the type `Prop`, terms of a type parameter became proofs, equal by
//! proof irrelevance: `castBy`, a cast that is stuck, got a rule reducing it to
//! `true`. The good file unfolds it past the rule threshold in true statements,
//! the bad one ends with the false `castBy … = true` right after it.

use aitp::scheduler;
use std::io::Cursor;

#[test]
fn hot_stuck_cast_stays_equal_to_its_unfolding() {
    let data = include_str!("derived_rules/casts_good.ndjson");
    assert!(scheduler::check(Cursor::new(data.as_bytes())).is_ok());
}

#[test]
fn hot_stuck_cast_does_not_reduce() {
    let data = include_str!("derived_rules/casts_bad.ndjson");
    assert!(scheduler::check(Cursor::new(data.as_bytes())).is_err());
}
