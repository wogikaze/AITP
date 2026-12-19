//! Natural number literals: Lean's native operations on them
//! (`arithmetic`), and their storage (`store`), where
//! large computed numbers may be evicted and computed again from their
//! recipe (`recipe`).

pub mod arithmetic;
mod bignat;
pub mod recipe;
pub mod store;
#[cfg(test)]
mod tests;

pub use arithmetic::{MAX_BITS, NatOp, NatResult, NatValue};
pub use store::{NatId, NatOutcome, NatStore};
