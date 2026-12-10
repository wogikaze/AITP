//! Natural number literals: Lean's native operations on them
//! (`arithmetic`), and their storage for the NbE checker (`store`), where
//! large computed numbers may be evicted and computed again from their
//! recipe (`recipe`).

pub mod arithmetic;
pub mod recipe;
pub mod store;
#[cfg(test)]
mod tests;

pub use arithmetic::{MAX_BITS, NatOp, NatResult, NatValue};
pub use store::{NatError, NatId, NatOutcome, NatStore};
