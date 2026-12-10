//! How a computed number is obtained again after its digits were evicted.

use super::{arithmetic::NatOp, store::NatId};

/// A native operation on two numbers of the same store: computing it again
/// gives the number back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Recipe {
    pub op: NatOp,
    pub left: NatId,
    pub right: NatId,
}
