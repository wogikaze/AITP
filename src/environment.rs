use crate::arena::{expr::ExprId, name::Name};
use crate::hash::HashMap;

#[derive(Clone)]
pub(crate) struct Constant {
    pub params: Vec<Name>,
    pub ty: ExprId,
    pub value: Option<ExprId>,
    /// Position in declaration order: a declaration may only refer to
    /// constants declared before it (checked when declarations are checked
    /// out of order, in parallel).
    pub order: u32,
}

pub(crate) type Environment = HashMap<Name, Constant>;
