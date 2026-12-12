use crate::arena::{
    expr::ExprId,
    name::{Name, Params},
};
use crate::hash::HashMap;

#[derive(Clone, Copy)]
pub(crate) struct Constant {
    pub params: Params,
    pub ty: ExprId,
    pub value: Option<ExprId>,
    /// Position in declaration order: a declaration may only refer to
    /// constants declared before it (checked when declarations are checked
    /// out of order, in parallel).
    pub order: u32,
}

pub(crate) type Environment = HashMap<Name, Constant>;
