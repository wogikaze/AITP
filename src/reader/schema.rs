use crate::arena::{expr::Expr, name::Name};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Declaration {
    Axiom {
        name: Name,
        #[serde(default)]
        params: Vec<Name>,
        ty: Expr,
    },
    Definition {
        name: Name,
        #[serde(default)]
        params: Vec<Name>,
        ty: Expr,
        value: Expr,
    },
    Theorem {
        name: Name,
        #[serde(default)]
        params: Vec<Name>,
        ty: Expr,
        value: Expr,
    },
    Opaque {
        name: Name,
        #[serde(default)]
        params: Vec<Name>,
        ty: Expr,
        value: Expr,
    },
}
