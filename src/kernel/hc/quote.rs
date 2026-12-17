//! Closed values back to expressions, and the fast evaluator on them.
//!
//! A closed Boolean observation (`decide p =?= true`) is often a long
//! computation: hash-consing every intermediate value costs more than it
//! saves. Such a value is quoted back to an expression and evaluated by the
//! fast evaluator (`fast_eval`), which applies only the kernel's reduction
//! rules and gives up on anything stuck.

use super::*;
use std::collections::HashMap as Map;

impl Kernel {
    /// The closed value `v` as an expression with the same reductions, if it
    /// has no free locals.
    pub(super) fn h_quote(&mut self, v: V) -> R<Option<ExprId>> {
        if self.h_top(v) != 0 {
            return Ok(None);
        }
        let mut stack = Vec::new();
        let mut done = Map::new();
        self.h_quote_in(v, &mut stack, &mut done)
    }

    /// `v` as an expression under the binders whose locals are `stack`
    /// (innermost last); closed values are shared through `done`.
    fn h_quote_in(
        &mut self,
        v: V,
        stack: &mut Vec<u32>,
        done: &mut Map<V, ExprId>,
    ) -> R<Option<ExprId>> {
        let closed = self.h_top(v) == 0;
        if closed {
            if let Some(&e) = done.get(&v) {
                return Ok(Some(e));
            }
            let origin = self.hc.memo[v as usize].origin;
            if origin != 0 {
                let e = expr(origin);
                done.insert(v, e);
                return Ok(Some(e));
            }
        }
        self.h_start()?;
        let e = match self.h_node(v) {
            Sort(u) => self.intern(Node::Sort(u)),
            Const(n, ls) => self.intern(Node::Const(n, ls)),
            Nat(n) => self.intern(Node::Nat(n)),
            Str(s) => self.intern(Node::String(s)),
            Local(id, _) => {
                // The innermost binder with this identifier: an inner
                // binder reuses an identifier only when its body cannot
                // mention the outer one.
                let Some(k) = stack.iter().rev().position(|&x| x == id) else {
                    self.h_finish();
                    return Ok(None);
                };
                self.intern(Node::Bvar(k))
            }
            App(..) => {
                let h = self.h_head(v);
                let Some(mut e) = self.h_quote_in(h, stack, done)? else {
                    self.h_finish();
                    return Ok(None);
                };
                let n = self.h_slice(v).len();
                for i in 0..n {
                    let x = self.h_slice(v)[i];
                    let Some(a) = self.h_quote_in(x, stack, done)? else {
                        self.h_finish();
                        return Ok(None);
                    };
                    e = self.intern(Node::App(e, a));
                }
                e
            }
            Pi(d, s) | Lam(d, s) => {
                let pi = matches!(self.h_node(v), Pi(..));
                let Some(qd) = self.h_quote_in(d, stack, done)? else {
                    self.h_finish();
                    return Ok(None);
                };
                let x = self.h_eigen(d, self.h_scope_top(s));
                let Local(id, _) = self.h_node(x) else { unreachable!() };
                let body = self.h_inst(s, x)?;
                stack.push(id);
                let qb = self.h_quote_in(body, stack, done)?;
                stack.pop();
                let Some(qb) = qb else {
                    self.h_finish();
                    return Ok(None);
                };
                self.intern(if pi { Node::Pi(qd, qb) } else { Node::Lam(qd, qb) })
            }
            // The body already has the bound value in place.
            Let(_, _, b) => {
                let r = self.h_quote_in(b, stack, done)?;
                self.h_finish();
                return Ok(r);
            }
            Proj(n, i, x) => {
                let Some(qx) = self.h_quote_in(x, stack, done)? else {
                    self.h_finish();
                    return Ok(None);
                };
                self.intern(Node::Proj(n, i, qx))
            }
        };
        self.h_finish();
        if closed {
            done.insert(v, e);
        }
        Ok(Some(e))
    }

    /// The Boolean constructor a closed value of type `Bool` reduces to, by
    /// the fast evaluator; `None` when it is not closed, stuck or too long.
    pub(super) fn h_compute_bool(&mut self, v: V) -> R<Option<V>> {
        let m = self.hc.memo[v as usize].wh;
        if m != 0 && self.h_bool_constructor(m) {
            return Ok(Some(m));
        }
        let Some(e) = self.h_quote(v)? else {
            return Ok(None);
        };
        let Some(b) = self.fast_eval_bool_expr(e) else {
            return Ok(None);
        };
        let r = self.h_boolean(b)?;
        self.hc.memo[v as usize].wh = r;
        Ok(Some(r))
    }

    /// Whether `v` is `Bool.true` or `Bool.false`.
    pub(super) fn h_bool_constructor(&self, v: V) -> bool {
        let names = self.hc_names();
        matches!(self.h_node(v), Const(k, ls) if ls.is_empty() && (k == names.yes || k == names.no))
    }
}
