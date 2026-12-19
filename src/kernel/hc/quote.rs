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
        let mut budget = usize::MAX;
        self.h_quote_in(v, &mut stack, &mut done, false, &mut budget)
    }

    /// Quote a value that may contain free locals (preserved as `Node::Local`),
    /// for bounded open-term neutral disproof in `fast_eval`.
    pub(super) fn h_quote_open(&mut self, v: V) -> R<Option<ExprId>> {
        let mut stack = Vec::new();
        let mut done = Map::new();
        let mut budget = 8192usize;
        self.h_quote_in(v, &mut stack, &mut done, true, &mut budget)
    }

    /// `v` as an expression under the binders whose locals are `stack`
    /// (innermost last); closed values (and top-level open values when
    /// `allow_locals && stack.is_empty()`) are shared through `done`.
    fn h_quote_in(
        &mut self,
        v: V,
        stack: &mut Vec<u32>,
        done: &mut Map<V, ExprId>,
        allow_locals: bool,
        budget: &mut usize,
    ) -> R<Option<ExprId>> {
        let memo_ok = self.h_top(v) == 0 || (allow_locals && stack.is_empty());
        if memo_ok {
            if let Some(&e) = done.get(&v) {
                return Ok(Some(e));
            }
        }
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        self.h_start()?;
        let e = match self.h_node(v) {
            Sort(u) => self.intern(Node::Sort(u)),
            Const(n, ls) => self.intern(Node::Const(n, ls)),
            Nat(n) => self.intern(Node::Nat(n)),
            Str(s) => self.intern(Node::String(s)),
            ByteArray(b) => self.intern(Node::ByteArray(b)),
            Local(id, _) => {
                // The innermost binder with this identifier: an inner
                // binder reuses an identifier only when its body cannot
                // mention the outer one.
                if let Some(k) = stack.iter().rev().position(|&x| x == id) {
                    self.intern(Node::Bvar(k))
                } else if allow_locals {
                    self.intern(Node::Local(id as usize))
                } else {
                    self.h_finish();
                    return Ok(None);
                }
            }
            App(..) => {
                let h = self.h_head(v);
                let Some(mut e) = self.h_quote_in(h, stack, done, allow_locals, budget)? else {
                    self.h_finish();
                    return Ok(None);
                };
                let n = self.h_slice(v).len();
                for i in 0..n {
                    let x = self.h_slice(v)[i];
                    let Some(a) = self.h_quote_in(x, stack, done, allow_locals, budget)? else {
                        self.h_finish();
                        return Ok(None);
                    };
                    e = self.intern(Node::App(e, a));
                }
                e
            }
            Pi(d, s) | Lam(d, s) => {
                let pi = matches!(self.h_node(v), Pi(..));
                let Some(qd) = self.h_quote_in(d, stack, done, allow_locals, budget)? else {
                    self.h_finish();
                    return Ok(None);
                };
                let x = self.h_eigen(d, self.h_scope_top(s));
                let Local(id, _) = self.h_node(x) else { unreachable!() };
                let body = self.h_inst(s, x)?;
                stack.push(id);
                let qb = self.h_quote_in(body, stack, done, allow_locals, budget)?;
                stack.pop();
                let Some(qb) = qb else {
                    self.h_finish();
                    return Ok(None);
                };
                self.intern(if pi { Node::Pi(qd, qb) } else { Node::Lam(qd, qb) })
            }
            // The body already has the bound value in place.
            Let(_, _, b) => {
                let r = self.h_quote_in(b, stack, done, allow_locals, budget)?;
                self.h_finish();
                return Ok(r);
            }
            Proj(n, i, x) => {
                let Some(qx) = self.h_quote_in(x, stack, done, allow_locals, budget)? else {
                    self.h_finish();
                    return Ok(None);
                };
                self.intern(Node::Proj(n, i, qx))
            }
        };
        self.h_finish();
        if memo_ok {
            done.insert(v, e);
        }
        Ok(Some(e))
    }

    /// The Boolean constructor a closed value of type `Bool` reduces to, by
    /// the fast evaluator; `None` when it is not closed, stuck or too long.
    pub(super) fn h_compute_bool(&mut self, v: V) -> R<Option<V>> {
        let m = self.h_memo_wh(v);
        if m != 0 && self.h_bool_constructor(m) {
            return Ok(Some(m));
        }
        let mark = self.arena.checkpoint();
        let res = match self.h_quote(v) {
            Ok(Some(e)) => Ok(self.fast_eval_bool_expr(e)),
            Ok(None) => Ok(None),
            Err(err) => Err(err),
        };
        self.arena.truncate(mark);
        let Some(b) = res? else {
            return Ok(None);
        };
        let r = self.h_boolean(b)?;
        self.h_set_wh(v, r);
        Ok(Some(r))
    }

    /// Whether `v` is `Bool.true` or `Bool.false`.
    pub(super) fn h_bool_constructor(&self, v: V) -> bool {
        let names = self.hc_names();
        matches!(self.h_node(v), Const(k, ls) if ls.is_empty() && (k == names.yes || k == names.no))
    }
}
