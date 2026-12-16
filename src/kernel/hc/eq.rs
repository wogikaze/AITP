//! Definitional equality of values, by lazy delta reduction as in Lean.

use super::*;

/// Steps a speculative comparison may take before it is abandoned.
const SPECULATION: u64 = 3072;

impl Kernel {
    /// Alpha equivalence, without unfolding or proof irrelevance.
    pub(super) fn h_same_syntax(&mut self, a: V, b: V) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        self.h_start()?;
        let ok = match (self.h_node(a), self.h_node(b)) {
            (Const(l, u), Const(r, v)) => l == r && self.h_same_levels(u, v)?,
            (Sort(l), Sort(r)) => self.h_univ_eq(l, r)?,
            (App(f, _, n), App(g, _, m)) => {
                let mut ok = n == m && self.h_same_syntax(f, g)?;
                if ok {
                    for i in 0..n as usize {
                        if !self.h_same_syntax(self.h_slice(a)[i], self.h_slice(b)[i])? {
                            ok = false;
                            break;
                        }
                    }
                }
                ok
            }
            (Lam(d, s), Lam(e, t)) | (Pi(d, s), Pi(e, t)) => {
                if !self.h_same_syntax(d, e)? {
                    false
                } else {
                    let x = self.h_eigen(d, merge(self.h_scope_top(s), self.h_scope_top(t)));
                    let l = self.h_inst(s, x)?;
                    let r = self.h_inst(t, x)?;
                    self.h_same_syntax(l, r)?
                }
            }
            (Let(d, x, t), Let(e, y, u)) => {
                self.h_same_syntax(d, e)? && self.h_same_syntax(x, y)? && self.h_same_syntax(t, u)?
            }
            (Proj(n, i, x), Proj(m, j, y)) => n == m && i == j && self.h_same_syntax(x, y)?,
            (Str(m), Str(n)) => m.as_str() == n.as_str(),
            (Nat(m), Nat(n)) => nat_eq(m, n),
            _ => false,
        };
        self.h_finish();
        Ok(ok)
    }

    #[inline]
    pub(super) fn h_eq(&mut self, a: V, b: V) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let key = (a.min(b), a.max(b));
        if let Some(&v) = self.hc.equal.get(&key) {
            return Ok(v);
        }
        self.h_start()?;
        let yes = self.h_compare(a, b)?;
        self.h_finish();
        self.hc.equal.insert(key, yes);
        Ok(yes)
    }

    fn h_eq_binders(&mut self, d: V, s: Scope, e: V, t: Scope) -> R<bool> {
        if !self.h_eq(d, e)? {
            return Ok(false);
        }
        let x = self.h_eigen(d, merge(self.h_scope_top(s), self.h_scope_top(t)));
        let l = self.h_inst(s, x)?;
        let r = self.h_inst(t, x)?;
        self.h_eq(l, r)
    }

    /// A congruence (or comparison) under a small budget. An interrupted
    /// comparison is never memoized.
    fn h_speculate(&mut self, a: V, b: V, congr: bool) -> R<Option<bool>> {
        // A large eliminator on a proof can reduce on one proof and stay
        // stuck on another: compare as Lean does, by reducing first.
        if congr
            && let Const(n, _) = self.h_node(self.h_head(a))
            && self.fast_const(n).is_some_and(|fc| fc.flags & FLAG_RECURSOR != 0)
            && let Some(rec) = self.recursors.get(&n)
        {
            let pos = rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices;
            if self.h_slice(a).get(pos) != self.h_slice(b).get(pos) {
                return Ok(None);
            }
        }
        if self.hc.speculating {
            return if congr {
                self.h_eq_args(a, b).map(Some)
            } else {
                Ok(None)
            };
        }
        let depth = self.hc.depth;
        self.hc.budget = (self.hc.steps + SPECULATION).min(STEP_LIMIT);
        self.hc.speculating = true;
        let r = if congr {
            self.h_eq_args(a, b)
        } else {
            self.h_eq(a, b)
        };
        let expired = self.hc.steps >= self.hc.budget;
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
        self.hc.depth = depth;
        if expired {
            if self.hc.steps >= STEP_LIMIT {
                stop!();
            }
            Ok(None)
        } else {
            r.map(Some)
        }
    }

    /// Whether `x`, an argument in the same position as one with a
    /// convertible type, is a proof (so needs no comparison).
    fn h_proof_argument(&mut self, x: V) -> R<bool> {
        match self.h_node(self.h_head(x)) {
            Const(n, _) if self.is_inductive(n) => return Ok(false),
            Sort(_) | Nat(_) | Str(_) | Pi(..) => return Ok(false),
            _ => {}
        }
        let ty = self.h_known_type(x)?;
        if matches!(self.h_node(ty), Sort(_)) {
            return Ok(false);
        }
        self.h_prop(ty)
    }

    fn h_eq_args(&mut self, a: V, b: V) -> R<bool> {
        let f = self.h_head(a);
        let g = self.h_head(b);
        let n = self.h_slice(a).len();
        if n != self.h_slice(b).len() {
            return Ok(false);
        }
        if f != g {
            match (self.h_node(f), self.h_node(g)) {
                (Const(k, u), Const(l, v)) if k == l && self.h_same_levels(u, v)? => {}
                (Proj(k, i, x), Proj(l, j, y)) if k == l && i == j && self.h_eq(x, y)? => {}
                _ => return Ok(false),
            }
        }
        for i in 0..n {
            let x = self.h_slice(a)[i];
            let y = self.h_slice(b)[i];
            if x == y || self.h_proof_argument(x)? {
                continue;
            }
            if !self.h_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[inline]
    fn h_is_literal(&self, v: V) -> bool {
        matches!(self.h_node(v), Sort(_) | Pi(..) | Nat(_) | Str(_))
    }

    fn h_compare(&mut self, mut a: V, mut b: V) -> R<bool> {
        let mut proof_tested = false;
        let mut path: [(V, V); 32] = [(0, 0); 32];
        let mut path_len = 0;
        loop {
            if a == b {
                return Ok(true);
            }
            match (self.h_node(a), self.h_node(b)) {
                (Sort(l), Sort(r)) => return self.h_univ_eq(l, r),
                (Pi(d, s), Pi(e, t)) | (Lam(d, s), Lam(e, t)) => {
                    return self.h_eq_binders(d, s, e, t);
                }
                (Nat(i), Nat(j)) => return Ok(nat_eq(i, j)),
                (Str(i), Str(j)) => return Ok(i.as_str() == j.as_str()),
                // An inductive type has no definition to unfold.
                (App(f, ..), App(g, ..))
                    if f == g
                        && !self.hc.speculating
                        && matches!(self.h_node(f), Const(k, _) if self.is_inductive(k)) =>
                {
                    return self.h_eq_args(a, b);
                }
                (App(..), App(..))
                    if self.h_head(a) == self.h_head(b)
                        && !matches!(self.h_node(self.h_head(a)), Lam(..) | Let(..) | Local(..))
                        && self.h_speculate(a, b, true)? == Some(true) =>
                {
                    return Ok(true);
                }
                (Proj(n, i, x), Proj(m, j, y))
                    if n == m && i == j && self.h_speculate(x, y, false)? == Some(true) =>
                {
                    return Ok(true);
                }
                _ => {}
            }
            // Unfolding two different wrappers can expose a common
            // application at different depths: compare against the other
            // side's earlier forms.
            if !self.hc.speculating {
                for k in (0..path_len).rev() {
                    let (l, r) = path[k];
                    if l == b || r == a {
                        return Ok(true);
                    }
                    if l != a
                        && self.h_head(l) == self.h_head(b)
                        && matches!(self.h_node(b), App(..))
                        && self.h_speculate(l, b, true)? == Some(true)
                    {
                        return Ok(true);
                    }
                    if r != b
                        && self.h_head(r) == self.h_head(a)
                        && matches!(self.h_node(a), App(..))
                        && self.h_speculate(a, r, true)? == Some(true)
                    {
                        return Ok(true);
                    }
                }
                if path_len < path.len() {
                    path[path_len] = (a, b);
                    path_len += 1;
                }
            }
            #[cfg(feature = "profile")]
            if debug() && self.hc.depth < 70 {
                eprintln!(
                    "{} d{} {} =? {}",
                    self.hc.steps,
                    self.hc.depth,
                    self.h_show(a, 3),
                    self.h_show(b, 3)
                );
            }
            if !proof_tested && !self.h_is_literal(a) && !self.h_is_literal(b) {
                proof_tested = true;
                let t = self.h_known_type(a)?;
                if self.h_prop(t)? {
                    let s = self.h_known_type(b)?;
                    return self.h_eq(t, s);
                }
            }
            if (self.h_delta_height(a).is_some() && self.h_literal_eta(b, a)?)
                || (self.h_delta_height(b).is_some() && self.h_literal_eta(a, b)?)
            {
                return Ok(true);
            }
            let left = self.h_core(a)?;
            let right = self.h_core(b)?;
            if left != a || right != b {
                a = left;
                b = right;
                continue;
            }
            match (self.h_node(a), self.h_node(b)) {
                (Lam(d, s), _) => return self.h_eta(d, s, b),
                (_, Lam(d, s)) => return self.h_eta(d, s, a),
                _ => {}
            }
            let (ha, hb) = (self.h_delta_height(a), self.h_delta_height(b));
            let na = self.h_numeric(a);
            let nb = self.h_numeric(b);
            if na && !nb && hb.is_some() {
                b = self.h_delta(b)?;
                continue;
            }
            if nb && !na && ha.is_some() {
                a = self.h_delta(a)?;
                continue;
            }
            // As in Lean's lazy delta loop, evaluate literals only when both
            // sides are closed.
            let closed = (na || nb) && self.h_top(a) == 0 && self.h_top(b) == 0;
            if na
                && closed
                && let Some(v) = self.h_reduce_nat(a)?
                && v != a
            {
                a = v;
                continue;
            }
            if nb
                && closed
                && let Some(v) = self.h_reduce_nat(b)?
                && v != b
            {
                b = v;
                continue;
            }
            if ha.is_none() && hb.is_none() && self.h_eq_args(a, b)? {
                return Ok(true);
            }
            if ha.is_some() || hb.is_some() {
                if ha >= hb {
                    a = self.h_delta(a)?;
                }
                if hb >= ha {
                    b = self.h_delta(b)?;
                }
                continue;
            }
            match (self.h_node(a), self.h_node(b)) {
                (Nat(_) | Str(_), _) => {
                    let x = self.h_expand_literal(a)?;
                    return if x == a { Ok(false) } else { self.h_eq_args(x, b) };
                }
                (_, Nat(_) | Str(_)) => {
                    let y = self.h_expand_literal(b)?;
                    return if y == b { Ok(false) } else { self.h_eq_args(a, y) };
                }
                _ => {}
            }
            if self.h_struct_eta(a, b)? || self.h_struct_eta(b, a)? {
                return Ok(true);
            }
            // The values of a structure without fields are all equal.
            if !matches!(self.h_node(a), Sort(_) | Pi(..)) {
                let ty = self.h_known_type(a)?;
                let w = self.h_whnf(ty)?;
                if let Const(n, _) = self.h_node(self.h_head(w))
                    && let Some((_, 0)) = self.h_structure(n)
                {
                    let t = self.h_known_type(b)?;
                    return self.h_eq(w, t);
                }
            }
            return Ok(false);
        }
    }

    fn h_eta(&mut self, domain: V, s: Scope, v: V) -> R<bool> {
        let ty = self.h_known_type(v)?;
        let ty = self.h_whnf(ty)?;
        let Pi(d, _) = self.h_node(ty) else {
            return Ok(false);
        };
        if !self.h_eq(domain, d)? {
            return Ok(false);
        }
        let x = self.h_eigen(domain, merge(self.h_scope_top(s), self.h_top(v)));
        let a = self.h_inst(s, x)?;
        let b = self.h_app(v, x);
        self.h_eq(a, b)
    }

    /// Recognize a structure built back from the projections of `x` before
    /// unfolding `x`. The projection wrappers may take one delta step.
    fn h_literal_eta(&mut self, v: V, x: V) -> R<bool> {
        let Const(n, _) = self.h_node(self.h_head(v)) else {
            return Ok(false);
        };
        let Some(c) = self.h_ctor(n) else {
            return Ok(false);
        };
        let owner = c.induct;
        if c.fields == 0
            || self.h_structure(owner).is_none()
            || self.h_slice(v).len() != (c.params + c.fields) as usize
        {
            return Ok(false);
        }
        for i in 0..c.fields {
            let field = self.h_slice(v)[(c.params + i) as usize];
            let r = if matches!(self.h_node(field), Proj(..)) {
                field
            } else if self.h_slice(field).last() == Some(&x) {
                self.h_delta(field)?
            } else {
                return Ok(false);
            };
            if !matches!(self.h_node(r), Proj(k, j, t) if k == owner && j == i && t == x) {
                return Ok(false);
            }
        }
        let t = self.h_known_type(v)?;
        let s = self.h_known_type(x)?;
        self.h_same_syntax(t, s)
    }

    fn h_struct_eta(&mut self, v: V, x: V) -> R<bool> {
        let Const(n, _) = self.h_node(self.h_head(v)) else {
            return Ok(false);
        };
        let Some(c) = self.h_ctor(n) else {
            return Ok(false);
        };
        let owner = c.induct;
        if self.h_structure(owner).is_none() {
            return Ok(false);
        }
        let args = self.h_args_of(v);
        if args.as_slice().len() != (c.params + c.fields) as usize {
            return Ok(false);
        }
        let t = self.h_known_type(v)?;
        let s = self.h_known_type(x)?;
        if !self.h_eq(t, s)? {
            return Ok(false);
        }
        for i in 0..c.fields {
            let p = self.h_v(Proj(owner, i, x));
            if !self.h_eq(args.as_slice()[(c.params + i) as usize], p)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

pub(super) fn nat_eq(a: NatLit, b: NatLit) -> bool {
    a == b || (!a.is_inline() && !b.is_inline() && a.as_big() == b.as_big())
}
