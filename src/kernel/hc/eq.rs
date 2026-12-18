//! Definitional equality of values, by lazy delta reduction as in Lean.

use super::*;
use crate::kernel::natural::NatOp;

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
        #[cfg(feature = "attribution")]
        let mark = attr::interval(self.hc.steps);
        let result = self.h_eq_inner(a, b);
        #[cfg(feature = "attribution")]
        if let Some(mark) = mark {
            mark.finish(self.hc.steps, || serde_json::json!({
                "op":"conv", "a_head":self.head_label(a), "b_head":self.head_label(b),
                "result":match &result { Ok(true) => "eq", Ok(false) => "neq", Err(_) => "stop" }
            }));
        }
        result
    }

    #[inline]
    fn h_eq_inner(&mut self, a: V, b: V) -> R<bool> {
        observe!(
            attr::hist("conv_left", || self.head_label(a));
            attr::hist("conv_right", || self.head_label(b));
        );
        if a == b {
            hc_count!(Counter::ConvIdentical);
            observe!(self.decision(a, Some(b), "", "identical", "eq"););
            return Ok(true);
        }
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        if let Some(v) = self.hc.equal_get(lo, hi) {
            hc_count!(Counter::EqualHit);
            observe!(self.decision(a, Some(b), "", "equal.hit", if v { "eq" } else { "neq" }););
            return Ok(v);
        }
        hc_count!(Counter::EqualMiss);
        self.h_eq_after_miss(a, b, lo, hi)
    }

    #[inline(never)]
    fn h_eq_after_miss(&mut self, a: V, b: V, lo: V, hi: V) -> R<bool> {
        self.h_start()?;
        let compared = self.h_compare(a, b);
        observe!(self.decision(a, Some(b), "", "compare", match &compared {
            Ok(true) => "eq", Ok(false) => "neq", Err(_) => "stop",
        }););
        let yes = compared?;
        self.h_finish();
        self.hc.equal_insert(lo, hi, yes);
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
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        self.hc.budget = (self.hc.steps + SPECULATION).min(STEP_LIMIT);
        self.hc.speculating = true;
        let r = if congr {
            self.h_eq_args(a, b)
        } else {
            self.h_eq(a, b)
        };
        let expired = self.hc.steps >= self.hc.budget;
        observe!(if expired { self.decision(a, Some(b), "", "budget", "stop"); });
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = depth;
        }
        if expired {
            if self.hc.steps >= STEP_LIMIT {
                stop!();
            }
            Ok(None)
        } else {
            r.map(Some)
        }
    }

    /// Fast O(1) check whether a type `ty` is unconditionally `Prop` or non-`Prop`.
    #[inline(always)]
    fn h_prop_fast(&self, ty: V) -> Option<bool> {
        match self.h_node(ty) {
            Sort(_) => Some(false),
            Const(n, _) => {
                let fc = self.fast_const(n)?;
                if fc.flags & FLAG_NEVER_PROP != 0 {
                    Some(false)
                } else if fc.prop_arity == 1 {
                    Some(true)
                } else {
                    None
                }
            }
            App(f, _, len) => {
                let Const(n, _) = self.h_node(f) else {
                    return None;
                };
                let fc = self.fast_const(n)?;
                if fc.flags & FLAG_NEVER_PROP != 0 {
                    if (fc.flags & FLAG_INDUCTIVE) != 0
                        || (fc.prop_arity != 0 && len < u32::from(fc.prop_arity))
                    {
                        Some(false)
                    } else {
                        None
                    }
                } else if fc.prop_arity != 0 && len + 1 == u32::from(fc.prop_arity) {
                    Some(true)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Fast O(1) proof-irrelevance check: returns `Some(true)` if `x` is
    /// unconditionally a proof, `Some(false)` if `x` is unconditionally NOT a
    /// proof, or `None` if type inference (`h_known_type` + `h_prop`) is needed.
    #[inline(always)]
    fn h_proof_class(&self, x: V) -> Option<bool> {
        let (head, len) = match self.h_node(x) {
            App(f, _, n) => (f, n),
            Local(_, ty) => return self.h_prop_fast(ty),
            Let(_, _, b) => return self.h_proof_class(b),
            _ => (x, 0),
        };
        match self.h_node(head) {
            Const(n, _) => {
                if let Some(fc) = self.fast_const(n) {
                    let pc = fc.proof_class;
                    if pc == PROOF_CLASS_PROOF_ALWAYS {
                        return Some(true);
                    }
                    if pc == PROOF_CLASS_NON_PROOF_ALWAYS
                        || (pc != 0 && len < u32::from(pc))
                        || (fc.flags & FLAG_INDUCTIVE) != 0
                    {
                        return Some(false);
                    }
                }
            }
            Sort(_) | Nat(_) | Str(_) | Pi(..) => return Some(false),
            _ => {}
        }
        let ty = self.h_memo_ty(x) & !ABS;
        if ty != 0 {
            return self.h_prop_fast(ty);
        }
        None
    }

    /// Slow fallback for `h_proof_argument` when `h_proof_class` returned `None`.
    fn h_proof_argument_slow(&mut self, x: V) -> R<bool> {
        let ty = self.h_known_type(x)?;
        if matches!(self.h_node(ty), Sort(_)) {
            return Ok(false);
        }
        self.h_prop(ty)
    }

    fn h_eq_args(&mut self, a: V, b: V) -> R<bool> {
        let (f, sa, n) = match self.h_node(a) {
            App(f, s, n) => (f, s as usize, n as usize),
            _ => (a, 0, 0),
        };
        let (g, sb, m) = match self.h_node(b) {
            App(g, s, m) => (g, s as usize, m as usize),
            _ => (b, 0, 0),
        };
        if n != m {
            return Ok(false);
        }
        if f != g {
            match (self.h_node(f), self.h_node(g)) {
                (Const(k, u), Const(l, v)) if k == l && self.h_same_levels(u, v)? => {}
                (Proj(k, i, x), Proj(l, j, y)) if k == l && i == j && self.h_eq(x, y)? => {}
                _ => return Ok(false),
            }
        }
        let args = self.hc.args;
        for i in 0..n {
            // SAFETY: arguments of valid applications `a` and `b`.
            let x = unsafe { *args.add(sa + i) };
            let y = unsafe { *args.add(sb + i) };
            if x == y {
                continue;
            }
            let pc = self.h_proof_class(x).or_else(|| self.h_proof_class(y));
            if pc == Some(true) {
                continue;
            }
            let (lo, hi) = if x < y { (x, y) } else { (y, x) };
            if let Some(eq) = self.hc.equal_get(lo, hi) {
                hc_count!(Counter::EqualHit);
                if eq || (pc.is_none() && self.h_proof_argument_slow(x)?) {
                    continue;
                }
                return Ok(false);
            }
            hc_count!(Counter::EqualMiss);
            if pc.is_none() && self.h_proof_argument_slow(x)? {
                continue;
            }
            if !self.h_eq_after_miss(x, y, lo, hi)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn h_compare(&mut self, mut a: V, mut b: V) -> R<bool> {
        let mut proof_tested = false;
        let mut observed = false;
        let mut path: [std::mem::MaybeUninit<(V, V)>; 32] =
            [const { std::mem::MaybeUninit::uninit() }; 32];
        let mut path_len = 0;
        loop {
            if a == b {
                return Ok(true);
            }
            // `x + k` against `y + l`: compare offsets before comparing
            // arguments or evaluating, so that equal bases need neither.
            let na = self.h_numeric(a);
            let nb = self.h_numeric(b);
            if na && nb {
                match self.h_cancel_offsets(a, b)? {
                    Offsets::Decided(r) => return Ok(r),
                    Offsets::Bases(x, y) => {
                        // A different (equivalent) problem: the earlier forms
                        // of each side no longer stand for the new sides.
                        a = x;
                        b = y;
                        path_len = 0;
                        continue;
                    }
                    Offsets::Unknown => {}
                }
            }
            let mut congr_failed = false;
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
                        && !matches!(self.h_node(self.h_head(a)), Lam(..) | Let(..) | Local(..)) =>
                {
                    match self.h_speculate(a, b, true)? {
                        Some(true) => return Ok(true),
                        Some(false) => congr_failed = true,
                        None => {}
                    }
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
                    // SAFETY: entries `0..path_len` were written before being read.
                    let (l, r) = unsafe { path[k].assume_init() };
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
                    path[path_len].write((a, b));
                    path_len += 1;
                }
            }
            // A closed Boolean computation against a constructor: evaluate
            // it outside the heap.
            if !observed && !self.hc.speculating {
                if self.h_bool_constructor(a)
                    && matches!(self.h_node(b), App(..) | Let(..) | Proj(..))
                    && self.h_top(b) == 0
                {
                    observed = true;
                    if let Some(v) = self.h_observe_bool(b)? {
                        b = v;
                        continue;
                    }
                }
                if self.h_bool_constructor(b)
                    && matches!(self.h_node(a), App(..) | Let(..) | Proj(..))
                    && self.h_top(a) == 0
                {
                    observed = true;
                    if let Some(v) = self.h_observe_bool(a)? {
                        a = v;
                        continue;
                    }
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
            if !proof_tested {
                proof_tested = true;
                let pa = self.h_proof_class(a);
                let pb = if pa == Some(false) {
                    Some(false)
                } else {
                    self.h_proof_class(b)
                };
                if pa != Some(false) && pb != Some(false) {
                    let t = self.h_known_type(a)?;
                    if pa == Some(true)
                        || pb == Some(true)
                        || (!matches!(self.h_node(t), Sort(_)) && self.h_prop(t)?)
                    {
                        hc_count!(Counter::ProofIrrelevance);
                        observe!(self.decision(a, Some(b), "", "proof_irrelevance", "continue"););
                        let s = self.h_known_type(b)?;
                        return self.h_eq(t, s);
                    }
                }
            }
            let (ha, hb) = (self.h_delta_height(a), self.h_delta_height(b));
            if (matches!(self.h_node(b), App(..)) && ha.is_some() && self.h_literal_eta(b, a)?)
                || (matches!(self.h_node(a), App(..)) && hb.is_some() && self.h_literal_eta(a, b)?)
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
                (Lam(d, s), _) => {
                    hc_count!(Counter::Eta);
                    observe!(self.decision(a, Some(b), "left", "eta", "continue"););
                    return self.h_eta(d, s, b);
                }
                (_, Lam(d, s)) => {
                    hc_count!(Counter::Eta);
                    observe!(self.decision(a, Some(b), "right", "eta", "continue"););
                    return self.h_eta(d, s, a);
                }
                _ => {}
            }
            if na && !nb && hb.is_some() {
                observe!(self.decision(a, Some(b), "right", "nat", "continue"););
                b = self.h_delta(b, "right")?;
                continue;
            }
            if nb && !na && ha.is_some() {
                observe!(self.decision(a, Some(b), "left", "nat", "continue"););
                a = self.h_delta(a, "left")?;
                continue;
            }
            // `x + k` against `y + l`: take the common offset off both sides
            // first, so that equal bases need not be evaluated.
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
            if !congr_failed && ha.is_none() && hb.is_none() && self.h_eq_args(a, b)? {
                return Ok(true);
            }
            if ha.is_some() || hb.is_some() {
                observe!(self.decision(a, Some(b),
                    if ha == hb { "both" } else if ha > hb { "left" } else { "right" },
                    "height", "continue"););
                if ha >= hb {
                    a = self.h_delta(a, "left")?;
                }
                if hb >= ha {
                    b = self.h_delta(b, "right")?;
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
                hc_count!(Counter::StructEta);
                observe!(self.decision(a, Some(b), "", "struct_eta", "eq"););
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
        let App(f, _, len) = self.h_node(v) else {
            return Ok(false);
        };
        let Const(n, _) = self.h_node(f) else {
            return Ok(false);
        };
        let Some(c) = self.h_ctor(n) else {
            return Ok(false);
        };
        let owner = c.induct;
        if c.fields == 0
            || self.h_structure(owner).is_none()
            || len != c.params + c.fields
        {
            return Ok(false);
        }
        for i in 0..c.fields {
            let field = self.h_slice(v)[(c.params + i) as usize];
            let r = if matches!(self.h_node(field), Proj(..)) {
                field
            } else if self.h_slice(field).last() == Some(&x) {
                self.h_delta(field, "literal_eta")?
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
        hc_count!(Counter::StructEtaAttempt);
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

    /// `v` as `base + k`, peeling `Nat.succ` and `Nat.add _ k` (with `k`
    /// a literal after reduction), and unfolding projection functions such
    /// as `HAdd.hAdd` on the way; `base` is 0 for a literal.
    fn h_offset(&mut self, mut v: V) -> R<(V, u64)> {
        let names = self.hc_names();
        let mut k = 0u64;
        let mut unfold = 16;
        loop {
            match self.h_node(v) {
                Nat(n) => {
                    return Ok(match n.to_u64().and_then(|n| n.checked_add(k)) {
                        Some(t) => (0, t),
                        None => (v, k),
                    });
                }
                Const(z, _) if z == names.zero => return Ok((0, k)),
                App(f, _, len) => {
                    let Const(n, ls) = self.h_node(f) else {
                        return Ok((v, k));
                    };
                    let fc = self.fast_const(n);
                    if ls.is_empty() && len == 1 && n == names.succ {
                        let Some(t) = k.checked_add(1) else {
                            return Ok((v, k));
                        };
                        k = t;
                        v = self.h_slice(v)[0];
                        continue;
                    }
                    if ls.is_empty()
                        && len == 2
                        && fc.is_some_and(|fc| fc.native_op == Some(NatOp::Add))
                    {
                        let (x, y) = (self.h_slice(v)[0], self.h_slice(v)[1]);
                        // Only a summand that is cheaply a literal: evaluating
                        // it could cost what comparing offsets saves.
                        let Some(l) = self.h_cheap_number(y)? else {
                            return Ok((v, k));
                        };
                        let Some(t) = l.to_u64().and_then(|l| l.checked_add(k)) else {
                            return Ok((v, k));
                        };
                        k = t;
                        v = x;
                        continue;
                    }
                    if unfold > 0 && fc.is_some_and(|fc| fc.proj_arg != 0) {
                        unfold -= 1;
                        let w = self.h_delta(v, "offset")?;
                        if w == v {
                            return Ok((v, k));
                        }
                        v = self.h_core(w)?;
                        continue;
                    }
                    return Ok((v, k));
                }
                _ => return Ok((v, k)),
            }
        }
    }

    /// `x` as a literal, if its reduction takes few steps.
    fn h_cheap_number(&mut self, x: V) -> R<Option<NatLit>> {
        if let Nat(n) = self.h_node(x) {
            return Ok(Some(n));
        }
        self.h_bounded_number(x)
    }

    /// `x` reduced to a literal within a speculation budget: `None` when it
    /// is not a literal or the budget runs out.
    pub(super) fn h_bounded_number(&mut self, x: V) -> R<Option<NatLit>> {
        let (budget, speculating) = (self.hc.budget, self.hc.speculating);
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        let limit = (self.hc.steps + SPECULATION).min(budget);
        self.hc.budget = limit;
        self.hc.speculating = true;
        let r = self.h_number(x);
        let expired = self.hc.steps >= limit;
        self.hc.budget = budget;
        self.hc.speculating = speculating;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = depth;
        }
        if expired {
            if self.hc.steps >= budget {
                stop!();
            }
            return Ok(None);
        }
        r
    }

    /// The weak head normal form of `x` within a speculation budget: `None`
    /// when the budget runs out.
    fn h_bounded_whnf(&mut self, x: V) -> R<Option<V>> {
        let (budget, speculating) = (self.hc.budget, self.hc.speculating);
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        let limit = (self.hc.steps + SPECULATION).min(budget);
        self.hc.budget = limit;
        self.hc.speculating = true;
        let r = self.h_whnf(x);
        let expired = self.hc.steps >= limit;
        self.hc.budget = budget;
        self.hc.speculating = speculating;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = depth;
        }
        if expired {
            if self.hc.steps >= budget {
                stop!();
            }
            return Ok(None);
        }
        r.map(Some)
    }

    /// A closed Boolean computation: by the heap if it is short, else by the
    /// fast evaluator. `None` if neither reaches a constructor.
    fn h_observe_bool(&mut self, x: V) -> R<Option<V>> {
        if let Some(v) = self.h_bounded_whnf(x)? {
            return Ok(self.h_bool_constructor(v).then_some(v));
        }
        self.h_compute_bool(x)
    }

    /// Compare `x + k` with `y + l` by their offsets: decided when the
    /// bases are the same value (`x + k = x + l` iff `k = l`), reduced to the
    /// bases when the offsets agree and are positive.
    fn h_cancel_offsets(&mut self, a: V, b: V) -> R<Offsets> {
        let (x, k) = self.h_offset(a)?;
        let (y, l) = self.h_offset(b)?;
        if x == y && x != 0 {
            return Ok(Offsets::Decided(k == l));
        }
        if k == l && k > 0 && x != 0 && y != 0 {
            return Ok(Offsets::Bases(x, y));
        }
        Ok(Offsets::Unknown)
    }

}

/// What comparing offsets found (`h_cancel_offsets`).
enum Offsets {
    Decided(bool),
    Bases(V, V),
    Unknown,
}

pub(super) fn nat_eq(a: NatLit, b: NatLit) -> bool {
    a == b || (!a.is_inline() && !b.is_inline() && a.as_big() == b.as_big())
}
