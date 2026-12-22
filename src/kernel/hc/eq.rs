//! Definitional equality of values, by lazy delta reduction as in Lean.

use super::*;
use crate::kernel::natural::NatOp;

/// Initial / minimum budget for adaptive congruence speculation.
pub(super) const SPECULATION_MIN: u64 = 2048;
/// Maximum budget for adaptive congruence speculation (handles deep trees like
/// `perf/args-before-unfold-tree` in Θ(n) while dovetailing bounds wasted work
/// on chains like `perf/discarded-argument-chain` to O(unfold_work)).
const SPECULATION_MAX: u64 = 1 << 24;
/// Steps a congruence comparison may take while the tokens for a full
/// speculation are still being earned. Unfolding instead can be endless:
/// `(x + a) % 2^64 = (y + b) % 2^64` counts to `2^64` once `Nat.mod` opens,
/// although the arguments agree within a few steps.
const PROBE_SPECULATION: u64 = 128;
/// Steps a speculative projection-struct or projection-wrapper comparison may
/// take before falling back to projecting the field (`perf/proj-lazy-struct`).
const PROJ_SPECULATION: u64 = 128;
/// Steps a bounded number check may take before handing off to `fast_eval`.
const BOUNDED_EVAL: u64 = 3072;
/// Steps `h_cheap_number` (in `h_offset`) may spend checking whether a closed
/// summand is a small literal wrapper (e.g. `OfNat.ofNat Nat k _`). Kept tiny
/// so offset peeling never drains an enclosing `h_speculate` budget.
const CHEAP_OFFSET_EVAL: u64 = 64;
/// Steps a bounded WHNF check in `h_observe_bool` may take before handing off
/// to `fast_eval`, so medium reflection goals keep `hc` memo sharing.
const OBSERVE_WHNF_BUDGET: u64 = 12_288;
/// Unfolded past heads kept for the meeting check (as in hyperlean).
const PAST_CAP: usize = 4;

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
            (ByteArray(m), ByteArray(n)) => m == n || m.as_bytes() == n.as_bytes(),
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
        let ra = self.hc.heap.uf_find(a);
        let rb = self.hc.heap.uf_find(b);
        if ra == rb {
            return Ok(true);
        }
        let v1_mark = self.hc.heap.vals1;
        let a1_mark = self.hc.heap.args1_len;
        let r1_mark = self.hc.heap.rows1;
        debug_assert!(lo < v1_mark && hi < v1_mark);
        self.h_start()?;
        let compared = self.h_compare(a, b);
        observe!(self.decision(a, Some(b), "", "compare", match &compared {
            Ok(true) => "eq", Ok(false) => "neq", Err(_) => "stop",
        }););
        let cur_v1 = self.hc.heap.vals1 - heap::TIER1_VAL;
        let cur_a1 = self.hc.heap.args1_len - heap::TIER1_ARGS;
        let dv1 = self.hc.heap.vals1 - v1_mark;
        let da1 = self.hc.heap.args1_len - a1_mark;
        let keep_v1 = v1_mark - heap::TIER1_VAL;
        let keep_a1 = a1_mark - heap::TIER1_ARGS;
        // Reclaim giant transient Tier 1 spikes produced inside a single
        // `h_eq` call (amortized: delta >= keep / 4 so rehash cost is O(total)).
        if (cur_v1 >= 3_000_000 && dv1 >= 786_432 && dv1.saturating_mul(4) >= keep_v1)
            || (cur_a1 >= 12_000_000 && da1 >= 3_145_728 && da1.saturating_mul(4) >= keep_a1)
        {
            self.hc.rollback_tier1(v1_mark, a1_mark, r1_mark);
        }
        let yes = compared?;
        if yes {
            self.hc.heap.uf_union(a, b);
        }
        self.h_finish();
        self.hc.equal_insert(lo, hi, yes);
        Ok(yes)
    }

    fn h_eq_binders(&mut self, d: V, s: Scope, e: V, t: Scope) -> R<bool> {
        if !self.h_eq(d, e)? {
            return Ok(false);
        }
        if s == t {
            return Ok(true);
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
        let is_proj_wrapper = if congr
            && let App(f, sa, len) = self.h_node(a)
            && let App(_, sb, len_b) = self.h_node(b)
            && len == len_b
            && let Const(n, u) = self.h_node(f)
            && let Some(fc) = self.fast_const(n)
            && fc.proj_arg != 0
            && len == u32::from(fc.proj_arg)
            && fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) == 0
            && u.len() == fc.params.len()
        {
            let idx = (fc.proj_arg - 1) as usize;
            // SAFETY: `len == len_b == fc.proj_arg > idx`.
            let pa = unsafe { *self.hc.args.add(sa as usize + idx) };
            let pb = unsafe { *self.hc.args.add(sb as usize + idx) };
            if pa == pb {
                self.hc.heap.uf_union(a, b);
                return Ok(Some(true));
            }
            if matches!(self.h_node(self.h_head(pa)), Const(c, _) if self.h_ctor(c).is_some())
                || matches!(self.h_node(self.h_head(pb)), Const(c, _) if self.h_ctor(c).is_some())
            {
                return Ok(None);
            }
            true
        } else {
            false
        };
        if self.hc.speculating {
            return if congr {
                let r = self.h_eq_args(a, b)?;
                if r {
                    self.hc.heap.uf_union(a, b);
                }
                Ok(Some(r))
            } else {
                Ok(None)
            };
        }
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        // Only pure structure field projections (`S.fst s`, where `len ==
        // proj_arg`) use the tight `PROJ_SPECULATION` budget; general
        // congruence comparisons use competitive dovetailing (exponentially
        // backing off the threshold on expiry and recharging 2 tokens per
        // non-speculative step so wasted work is bounded by O(unfold work)
        // on chains while trees reach Θ(n) and succeed once).
        let use_dovetail = congr && !is_proj_wrapper;
        let mut probe = false;
        let step_cap = if use_dovetail {
            let earned = self
                .hc
                .steps
                .saturating_sub(self.hc.spec_last_step)
                .saturating_mul(2);
            self.hc.spec_last_step = self.hc.steps;
            self.hc.spec_tokens = self
                .hc
                .spec_tokens
                .saturating_add(earned)
                .min(SPECULATION_MAX);
            probe = self.hc.spec_tokens < self.hc.spec_threshold;
            if !probe {
                self.hc.spec_threshold
            } else if self.hc.spec_tokens >= PROBE_SPECULATION {
                PROBE_SPECULATION
            } else {
                return Ok(None);
            }
        } else {
            PROJ_SPECULATION
        };
        let start = self.hc.steps;
        self.hc.budget = (start + step_cap).min(STEP_LIMIT);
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
        if use_dovetail {
            self.hc.spec_last_step = self.hc.steps;
            if probe {
                // Paid from the tokens; the threshold only follows full ones.
                self.hc.spec_tokens = self.hc.spec_tokens.saturating_sub(self.hc.steps - start);
            } else if expired {
                self.hc.spec_tokens = 0;
                self.hc.spec_threshold =
                    self.hc.spec_threshold.saturating_mul(2).min(SPECULATION_MAX);
            } else {
                self.hc.spec_threshold = (self.hc.spec_threshold / 2).max(SPECULATION_MIN);
                self.hc.spec_tokens = self.hc.spec_tokens.max(self.hc.spec_threshold);
            }
        }
        if expired {
            if self.hc.steps >= STEP_LIMIT {
                stop!();
            }
            Ok(None)
        } else {
            if matches!(&r, Ok(true)) {
                self.hc.heap.uf_union(a, b);
            }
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
    pub(super) fn h_proof_class(&self, x: V) -> Option<bool> {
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
            Sort(_) | Nat(_) | Str(_) | ByteArray(_) | Pi(..) => return Some(false),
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

    /// Cheap O(1) structural refutation for two non-proof values: returns
    /// `true` only when `x` and `y` are provably unequal without any reduction
    /// (distinct literals, or distinct constructors of the same inductive).
    #[inline(always)]
    fn h_obvious_clash(&mut self, x: V, y: V) -> bool {
        let (nx, ny) = (self.h_node(x), self.h_node(y));
        match (nx, ny) {
            (Nat(i), Nat(j)) => !nat_eq(i, j),
            (Str(i), Str(j)) => i.as_str() != j.as_str(),
            (ByteArray(i), ByteArray(j)) => i != j && i.as_bytes() != j.as_bytes(),
            (Const(c1, _), Const(c2, _)) if c1 != c2 => self.h_same_induct_ctors(c1, c2),
            (Const(c1, _), App(g, ..)) => {
                matches!(self.h_node(g), Const(c2, _) if c1 != c2 && self.h_same_induct_ctors(c1, c2))
            }
            (App(f, ..), Const(c2, _)) => {
                matches!(self.h_node(f), Const(c1, _) if c1 != c2 && self.h_same_induct_ctors(c1, c2))
            }
            (App(f, ..), App(g, ..)) if f != g => {
                matches!((self.h_node(f), self.h_node(g)), (Const(c1, _), Const(c2, _)) if c1 != c2 && self.h_same_induct_ctors(c1, c2))
            }
            _ => false,
        }
    }

    #[cold]
    #[inline(never)]
    fn h_same_induct_ctors(&mut self, c1: Name, c2: Name) -> bool {
        let Some(k1) = self.h_ctor(c1) else {
            return false;
        };
        let Some(k2) = self.h_ctor(c2) else {
            return false;
        };
        k1.induct == k2.induct
    }

    /// Classify `v` for numeric offset cancellation & native `Nat` reduction:
    /// - `2`: native `Nat` op (`Nat.succ` or `fc.native_op.is_some()`)
    /// - `1`: `HAdd.hAdd`/`Add.add` applied to `Nat`
    /// - `0`: neither
    #[inline]
    fn h_numeric_kind(&self, v: V) -> u8 {
        let App(f, s, len) = self.h_node(v) else {
            return 0;
        };
        if len != 1 && len != 2 && len != 4 && len != 6 {
            return 0;
        }
        let Const(k, ls) = self.h_node(f) else {
            return 0;
        };
        let names = self.hc_names();
        if ls.is_empty() {
            if len == 1 {
                return if k == names.succ || k == names.byte_array_size {
                    2
                } else {
                    0
                };
            }
            if len == 2 {
                if k == names.byte_array_get_as_nat
                    || (((names.nat_op_bloom >> (k.raw() & 63)) & 1) != 0
                        && self.fast_const(k).is_some_and(|fc| fc.native_op.is_some()))
                {
                    return 2;
                }
                return 0;
            }
        }
        if (k == names.hadd && len == 6) || (k == names.add && len == 4) {
            // SAFETY: `len >= 4`, index 0 is valid.
            let ty_arg = unsafe { *self.hc.args.add(s as usize) };
            if matches!(self.h_node(ty_arg), Const(c, c_ls) if c_ls.is_empty() && c == names.nat) {
                return 1;
            }
        }
        0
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
        if f != g && self.hc.heap.uf_find(f) != self.hc.heap.uf_find(g) {
            match (self.h_node(f), self.h_node(g)) {
                (Const(k, u), Const(l, v)) if k == l && self.h_same_levels(u, v)? => {}
                (Proj(k, i, x), Proj(l, j, y)) if k == l && i == j && self.h_eq(x, y)? => {}
                _ => return Ok(false),
            }
        }
        // A safe projection wrapper `λ p_0..p_{k-1} => Proj(S, _, #0)` discards
        // arguments `0..k-1` on unfold (`h_delta`), so when `n >= k` they do
        // not affect definitional equality; skipping them avoids comparing huge
        // implicit type telescopes (e.g. nested `PSigma`).
        let start = if let Const(k, u) = self.h_node(f)
            && let Some(fc) = self.fast_const(k)
            && fc.proj_arg != 0
            && n >= fc.proj_arg as usize
            && fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) == 0
            && u.len() == fc.params.len()
        {
            (fc.proj_arg - 1) as usize
        } else {
            0
        };
        let args = self.hc.args;
        let mut lookahead_done = false;
        for i in start..n {
            // SAFETY: arguments of valid applications `a` and `b`.
            let x = unsafe { *args.add(sa + i) };
            let y = unsafe { *args.add(sb + i) };
            if x == y {
                continue;
            }
            if self.hc.heap.uf_find(x) == self.hc.heap.uf_find(y) {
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
            // Before recursing into an uncached non-proof argument when later
            // arguments remain, scan them once for an immediate literal or
            // distinct-constructor clash (`perf/refute-cheap-last`).
            if !lookahead_done && i + 1 < n {
                lookahead_done = true;
                for j in (i + 1)..n {
                    let lx = unsafe { *args.add(sa + j) };
                    let ly = unsafe { *args.add(sb + j) };
                    if lx != ly && self.h_obvious_clash(lx, ly) {
                        let lpc = self.h_proof_class(lx).or_else(|| self.h_proof_class(ly));
                        if lpc == Some(false)
                            || (lpc.is_none() && !self.h_proof_argument_slow(lx)?)
                        {
                            return Ok(false);
                        }
                    }
                }
            }
            if !self.h_eq_after_miss(x, y, lo, hi)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn h_compare(&mut self, a: V, b: V) -> R<bool> {
        let path_base = self.hc.compare_path.len();
        let res = self.h_compare_loop(a, b, path_base);
        if self.hc.compare_path.len() > path_base {
            self.hc.compare_path.truncate(path_base);
        }
        res
    }

    #[inline(always)]
    fn h_compare_loop(&mut self, mut a: V, mut b: V, path_base: usize) -> R<bool> {
        let mut proof_tested = false;
        let mut observed = false;
        let mut disproved_checked = false;
        let start_steps = self.hc.steps;
        let mut orig_a = a;
        let mut orig_b = b;
        let mut path_len = 0usize;
        let mut last_a = a;
        let mut last_b = b;
        loop {
            if a == b {
                return Ok(true);
            }
            if a != last_a || b != last_b {
                if self.hc.heap.uf_find(a) == self.hc.heap.uf_find(b) {
                    return Ok(true);
                }
                let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                if let Some(v) = self.hc.equal_get(lo, hi) {
                    hc_count!(Counter::EqualHit);
                    return Ok(v);
                }
                last_a = a;
                last_b = b;
            }
            let mut congr_failed = false;
            // Fast-return leaf & binder heads before scanning for numeric
            // offsets (`h_numeric_kind` is only ever non-zero for `App`).
            match (self.h_node(a), self.h_node(b)) {
                (Sort(l), Sort(r)) => return self.h_univ_eq(l, r),
                (Pi(d, s), Pi(e, t)) | (Lam(d, s), Lam(e, t)) => {
                    return self.h_eq_binders(d, s, e, t);
                }
                (Nat(i), Nat(j)) => return Ok(nat_eq(i, j)),
                (Str(i), Str(j)) => return Ok(i.as_str() == j.as_str()),
                (ByteArray(i), ByteArray(j)) => return Ok(i == j || i.as_bytes() == j.as_bytes()),
                (App(..), App(..)) => {
                    // `x + k` against `y + l`: compare offsets before comparing
                    // arguments or evaluating, so that equal bases need neither.
                    let ka = self.h_numeric_kind(a);
                    if ka != 0 {
                        let kb = self.h_numeric_kind(b);
                        if kb != 0 {
                            match self.h_cancel_offsets(a, b)? {
                                Offsets::Decided(r) => return Ok(r),
                                Offsets::Bases(x, y) => {
                                    a = x;
                                    b = y;
                                    orig_a = x;
                                    orig_b = y;
                                    self.hc.compare_path.truncate(path_base);
                                    path_len = 0;
                                    continue;
                                }
                                Offsets::Unknown => {}
                            }
                        }
                    }
                    let (App(f, ..), App(g, ..)) = (self.h_node(a), self.h_node(b)) else {
                        unreachable!()
                    };
                    // An inductive type has no definition to unfold.
                    if f == g {
                        if !self.hc.speculating
                            && matches!(self.h_node(f), Const(k, _) if self.is_inductive(k))
                        {
                            return self.h_eq_args(a, b);
                        }
                        if !matches!(self.h_node(f), Lam(..) | Let(..) | Local(..)) {
                            match self.h_speculate(a, b, true)? {
                                Some(true) => return Ok(true),
                                Some(false) => congr_failed = true,
                                None => {}
                            }
                        }
                    }
                }
                (Proj(n, i, x), Proj(m, j, y))
                    if n == m
                        && i == j
                        && !matches!(self.h_node(self.h_head(x)), Const(k, _) if self.h_ctor(k).is_some())
                        && !matches!(self.h_node(self.h_head(y)), Const(k, _) if self.h_ctor(k).is_some())
                        && self.h_speculate(x, y, false)? == Some(true) =>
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
                    let (l, r) = self.hc.compare_path[path_base + k];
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
                if path_len < PAST_CAP {
                    self.hc.compare_path.push((a, b));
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
                // A closed Boolean computation against an open/stuck term that
                // has already burned steps: evaluate the closed side outside
                // the heap (`fast_eval`) instead of growing a huge heap.
                if self.hc.steps - start_steps >= 2048 {
                    let ta = self.h_top(a);
                    let tb = self.h_top(b);
                    if ta == 0
                        && tb != 0
                        && matches!(self.h_node(a), App(..) | Const(..) | Let(..) | Proj(..))
                    {
                        let ty = self.h_known_type(a)?;
                        if matches!(self.h_node(ty), Const(k, ls) if ls.is_empty() && k == self.hc_names().bool_ty) {
                            observed = true;
                            if let Some(v) = self.h_compute_bool(a)? {
                                a = v;
                                continue;
                            }
                        }
                    } else if tb == 0
                        && ta != 0
                        && matches!(self.h_node(b), App(..) | Const(..) | Let(..) | Proj(..))
                    {
                        let ty = self.h_known_type(b)?;
                        if matches!(self.h_node(ty), Const(k, ls) if ls.is_empty() && k == self.hc_names().bool_ty) {
                            observed = true;
                            if let Some(v) = self.h_compute_bool(b)? {
                                b = v;
                                continue;
                            }
                        }
                    }
                }
            }
            // Two closed non-proof computations that have already spent many
            // steps: ask `fast_eval_disprove_closed` on the initial un-unfolded
            // terms so unequal closed data structures (e.g. Arrays/Lists) fail
            // in the copying-GC VM instead of allocating millions of heap vals.
            if !disproved_checked
                && !self.hc.speculating
                && proof_tested
                && self.hc.steps - start_steps >= 2048
            {
                if self.h_top(orig_a) == 0 && self.h_top(orig_b) == 0 {
                    if self.hc.steps - start_steps >= 32_768
                        && (self.h_head(orig_a) != self.h_head(orig_b)
                            || self.hc.steps - start_steps >= 131_072)
                    {
                        disproved_checked = true;
                        let mark = self.arena.checkpoint();
                        let res = match self.h_quote(orig_a) {
                            Ok(Some(ea)) => match self.h_quote(orig_b) {
                                Ok(Some(eb)) => Ok(self.fast_eval_disprove_closed_uncached(ea, eb)),
                                Ok(None) => Ok(false),
                                Err(err) => Err(err),
                            },
                            Ok(None) => Ok(false),
                            Err(err) => Err(err),
                        };
                        self.arena.truncate(mark);
                        if res? {
                            return Ok(false);
                        }
                    }
                } else if self.h_head(a) != self.h_head(b) {
                    disproved_checked = true;
                    let ty = self.h_known_type(a)?;
                    let names = self.hc_names();
                    let is_bool_or_nat = matches!(
                        self.h_node(ty),
                        Const(k, ls) if ls.is_empty() && (k == names.bool_ty || k == names.nat)
                    );
                    if is_bool_or_nat {
                        let mark = self.arena.checkpoint();
                        let res = match self.h_quote_open(a) {
                            Ok(Some(ea)) => match self.h_quote_open(b) {
                                Ok(Some(eb)) => Ok(self.fast_eval_disprove_open(ea, eb)),
                                Ok(None) => Ok(false),
                                Err(err) => Err(err),
                            },
                            Ok(None) => Ok(false),
                            Err(err) => Err(err),
                        };
                        self.arena.truncate(mark);
                        if res? {
                            return Ok(false);
                        }
                    }
                }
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
            let (left, right) = if !disproved_checked
                && !self.hc.speculating
                && proof_tested
                && self.h_head(a) != self.h_head(b)
            {
                let Some(l) = self.h_bounded_core(a)? else {
                    continue;
                };
                let Some(r) = self.h_bounded_core(b)? else {
                    continue;
                };
                (l, r)
            } else {
                (self.h_core(a)?, self.h_core(b)?)
            };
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
            let na = self.h_numeric_kind(a) == 2;
            let nb = self.h_numeric_kind(b) == 2;
            // As in Lean's lazy delta loop, only prefer unfolding the other
            // side or evaluating native literals when both sides are closed.
            let closed = (na || nb) && self.h_top(a) == 0 && self.h_top(b) == 0;
            if na && !nb && hb.is_some() && closed {
                observe!(self.decision(a, Some(b), "right", "nat", "continue"););
                b = self.h_delta(b, "right")?;
                continue;
            }
            if nb && !na && ha.is_some() && closed {
                observe!(self.decision(a, Some(b), "left", "nat", "continue"););
                a = self.h_delta(a, "left")?;
                continue;
            }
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
            if !congr_failed && ha.is_none() && hb.is_none() {
                // Tail-loop deep unary local chains (`s (s (s ... z))` as in
                // Church numerals) so comparing them stays O(1) stack and avoids
                // filling `equal1` with 30k one-shot intermediate pairs.
                if let (App(f, sa, 1), App(g, sb, 1)) = (self.h_node(a), self.h_node(b))
                    && f == g
                    && matches!(self.h_node(f), Local(..))
                {
                    let x = unsafe { *self.hc.args.add(sa as usize) };
                    let y = unsafe { *self.hc.args.add(sb as usize) };
                    let ty = self.h_known_type(a)?;
                    if matches!(self.h_node(ty), Local(..))
                        && (self.h_proof_class(x) == Some(false)
                            || !self.h_proof_argument_slow(x)?)
                    {
                        a = x;
                        b = y;
                        orig_a = x;
                        orig_b = y;
                        proof_tested = false;
                        observed = false;
                        disproved_checked = false;
                        self.hc.compare_path.truncate(path_base);
                        path_len = 0;
                        continue;
                    }
                }
                if self.h_eq_args(a, b)? {
                    return Ok(true);
                }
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
                (Nat(_), _) => {
                    let x = self.h_expand_literal(a)?;
                    return if x == a { Ok(false) } else { self.h_eq_args(x, b) };
                }
                (_, Nat(_)) => {
                    let y = self.h_expand_literal(b)?;
                    return if y == b { Ok(false) } else { self.h_eq_args(a, y) };
                }
                (Str(_), _) if !self.format_v32 => {
                    let x = self.h_expand_literal(a)?;
                    return if x == a { Ok(false) } else { self.h_eq_args(x, b) };
                }
                (_, Str(_)) if !self.format_v32 => {
                    let y = self.h_expand_literal(b)?;
                    return if y == b { Ok(false) } else { self.h_eq_args(a, y) };
                }
                _ => {}
            }
            if self.h_try_eta_rec(a, b)? || self.h_try_eta_rec(b, a)? {
                hc_count!(Counter::Eta);
                observe!(self.decision(a, Some(b), "", "eta_rec", "eq"););
                return Ok(true);
            }
            if self.h_struct_eta(a, b)? || self.h_struct_eta(b, a)? {
                hc_count!(Counter::StructEta);
                observe!(self.decision(a, Some(b), "", "struct_eta", "eq"););
                return Ok(true);
            }
            // Any two values of a unit-like type (structure with `hasEta` whose
            // fields are all unit-like or proofs, or a Pi into a unit-like type)
            // are definitionally equal (Lean PR #15372 / #16896).
            if !matches!(self.h_node(a), Sort(_) | Pi(..)) {
                let ty = self.h_known_type(a)?;
                if self.h_is_unit_like(ty)? {
                    let t = self.h_known_type(b)?;
                    return self.h_eq(ty, t);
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

    /// Partial application of a recursor with rule K or an eta-expandable
    /// structure major: eta-expand up to the major premise and iota-reduce
    /// (Lean PR #15374).
    fn h_try_eta_rec(&mut self, rec_term: V, other: V) -> R<bool> {
        let Const(n, us) = self.h_node(self.h_head(rec_term)) else {
            return Ok(false);
        };
        if !self
            .fast_const(n)
            .is_some_and(|fc| fc.flags & FLAG_RECURSOR != 0)
        {
            return Ok(false);
        }
        let Some(rec) = self.recursors.get(&n) else {
            return Ok(false);
        };
        if rec.rules.is_empty() || (rec.k_indices.is_none() && rec.structure.is_none()) {
            return Ok(false);
        }
        let major_idx = rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices;
        let cur_args = self.h_slice(rec_term).len();
        if cur_args > major_idx {
            return Ok(false);
        }
        let n_exps = major_idx + 1 - cur_args;
        let mut s_ty = self.h_known_type(rec_term)?;
        let mut o_ty = self.h_known_type(other)?;
        let mut top = merge(self.h_top(rec_term), self.h_top(other));
        let mut fvars = Args::new();
        for _ in 0..n_exps {
            let Ok((d1, sc1)) = self.h_pi(s_ty) else {
                return Ok(false);
            };
            let Ok((d2, sc2)) = self.h_pi(o_ty) else {
                return Ok(false);
            };
            if !self.h_eq(d1, d2)? {
                return Ok(false);
            }
            let fv = self.h_eigen(d1, merge(top, merge(self.h_top(s_ty), self.h_top(o_ty))));
            top = merge(top, self.h_top(fv));
            fvars.push(fv);
            s_ty = self.h_inst(sc1, fv)?;
            o_ty = self.h_inst(sc2, fv)?;
        }
        let applied = self.h_apps(rec_term, fvars.as_slice());
        let reduced = self.h_iota(applied, n, us)?;
        if reduced == applied {
            return Ok(false);
        }
        let other_applied = self.h_apps(other, fvars.as_slice());
        self.h_eq(reduced, other_applied)
    }

    /// Whether `t` is unit-like: a Pi type whose codomain is unit-like, or a
    /// structure with `hasEta` whose fields are all propositions or unit-like
    /// types (Lean PR #15372 / #16896).
    fn h_is_unit_like(&mut self, mut t: V) -> R<bool> {
        let orig = t;
        if let Some(&cached) = self.hc.unit_like.get(&orig) {
            return Ok(cached);
        }
        self.h_start()?;
        let res = (|| -> R<bool> {
            t = self.h_whnf(t)?;
            if !self.format_v32 {
                let Const(i_name, _) = self.h_node(self.h_head(t)) else {
                    return Ok(false);
                };
                return Ok(matches!(self.h_structure(i_name), Some((_, 0))));
            }
            if t != orig
                && let Some(&cached) = self.hc.unit_like.get(&t)
            {
                return Ok(cached);
            }
            while let Pi(d, s) = self.h_node(t) {
                let x = self.h_eigen(d, self.h_top(t));
                let b = self.h_inst(s, x)?;
                t = self.h_whnf(b)?;
            }
            let Const(i_name, levels) = self.h_node(self.h_head(t)) else {
                return Ok(false);
            };
            let Some((ctor, fields)) = self.h_structure(i_name) else {
                return Ok(false);
            };
            if fields == 0 {
                return Ok(true);
            }
            let args = self.h_args_of(t);
            let mut ctor_ty = self.h_const_type(ctor, levels)?;
            for &arg in args.as_slice() {
                let (_, s) = self.h_pi(ctor_ty)?;
                ctor_ty = self.h_inst(s, arg)?;
            }
            for _ in 0..fields {
                let w = self.h_whnf(ctor_ty)?;
                let Pi(hd, s) = self.h_node(w) else {
                    return Ok(false);
                };
                if !self.h_prop(hd)? && !self.h_is_unit_like(hd)? {
                    return Ok(false);
                }
                let x = self.h_eigen(hd, self.h_top(w));
                ctor_ty = self.h_inst(s, x)?;
            }
            Ok(true)
        })();
        self.h_finish();
        if let Ok(yes) = res {
            // Reduction stops early in derivations (`h_delta`).
            if yes || !self.hc.derive.deriving {
                self.hc.unit_like.insert(orig, yes);
            }
        }
        res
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
        let total = (c.params + c.fields) as usize;
        let cur_len = self.h_slice(v).len();
        if cur_len > total {
            return Ok(false);
        }
        // When both sides are already applications of the same structure
        // constructor with the same arity, `h_eq_args` has already checked
        // (and refuted) their fields; repeating via `Proj` is redundant.
        if self.h_head(v) == self.h_head(x) && self.h_slice(x).len() == cur_len {
            return Ok(false);
        }
        let mut t = self.h_known_type(v)?;
        let s = self.h_known_type(x)?;
        if !self.h_eq(t, s)? {
            return Ok(false);
        }
        let (full_v, full_x) = if cur_len < total {
            // Partial constructor application eta (Lean PR #15373).
            let mut fvars = Args::new();
            let mut top = merge(self.h_top(v), self.h_top(x));
            for _ in cur_len..total {
                let Ok((hd, scope)) = self.h_pi(t) else {
                    return Ok(false);
                };
                let fv = self.h_eigen(hd, merge(top, self.h_top(t)));
                top = merge(top, self.h_top(fv));
                fvars.push(fv);
                t = self.h_inst(scope, fv)?;
            }
            (
                self.h_apps(v, fvars.as_slice()),
                self.h_apps(x, fvars.as_slice()),
            )
        } else {
            (v, x)
        };
        let args = self.h_args_of(full_v);
        for i in 0..c.fields {
            let p = self.h_v(Proj(owner, i, full_x));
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

    /// `x` as a literal, if it is closed and reduces in very few steps.
    fn h_cheap_number(&mut self, x: V) -> R<Option<NatLit>> {
        if let Nat(n) = self.h_node(x) {
            return Ok(Some(n));
        }
        if self.h_top(x) != 0 {
            return Ok(None);
        }
        self.h_bounded_number_within(x, CHEAP_OFFSET_EVAL)
    }

    /// `x` reduced to a literal within a speculation budget: `None` when it
    /// is not a literal or the budget runs out.
    pub(super) fn h_bounded_number(&mut self, x: V) -> R<Option<NatLit>> {
        self.h_bounded_number_within(x, BOUNDED_EVAL)
    }

    fn h_bounded_number_within(&mut self, x: V, cap: u64) -> R<Option<NatLit>> {
        let (budget, speculating) = (self.hc.budget, self.hc.speculating);
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        let limit = (self.hc.steps + cap).min(budget);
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

    /// One `h_core` reduction bounded to 32,768 steps so a single expensive
    /// recursor major premise cannot burn millions of HC steps before
    /// `fast_eval_disprove_{closed,open}` gets a chance to run.
    fn h_bounded_core(&mut self, x: V) -> R<Option<V>> {
        let (budget, speculating) = (self.hc.budget, self.hc.speculating);
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        let limit = (self.hc.steps + 32_768).min(budget);
        self.hc.budget = limit;
        self.hc.speculating = true;
        let r = self.h_core(x);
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

    /// The weak head normal form of `x` within a speculation budget: `None`
    /// when the budget runs out.
    fn h_bounded_whnf(&mut self, x: V) -> R<Option<V>> {
        let (budget, speculating) = (self.hc.budget, self.hc.speculating);
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        let limit = (self.hc.steps + OBSERVE_WHNF_BUDGET).min(budget);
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
