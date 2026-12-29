//! Definitional equality. The rules are Lean's; what is tried first, and on
//! what budget, is this checker's own.

use super::eval::pair;
use super::*;

/// A reduction may go on this far beyond the budget of the guess it is part
/// of (its result is kept, so the work is not lost), and one side of a
/// comparison this far before the other gets its turn.
const WHNF_SLACK: u64 = 4096;
const WHNF_WAIT: u64 = 8192;
/// From this many steps on, all pairs found equal are kept.
const EQ_ALL: u64 = 1 << 17;

#[derive(PartialEq, Eq)]
enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

impl Fk {
    pub(super) fn def_eq(&mut self, a: V, b: V) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if self.spent() {
            return Ok(false);
        }
        count!(self, DefEq);
        let r = self.def_eq_core(a, b)?;
        if r {
            self.put_eq(a, b);
        }
        Ok(r)
    }

    #[inline(always)]
    fn known_eq(&self, a: V, b: V) -> bool {
        let k = pair_key(a, b);
        if self.eq_last[spot(k, EQUAL_BITS)] == k {
            return true;
        }
        if self.steps < EQ_ALL {
            return false;
        }
        self.eq_yes[usize::from((a | b) & OPEN != 0)].contains_key(&k)
    }

    pub(super) fn put_eq(&mut self, a: V, b: V) {
        let k = pair_key(a, b);
        self.eq_last[spot(k, EQUAL_BITS)] = k;
        if self.steps >= EQ_ALL {
            self.eq_yes[usize::from((a | b) & OPEN != 0)].insert(k, ());
        }
    }

    /// Does the row find the same in both frames?
    fn same_reads(&mut self, ra: u32, ta: *const V, ca: u64, rb: u32, tb: *const V, cb: u64) -> bool {
        if self.meta(ra) & UNIV_PARAM_BIT != 0 && ca as u32 != cb as u32 {
            return false;
        }
        // Copies read equally many variables, each its own.
        let (mut m, mut k) = (self.reads(ra), self.reads(rb));
        if (m | k) >> 63 != 0 || m.count_ones() != k.count_ones() {
            return false;
        }
        while m != 0 {
            // SAFETY: each frame has a cell for every variable of its row.
            if unsafe { *ta.add(m.trailing_zeros() as usize) != *tb.add(k.trailing_zeros() as usize) } {
                return false;
            }
            m &= m - 1;
            k &= k - 1;
        }
        true
    }

    /// Two functions or two function types: domain by domain, then what is
    /// inside at the same variables.
    #[inline(never)]
    fn def_eq_binding(&mut self, a: V, b: V) -> R<bool> {
        self.deep()?;
        let (da, db) = (self.dom(a)?, self.dom(b)?);
        if da != db && !self.def_eq(da, db)? {
            return Ok(false);
        }
        let open0 = self.open_ty.len();
        if self.tag(a) == T_PILAM || self.tag(b) == T_PILAM {
            let x = if self.body_reads0(a) || self.body_reads0(b) { self.open_local(db)? } else { PH };
            let (ba, bb) = (self.inst(a, x)?, self.inst(b, x)?);
            let r = self.def_eq(ba, bb)?;
            self.close_locals(open0);
            return Ok(r);
        }
        let want = if self.tag(a) == T_LAM { 1 } else { 2 };
        let (mut ra, mut rb) = (self.at(a).a, self.at(b).a);
        let mut depth = 0u32;
        let (mut x, mut y) = (ra, rb);
        while self.word(x) >> 62 == want && self.word(y) >> 62 == want {
            depth += 1;
            x = pair(self.word(x)).1;
            y = pair(self.word(y)).1;
        }
        let save = self.fsp;
        let (mut ta, mut ca) = self.open_frame(a, depth)?;
        let (mut tb, mut cb) = self.open_frame(b, depth)?;
        let mut r = false;
        let mut d = db;
        let mut k = 1;
        loop {
            let (xb, yb) = (pair(self.word(ra)).1, pair(self.word(rb)).1);
            let l = if self.reads0(xb) || self.reads0(yb) { self.open_local(d)? } else { PH };
            // SAFETY: both frames have room for `depth` cells.
            unsafe {
                ta = ta.sub(1);
                *ta = l;
                tb = tb.sub(1);
                *tb = l;
            }
            ca += CELL;
            cb += CELL;
            ra = xb;
            rb = yb;
            if self.first_copy(ra) == self.first_copy(rb) && self.same_reads(ra, ta, ca, rb, tb, cb) {
                r = true;
                break;
            }
            if k == depth {
                let (ba, bb) = (self.value(ra, ta, ca)?, self.value(rb, tb, cb)?);
                r = self.def_eq(ba, bb)?;
                break;
            }
            let dx = self.value(pair(self.word(ra)).0, ta, ca)?;
            d = self.value(pair(self.word(rb)).0, tb, cb)?;
            if dx != d && !self.def_eq(dx, d)? {
                break;
            }
            k += 1;
        }
        self.close_locals(open0);
        self.fsp = save;
        Ok(r)
    }

    #[inline(always)]
    fn quick(&mut self, a: V, b: V) -> R<u8> {
        if a == b || self.known_eq(a, b) {
            return Ok(Q_TRUE);
        }
        let lit = |t: u32| t == T_NAT || t == T_STR || t == T_BYTES;
        let (mut ta, mut tb) = (self.tag(a), self.tag(b));
        if ta == T_PILAM {
            ta = T_PI;
        }
        if tb == T_PILAM {
            tb = T_PI;
        }
        if ta == tb {
            match ta {
                T_LAM | T_PI => {
                    return Ok(if self.def_eq_binding(a, b)? { Q_TRUE } else { Q_FALSE });
                }
                T_SORT => {
                    let r = self.univ_eq(self.level(a), self.level(b))?;
                    return Ok(if r { Q_TRUE } else { Q_FALSE });
                }
                // Equal literals are the same value.
                T_NAT | T_STR | T_BYTES => return Ok(Q_FALSE),
                _ => {}
            }
        } else if lit(ta) && lit(tb) {
            return Ok(Q_FALSE);
        }
        Ok(Q_UNDEF)
    }

    /// The arguments that two applications need not have in common to be
    /// equal.
    #[inline(always)]
    fn skip_args(&self, v: V) -> u64 {
        let h = self.at(v).a;
        if self.tag(h) != T_CONST {
            return 0;
        }
        let ci = self.info(h);
        if u64::from(self.nargs(v)) >= (ci >> CI_ARITY_SHIFT) & 127 { ci & CI_SKIP } else { 0 }
    }

    /// The `i`-th from the end of `n` arguments is among them.
    #[inline(always)]
    fn skipped(skip: u64, n: u32, i: u32) -> bool {
        let k = n - 1 - i;
        k < CI_ARGS && (skip >> k) & 1 != 0
    }

    /// Lean compares the last arguments first.
    fn def_eq_args(&mut self, a: V, b: V) -> R<bool> {
        let n = self.nargs(a);
        if n != self.nargs(b) {
            return Ok(false);
        }
        let (x, y) = (self.rest(a), self.rest(b));
        let skip = self.skip_args(a);
        for i in 0..n {
            // SAFETY: both have `n` arguments.
            let (p, q) = unsafe { (*x.add(i as usize), *y.add(i as usize)) };
            if p == q || Self::skipped(skip, n, i) {
                continue;
            }
            if !self.def_eq(p, q)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The same function with as many arguments on both sides (its universe
    /// levels, or the structure it is projected from, may still differ).
    fn same_call(&self, a: V, b: V) -> bool {
        let (x, y) = (self.at(a), self.at(b));
        if x.w & 15 != T_APP || x.w != y.w {
            return false;
        }
        if x.a == y.a {
            return true;
        }
        let (f, g) = (self.at(x.a), self.at(y.a));
        if f.w != g.w {
            return false;
        }
        match f.w & 15 {
            T_CONST => f.a == g.a,
            // `f.i a` and `g.i b`: worth a look if `f` and `g` are the same
            // call in turn.
            T_PROJ => f.a == g.a && self.same_call(f.b, g.b),
            _ => false,
        }
    }

    /// A call of it may be more than its head and arguments.
    fn may_reduce(&self, h: V) -> bool {
        let n = self.at(h);
        match n.w & 15 {
            T_LOCAL => false,
            T_CONST => n.w & (F_DELTA | F_CORE) != 0,
            _ => true,
        }
    }

    /// Of a `same_call`.
    fn def_eq_heads(&mut self, f: V, g: V) -> R<bool> {
        if f == g {
            return Ok(true);
        }
        if self.tag(f) == T_CONST {
            return self.same_levels(self.lvls(f), self.lvls(g));
        }
        self.def_eq(f, g)
    }

    /// Equal heads and arguments, for a `same_call`.
    fn def_eq_call(&mut self, a: V, b: V) -> R<bool> {
        Ok(self.def_eq_heads(self.at(a).a, self.at(b).a)? && self.def_eq_args(a, b)?)
    }

    /// The arguments, in a guess that remembers which were too much: the
    /// pair of arguments that used the budget up is kept with what it had,
    /// and is not tried again on less.
    fn guess_args(&mut self, a: V, b: V) -> R<bool> {
        let n = self.nargs(a);
        let skip = self.skip_args(a);
        for i in 0..n {
            // SAFETY: both have `n` arguments.
            let (x, y) = unsafe { (*self.rest(a).add(i as usize), *self.rest(b).add(i as usize)) };
            if x == y || Self::skipped(skip, n, i) {
                continue;
            }
            let pk = pair_key(x, y);
            if !self.eq_out.is_empty()
                && let Some(&had) = self.eq_out.get(&pk)
                && u64::from(had) >= self.step_stop.saturating_sub(self.steps)
            {
                self.cut = true;
                return Ok(false);
            }
            let from = self.steps;
            if self.def_eq(x, y)? {
                continue;
            }
            if self.spent() {
                let k = self.steps - from;
                self.eq_out.insert(pk, k.min(u64::from(u32::MAX)) as u32);
            }
            return Ok(false);
        }
        Ok(true)
    }

    /// Run the comparison `f` on a budget: this one, or if it is 0 what the
    /// work done so far has earned. Its answer is 1 or 0; -1 says that the
    /// budget did not suffice, now or at an earlier try for the same key. A
    /// guess within a guess runs on the budget of the outer one.
    fn guess(&mut self, key: u64, budget: u64, f: impl FnOnce(&mut Self) -> R<bool>) -> R<i8> {
        count!(self, Guess);
        if self.probing {
            return Ok(i8::from(f(self)?));
        }
        let budget = if budget == 0 { self.probe.next(self.steps) } else { budget };
        if !self.eq_out.is_empty()
            && let Some(&had) = self.eq_out.get(&key)
            && u64::from(had) >= budget
        {
            return Ok(-1);
        }
        let (from, hard0) = (self.steps, self.step_hard);
        let (stk0, open0, fsp0) = (self.stk.len(), self.open_ty.len(), self.fsp);
        if budget < self.step_limit.saturating_sub(self.steps) {
            self.step_stop = self.steps + budget;
        }
        if budget + WHNF_SLACK < self.step_hard.saturating_sub(self.steps) {
            self.step_hard = self.steps + budget + WHNF_SLACK;
        }
        self.probing = true;
        self.cut = false;
        let r = match f(self) {
            Ok(true) => 1,
            Ok(false) => {
                if self.cut || self.spent() {
                    -1
                } else {
                    0
                }
            }
            Err(Stop::Budget) => {
                // What was found out on the way stands: every fact is noted
                // when it is complete. Only the work in progress is dropped.
                self.stk.truncate(stk0);
                self.fsp = fsp0;
                self.close_locals(open0);
                -1
            }
            Err(Stop::Fail) => return Err(Stop::Fail),
        };
        self.probing = false;
        self.step_stop = u64::MAX;
        self.step_hard = hard0;
        if r >= 0 || self.cut {
            self.probe.ended(self.steps - from);
        } else {
            self.probe.ran_out(self.steps - from);
            // Worth another try only on a much larger budget.
            self.eq_out.insert(key, (budget.saturating_mul(2)).min(u64::from(u32::MAX)) as u32);
        }
        Ok(r)
    }

    /// The arguments of a `same_call` on a budget: 1, 0, or -1 for "cannot
    /// say".
    fn probe_call(&mut self, a: V, b: V, budget: u64) -> R<i8> {
        count!(self, ProbeCall);
        let pk = pair_key(a, b);
        if !self.eq_no.is_empty() && self.eq_no.contains_key(&pk) {
            return Ok(0);
        }
        // Where nothing can reduce there is no other way, so nothing to
        // save.
        let r = if self.probing || !self.may_reduce(self.at(a).a) {
            i8::from(self.def_eq_call(a, b)?)
        } else {
            self.guess(pk, budget, |fk| {
                Ok(fk.def_eq_heads(fk.at(a).a, fk.at(b).a)? && fk.guess_args(a, b)?)
            })?
        };
        if r == 0 && !self.spent() {
            self.eq_no.insert(pk, ());
        }
        Ok(r)
    }

    fn def_eq_app(&mut self, a: V, b: V) -> R<bool> {
        let (x, y) = (*self.at(a), *self.at(b));
        if x.w & 15 != T_APP || x.w != y.w {
            return Ok(false);
        }
        if !self.eq_no.is_empty() && self.eq_no.contains_key(&pair_key(a, b)) {
            return Ok(false);
        }
        if !self.def_eq(x.a, y.a)? {
            return Ok(false);
        }
        let n = self.nargs(a);
        let skip = if self.tag(x.a) == T_CONST && self.is_const(y.a, self.at(x.a).a) {
            self.skip_args(a)
        } else {
            0
        };
        for i in (0..n).rev() {
            if Self::skipped(skip, n, i) {
                continue;
            }
            // SAFETY: both have `n` arguments.
            let (p, q) = unsafe { (*self.rest(a).add(i as usize), *self.rest(b).add(i as usize)) };
            if !self.def_eq(p, q)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn proof_irrel(&mut self, a: V, b: V) -> R<u8> {
        let ka = self.known_proof(a);
        if ka == Q_FALSE {
            return Ok(Q_UNDEF);
        }
        if ka == Q_UNDEF {
            // Of terms that are equal both are proofs or none is.
            let kb = self.known_proof(b);
            if kb == Q_FALSE || (kb == Q_UNDEF && !self.is_proof(a)?) {
                return Ok(Q_UNDEF);
            }
        }
        let (ta, tb) = (self.type_of(a)?, self.type_of(b)?);
        Ok(if self.def_eq(ta, tb)? { Q_TRUE } else { Q_FALSE })
    }

    fn try_unfold_proj_app(&mut self, e: V) -> R<Option<V>> {
        if self.tag(self.head(e)) == T_PROJ {
            let n = self.whnf_core(e, false)?;
            if n != e {
                return Ok(Some(n));
            }
        }
        Ok(None)
    }

    /// Unfolds, or is a projection that may reduce.
    fn can_step(&mut self, v: V) -> R<bool> {
        if self.tag(self.head(v)) == T_PROJ {
            return Ok(self.whnf_core(v, false)? != v);
        }
        Ok(self.may_unfold(v))
    }

    /// One unfolding, and what follows from it.
    fn step(&mut self, v: V) -> R<V> {
        if self.tag(self.head(v)) == T_PROJ {
            return self.whnf_core(v, false);
        }
        match self.unfold(v)? {
            Some(u) => self.whnf_core(u, true),
            None => Ok(v),
        }
    }

    /// A step, or if `far` all of them, unless it takes long: `None` when
    /// the budget did not suffice.
    fn step_on_budget(&mut self, v: V, budget: u64, far: bool) -> R<Option<V>> {
        let mut u = v;
        // The structure that a field is of may take long to reduce.
        let field = !far && self.at(v).m3 == 0 && self.is_field_call(v);
        if !far && !field {
            if let Some(x) = self.unfold(v)? {
                u = x;
            }
            match self.tag(u) {
                T_APP | T_PROJ => {}
                _ => return Ok(Some(u)),
            }
            let m = self.at(u).m1;
            if m != 0 && self.may_core(u) {
                return Ok(Some(m));
            }
        }
        let go = |fk: &mut Self| -> R<V> {
            let mut u = u;
            if field && let Some(x) = fk.unfold(v)? {
                u = x;
            }
            if far { fk.whnf(u) } else { fk.whnf_core(u, true) }
        };
        if self.probing {
            // On that budget.
            return go(self).map(Some);
        }
        let hard0 = self.step_hard;
        let (stk0, open0, fsp0) = (self.stk.len(), self.open_ty.len(), self.fsp);
        if budget < self.step_hard.saturating_sub(self.steps) {
            self.step_hard = self.steps + budget;
        }
        let r = match go(self) {
            Ok(r) => Some(r),
            Err(Stop::Budget) => {
                self.stk.truncate(stk0);
                self.fsp = fsp0;
                self.close_locals(open0);
                None
            }
            Err(Stop::Fail) => return Err(Stop::Fail),
        };
        self.step_hard = hard0;
        Ok(r)
    }

    /// The same whatever it takes. But that may be for ever, as with a
    /// recursion on a large number, where Lean never gets to: it compares
    /// the arguments of two calls before it unfolds them, whatever that
    /// takes. So while this is not settled for an earlier pair, it and the
    /// step get more and more by turns. True if that pair is equal; else
    /// what `v` has become.
    fn step_or_settle(&mut self, v: V, far: bool, pair: &mut Unsettled) -> R<(bool, V)> {
        let mut budget = WHNF_WAIT;
        while pair.t != 0 && !self.probing && budget < self.step_limit / 64 {
            if let Some(out) = self.step_on_budget(v, budget, far)? {
                return Ok((false, out));
            }
            budget *= 8;
            let r = self.probe_call(pair.t, pair.s, budget)?;
            if r == 1 {
                return Ok((true, v));
            }
            if r == 0 {
                pair.t = 0;
            }
        }
        let out = if far { self.whnf(v)? } else { self.step(v)? };
        Ok((false, out))
    }

    fn lazy_delta_step(&mut self, t_n: &mut V, s_n: &mut V, pair: &mut Unsettled) -> R<Status> {
        let (d_t, d_s) = (self.delta_height(*t_n), self.delta_height(*s_n));
        match (d_t, d_s) {
            (None, None) => return Ok(Status::Unknown),
            (Some(_), None) => {
                // If `s_n` is a projection application, unfold that instead.
                if let Some(s) = self.try_unfold_proj_app(*s_n)? {
                    *s_n = s;
                } else {
                    // `s_n` is as far as it goes, and nothing on `t_n`'s way
                    // there can be equal to it before `t_n` has got as far.
                    let (eq, out) = self.step_or_settle(*t_n, true, pair)?;
                    if eq {
                        return Ok(Status::Equal);
                    }
                    *t_n = out;
                }
            }
            (None, Some(_)) => {
                if let Some(t) = self.try_unfold_proj_app(*t_n)? {
                    *t_n = t;
                } else {
                    let (eq, out) = self.step_or_settle(*s_n, true, pair)?;
                    if eq {
                        return Ok(Status::Equal);
                    }
                    *s_n = out;
                }
            }
            (Some(ht), Some(hs)) => {
                // Lean's order of reducibility hints: an abbreviation first,
                // then the greater height, an opaque definition last.
                if ht > hs {
                    let (eq, out) = self.step_or_settle(*t_n, false, pair)?;
                    if eq {
                        return Ok(Status::Equal);
                    }
                    *t_n = out;
                } else if ht < hs {
                    let (eq, out) = self.step_or_settle(*s_n, false, pair)?;
                    if eq {
                        return Ok(Status::Equal);
                    }
                    *s_n = out;
                } else {
                    if self.tag(*t_n) == T_APP
                        && self.tag(*s_n) == T_APP
                        && self.at(self.head(*t_n)).a == self.at(self.head(*s_n)).a
                        && ht != 0
                        && ht != u32::MAX
                    {
                        // Same head: equal arguments settle it without
                        // unfolding.
                        if self.same_call(*t_n, *s_n) {
                            let r = self.probe_call(*t_n, *s_n, 0)?;
                            if r == 1 {
                                return Ok(Status::Equal);
                            }
                            if r < 0 {
                                *pair = Unsettled { t: *t_n, s: *s_n };
                            }
                        }
                        if self.spent() {
                            return Ok(Status::Diff);
                        }
                    }
                    // Both sides. What takes long waits: the other may
                    // meanwhile become what this one is.
                    let (t0, s0) = (*t_n, *s_n);
                    let done_t = self.step_on_budget(t0, WHNF_WAIT, false)?;
                    if let Some(x) = done_t {
                        *t_n = x;
                        if x == s0 {
                            return Ok(Status::Equal);
                        }
                    }
                    let done_s = self.step_on_budget(s0, WHNF_WAIT, false)?;
                    if let Some(x) = done_s {
                        *s_n = x;
                        if x == t0 {
                            return Ok(Status::Equal);
                        }
                    }
                    if done_t.is_none() {
                        let (eq, out) = self.step_or_settle(t0, false, pair)?;
                        if eq {
                            return Ok(Status::Equal);
                        }
                        *t_n = out;
                    }
                    if done_s.is_none() {
                        let (eq, out) = self.step_or_settle(s0, false, pair)?;
                        if eq {
                            return Ok(Status::Equal);
                        }
                        *s_n = out;
                    }
                }
            }
        }
        Ok(match self.quick(*t_n, *s_n)? {
            Q_TRUE => Status::Equal,
            Q_FALSE => Status::Diff,
            _ => Status::Continue,
        })
    }

    /// What a number is the successor of, if it shows that it is one.
    fn is_nat_succ(&mut self, v: V) -> R<Option<V>> {
        let n = *self.at(v);
        if n.w & 15 == T_NAT {
            let k = self.nat_of(v);
            if k.is_zero() {
                return Ok(None);
            }
            return self.mk_nat(k.pred()).map(Some);
        }
        let succ = self.names().succ;
        if n.w & 15 == T_APP && n.w >> SUB_SHIFT == 1 && self.is_const0(n.a, succ) {
            // SAFETY: the one argument.
            return Ok(Some(unsafe { *self.rest(v) }));
        }
        Ok(None)
    }

    fn def_eq_offset(&mut self, t: V, s: V) -> R<u8> {
        if !self.has_nat {
            return Ok(Q_UNDEF);
        }
        self.names();
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Q_TRUE);
        }
        let Some(pt) = self.is_nat_succ(t)? else { return Ok(Q_UNDEF) };
        let Some(ps) = self.is_nat_succ(s)? else { return Ok(Q_UNDEF) };
        Ok(if self.def_eq_core(pt, ps)? { Q_TRUE } else { Q_FALSE })
    }

    #[inline(never)]
    fn lazy_delta(&mut self, t_n: &mut V, s_n: &mut V, mut pair: Unsettled) -> R<u8> {
        // What the two sides were before their last steps. Each side stays
        // equal to all it has been, so meeting an earlier form of the other
        // settles it.
        let (mut was_t, mut was_s) = ([0 as V; 4], [0 as V; 4]);
        let (mut nt, mut ns) = (0usize, 0usize);
        loop {
            self.tick()?;
            count!(self, LazyDelta);
            if self.spent() {
                return Ok(Q_FALSE);
            }
            let r = self.def_eq_offset(*t_n, *s_n)?;
            if r != Q_UNDEF {
                return Ok(r);
            }
            let (t0, s0) = (*t_n, *s_n);
            let mut stepped = false;
            if !Self::is_open(*t_n) && !Self::is_open(*s_n) {
                // Computing a number can be any amount of work. While only
                // one side is such a computation, the other is unfolded
                // first: it may turn out to be the same one.
                let (ot, os) = (self.is_nat_op(*t_n), self.is_nat_op(*s_n));
                if ot != os && self.can_step(if ot { *s_n } else { *t_n })? {
                    if ot {
                        *s_n = self.step(*s_n)?;
                    } else {
                        *t_n = self.step(*t_n)?;
                    }
                    let q = self.quick(*t_n, *s_n)?;
                    if q != Q_UNDEF {
                        return Ok(q);
                    }
                    stepped = true;
                } else {
                    if ot && os && self.same_call(*t_n, *s_n) && self.probe_call(*t_n, *s_n, 0)? == 1 {
                        return Ok(Q_TRUE);
                    }
                    if let Some(v) = self.reduce_nat(*t_n)? {
                        return Ok(if self.def_eq_core(v, *s_n)? { Q_TRUE } else { Q_FALSE });
                    }
                    if let Some(v) = self.reduce_nat(*s_n)? {
                        return Ok(if self.def_eq_core(*t_n, v)? { Q_TRUE } else { Q_FALSE });
                    }
                }
            }
            if !stepped {
                match self.lazy_delta_step(t_n, s_n, &mut pair)? {
                    Status::Continue => {}
                    Status::Unknown => return Ok(Q_UNDEF),
                    Status::Equal => return Ok(Q_TRUE),
                    Status::Diff => return Ok(Q_FALSE),
                }
            }
            if *t_n != t0 {
                was_t[nt & 3] = t0;
                nt += 1;
                if was_s.contains(t_n) {
                    return Ok(Q_TRUE);
                }
            }
            if *s_n != s0 {
                was_s[ns & 3] = s0;
                ns += 1;
                if was_t.contains(s_n) {
                    return Ok(Q_TRUE);
                }
            }
        }
    }

    /// `t_n.idx =?= s_n.idx`, unfolding the two structures lazily.
    fn lazy_delta_proj(&mut self, mut t_n: V, mut s_n: V, sname: u32, idx: u32) -> R<bool> {
        let mut pair = Unsettled::default();
        loop {
            self.tick()?;
            if self.spent() {
                return Ok(false);
            }
            match self.lazy_delta_step(&mut t_n, &mut s_n, &mut pair)? {
                Status::Continue => {}
                Status::Equal => return Ok(true),
                Status::Unknown | Status::Diff => {
                    if let Some(t) = self.reduce_proj_core(t_n, sname, idx)
                        && let Some(s) = self.reduce_proj_core(s_n, sname, idx)
                    {
                        return self.def_eq_core(t, s);
                    }
                    return self.def_eq_core(t_n, s_n);
                }
            }
        }
    }

    /// `(fun x : A => B) =?= s`, by giving `s` the variable.
    fn try_eta(&mut self, t: V, s: V) -> R<bool> {
        if self.tag(t) != T_LAM || self.tag(s) == T_LAM {
            return Ok(false);
        }
        let st = self.type_of(s)?;
        let st = self.whnf(st)?;
        if !self.is_pi(st) {
            return Ok(false);
        }
        let (d1, d2) = (self.dom(t)?, self.dom(st)?);
        if d1 != d2 && !self.def_eq(d1, d2)? {
            return Ok(false);
        }
        let open0 = self.open_ty.len();
        let x = self.open_local(d2)?;
        let bt = self.inst(t, x)?;
        let bs = self.mk_app1(s, x)?;
        let r = self.def_eq(bt, bs)?;
        self.close_locals(open0);
        Ok(r)
    }

    /// `s` is `mk t.1 ... t.n`.
    fn try_eta_struct(&mut self, mut t: V, mut s: V) -> R<bool> {
        let sf = self.head(s);
        if self.tag(sf) != T_CONST {
            return Ok(false);
        }
        let (induct, k) = self.kind(sf);
        if k & CK_CTOR == 0 {
            return Ok(false);
        }
        if !self.k().structures.get(&Name::from_raw(induct)).is_some_and(|s| s.eta) {
            return Ok(false);
        }
        let (nparams, nfields) = (k & 0x7FFF, (k >> 15) & 0xFFFF);
        let total = nparams + nfields;
        if self.nargs(s) > total {
            return Ok(false);
        }
        let (tt, mut st) = (self.type_of(t)?, self.type_of(s)?);
        if !self.def_eq(tt, st)? {
            return Ok(false);
        }
        let open0 = self.open_ty.len();
        if self.nargs(s) < total {
            // `s` is a constructor's application, so its type shows its
            // binders as it is.
            let base = self.stk.len();
            while self.is_pi(st) {
                let d = self.dom(st)?;
                let x = self.open_local(d)?;
                self.stk.push(x);
                st = self.inst(st, x)?;
            }
            let xs: Vec<V> = self.stk.split_off(base);
            t = self.mk_app_fwd(t, &xs)?;
            s = self.mk_app_fwd(s, &xs)?;
        }
        let ns = self.nargs(s);
        let mut r = ns == total && self.head(s) == sf;
        if r {
            // Fields that are proofs prove the same: `t` and `s` have the
            // same type, and the fields before, which the proposition may
            // mention, are equal by then.
            let skip = self.skip_args(s);
            for i in nparams..ns {
                if Self::skipped(skip, ns, ns - 1 - i) {
                    continue;
                }
                let p = self.mk_proj(induct, i - nparams, t)?;
                if !self.def_eq(p, self.arg(s, i))? {
                    r = false;
                    break;
                }
            }
        }
        self.close_locals(open0);
        Ok(r)
    }

    fn is_unit_like(&mut self, t: V) -> R<bool> {
        let open = usize::from(Self::is_open(t));
        if let Some(&r) = self.unit_like[open].get(&t) {
            return Ok(r);
        }
        let r = self.is_unit_like_core(t)?;
        self.unit_like[open].insert(t, r);
        Ok(r)
    }

    /// A type `A1 -> ... -> An -> I As` where `I` is a structure with eta
    /// whose fields are all propositions or unit-like in turn.
    fn is_unit_like_core(&mut self, t: V) -> R<bool> {
        self.deep()?;
        let open0 = self.open_ty.len();
        let mut i = self.whnf(t)?;
        while self.is_pi(i) {
            let d = self.dom(i)?;
            let x = if self.body_reads0(i) { self.open_local(d)? } else { PH };
            let b = self.inst(i, x)?;
            i = self.whnf(b)?;
        }
        let r = self.unit_structure(i);
        self.close_locals(open0);
        r
    }

    fn unit_structure(&mut self, i: V) -> R<bool> {
        let ih = self.head(i);
        if self.tag(ih) != T_CONST {
            return Ok(false);
        }
        let (ctor, np) = match self.k().structures.get(&Name::from_raw(self.at(ih).a)) {
            Some(s) if s.eta => (s.ctor, s.num_params),
            _ => return Ok(false),
        };
        let na = self.nargs(i);
        if na as usize != np {
            return Ok(false);
        }
        let Some(fc) = self.k().fast_const(ctor) else { fail!(self, "unknown constant") };
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            fail!(self, "unsafe constant");
        }
        let (Some(cty), params) = (fc.ty, fc.params) else { fail!(self, "unknown constant") };
        let sub = self.mk_sub(params, self.lvls(ih))?;
        self.need_closed(cty.raw())?;
        // The constructor's type at the type's arguments: its first
        // binders, as written.
        let mut row = cty.raw();
        for _ in 0..na {
            if self.word(row) >> 62 != 2 {
                fail!(self, "constructor type lacks parameters");
            }
            row = pair(self.word(row)).1;
        }
        let mut ctor_ty = self.value(row, self.rest(i), u64::from(na) << 32 | u64::from(sub))?;
        while self.is_pi(ctor_ty) {
            let hd = self.dom(ctor_ty)?;
            if !self.is_prop(hd)? && !self.is_unit_like(hd)? {
                return Ok(false);
            }
            let x = if self.body_reads0(ctor_ty) { self.open_local(hd)? } else { PH };
            let b = self.inst(ctor_ty, x)?;
            ctor_ty = self.whnf(b)?;
        }
        Ok(true)
    }

    fn def_eq_unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.type_of(t)?;
        let tt = self.whnf(tt)?;
        if !self.is_unit_like(tt)? {
            return Ok(false);
        }
        let st = self.type_of(s)?;
        self.def_eq_core(tt, st)
    }

    /// Have the two been seen to become the same?
    #[inline(always)]
    fn same_result(&self, t: V, s: V) -> bool {
        const _: () = assert!(T_CONST == 3 && T_APP == 4 && T_PROJ == 5);
        let (a, b) = (self.at(t), self.at(s));
        if (a.w & 15).wrapping_sub(3) > 2 || (b.w & 15).wrapping_sub(3) > 2 {
            return false;
        }
        (a.m2 != 0 && a.m2 == b.m2) || (a.m3 != 0 && a.m3 == b.m3)
    }

    #[inline(never)]
    fn def_eq_core(&mut self, t: V, s: V) -> R<bool> {
        count!(self, DefEqCore);
        self.deep()?;
        self.tick()?;
        if self.spent() {
            return Ok(false);
        }
        let r = self.quick(t, s)?;
        if r != Q_UNDEF {
            return Ok(r == Q_TRUE);
        }
        if self.same_result(t, s) {
            return Ok(true);
        }
        let same = self.same_call(t, s);
        if same {
            let h = self.at(t).a;
            if self.tag(h) == T_CONST {
                // A type former never reduces and is no proof: its arguments
                // decide. So do a constructor's if it does not make a proof.
                if self.at(t).w & F_FORMER != 0
                    || (self.kind(h).1 & CK_CTOR != 0 && self.info(h) & CI_DATA != 0)
                {
                    return self.def_eq_call(t, s);
                }
            }
        }
        // Proofs by reflection: a closed `t` against `Bool.true` is
        // evaluated outright. An export may have its own `Bool.true`, a type
        // at that; so the levels count.
        if !Self::is_open(t) {
            let yes = self.names().yes;
            if self.is_const0(s, yes) {
                let w = self.whnf(t)?;
                if self.is_const0(w, yes) {
                    return Ok(true);
                }
            }
        }
        let r = self.proof_irrel(t, s)?;
        if r != Q_UNDEF {
            return Ok(r == Q_TRUE);
        }
        // Lean reduces first. Equal arguments settle it before anything is
        // reduced, and what reduces may be a loop of a million rounds.
        let mut pair = Unsettled::default();
        if same {
            let r = self.probe_call(t, s, 0)?;
            if r == 1 {
                return Ok(true);
            }
            if r < 0 {
                pair = Unsettled { t, s };
            }
        } else {
            let (x, y) = (*self.at(t), *self.at(s));
            if x.w & 15 == T_PROJ && x.w == y.w && x.a == y.a && self.same_call(x.b, y.b) {
                if self.probe_call(x.b, y.b, 0)? == 1 {
                    return Ok(true);
                }
            }
        }
        if self.spent() {
            return Ok(false);
        }
        // No delta here, and projections reduce only by `whnf_core`.
        let mut t_n = self.whnf_core(t, true)?;
        let mut s_n = self.whnf_core(s, true)?;
        if t_n != t || s_n != s {
            let r = self.quick(t_n, s_n)?;
            if r != Q_UNDEF {
                return Ok(r == Q_TRUE);
            }
        }
        let r = self.lazy_delta(&mut t_n, &mut s_n, pair)?;
        if r != Q_UNDEF {
            return Ok(r == Q_TRUE);
        }
        let (x, y) = (*self.at(t_n), *self.at(s_n));
        if x.w & 15 == T_CONST
            && y.w & 15 == T_CONST
            && x.a == y.a
            && self.same_levels(Levels::from_raw(x.b), Levels::from_raw(y.b))?
        {
            return Ok(true);
        }
        if t_n == s_n {
            // The same variable.
            return Ok(true);
        }
        if x.w & 15 == T_PROJ && x.w == y.w && x.a == y.a {
            if self.lazy_delta_proj(x.b, y.b, x.a, x.w >> SUB_SHIFT)? {
                return Ok(true);
            }
        }
        // Again, now with reduction under projections.
        let t_nn = self.whnf_core(t_n, false)?;
        let s_nn = self.whnf_core(s_n, false)?;
        if t_nn != t_n || s_nn != s_n {
            return self.def_eq_core(t_nn, s_nn);
        }
        if self.def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.spent() {
            return Ok(false);
        }
        if self.try_eta(t_n, s_n)? || self.try_eta(s_n, t_n)? {
            return Ok(true);
        }
        if self.try_eta_struct(t_n, s_n)? || self.try_eta_struct(s_n, t_n)? {
            return Ok(true);
        }
        self.def_eq_unit_like(t_n, s_n)
    }
}
