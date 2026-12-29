//! Reduction: weak head normal forms of values. The rules are Lean's.

use super::eval::pair;
use super::*;
use crate::kernel::natural::arithmetic::{self, NatOp, NatResult, NatValue};

/// Above `SUB_SHIFT` in the word of a constant with `F_NAT`: the operation
/// plus one, or this for `Nat.succ`.
pub(super) const OP_SUCC: u32 = 15;

const OPS: [NatOp; 14] = [
    NatOp::Add,
    NatOp::Sub,
    NatOp::Mul,
    NatOp::Div,
    NatOp::Mod,
    NatOp::Gcd,
    NatOp::Pow,
    NatOp::Shl,
    NatOp::Shr,
    NatOp::And,
    NatOp::Or,
    NatOp::Xor,
    NatOp::Beq,
    NatOp::Ble,
];

const _: () = {
    let mut i = 0;
    while i < OPS.len() {
        assert!(OPS[i] as usize == i);
        i += 1;
    }
};

/// A definition that says outright what the fields of its structure are,
/// behind its own arguments: how many these are, and the row of one of the
/// fields. Row 0: it does not say so.
#[derive(Clone, Copy, Default)]
pub(super) struct FieldRow {
    name: u32,
    sname: u32,
    idx: u32,
    row: u32,
    arity: u32,
}

pub(super) const FIELD_ROWS: usize = 1 << 10;

impl Fk {
    // -----------------------------------------------------------------------
    // Literals as constructor applications.

    #[inline(always)]
    pub(super) fn is_nat_zero(&self, v: V) -> bool {
        let n = self.at(v);
        match n.w & 15 {
            T_NAT => n.a == 0 && n.b == 0,
            T_CONST => self.has_nat && n.b == 0 && self.names.is_some_and(|k| k.zero == n.a),
            _ => false,
        }
    }

    /// A number literal, or the constant `Nat.zero`.
    fn nat_lit_ext(&mut self, v: V) -> Option<NatLit> {
        let n = *self.at(v);
        match n.w & 15 {
            T_NAT => Some(self.nat_of(v)),
            T_CONST if n.b == 0 && self.names().zero == n.a => Some(NatLit::ZERO),
            _ => None,
        }
    }

    fn nat_lit_to_ctor(&mut self, v: V) -> R<V> {
        let names = self.names();
        let n = self.nat_of(v);
        if n.is_zero() {
            return self.mk_const(names.zero, 0);
        }
        let succ = self.mk_const(names.succ, 0)?;
        let pred = self.mk_nat(n.pred())?;
        self.mk_app1(succ, pred)
    }

    // -----------------------------------------------------------------------
    // Recursors and projections.

    /// The rule's result: `rhs` given the recursor's first `nfixed`
    /// arguments and the fields, then applied to what follows the major
    /// premise at `pos`. The fields are last first.
    fn apply_rule(&mut self, v: V, rhs: u32, sub: u32, nfixed: u32, fields: &[V], pos: u32) -> R<V> {
        let na = self.nargs(v);
        let nfields = fields.len() as u32;
        let nrhs = nfixed + nfields;
        self.need_cells(u64::from(nrhs))?;
        let save = self.fsp;
        // SAFETY: `need_cells` found the room; the application has at least
        // `nfixed` arguments, last first.
        let t = unsafe {
            let t = self.fsp.sub(nrhs as usize);
            std::ptr::copy_nonoverlapping(fields.as_ptr(), t, nfields as usize);
            std::ptr::copy_nonoverlapping(
                self.rest(v).add((na - nfixed) as usize),
                t.add(nfields as usize),
                nfixed as usize,
            );
            t
        };
        self.fsp = t;
        let r = self.eval_call(rhs, sub, t, nrhs);
        self.fsp = save;
        let (r, used) = r?;
        if used != nrhs {
            fail!(self, "recursor rule is not a function of its arguments");
        }
        self.mk_app(r, self.rest(v), na - pos - 1)
    }

    /// The rule for a major premise that is a constructor's application, if
    /// it is one of this recursor's with the right number of arguments.
    #[allow(clippy::too_many_arguments)]
    fn ctor_rule(&mut self, v: V, major: V, rec: Name, sub: u32, nfixed: u32, pos: u32) -> R<Option<V>> {
        let mfn = self.head(major);
        if self.tag(mfn) != T_CONST {
            return Ok(None);
        }
        let mname = Name::from_raw(self.at(mfn).a);
        let (rhs, nfields, cparams) = {
            let Some(r) = self.k().recursors.get(&rec) else { return Ok(None) };
            let Some(&(_, rhs, nfields)) = r.rules.iter().find(|(n, _, _)| *n == mname) else {
                return Ok(None);
            };
            (rhs.raw(), nfields, r.constructor_params)
        };
        if self.nargs(major) as usize != nfields + cparams {
            return Ok(None);
        }
        // SAFETY: the last `nfields` arguments of the major premise.
        let fields = unsafe { std::slice::from_raw_parts(self.rest(major), nfields) };
        self.apply_rule(v, rhs, sub, nfixed, fields, pos).map(Some)
    }

    /// `v` is an application of a recursor.
    fn ind_reduce(&mut self, v: V) -> R<Option<V>> {
        let rec_fn = self.at(v).a;
        let name = Name::from_raw(self.at(rec_fn).a);
        let (np, nfixed, pos, has_k, structure, structure_sort, major_sort_check, nrules) = {
            let Some(r) = self.k().recursors.get(&name) else { return Ok(None) };
            let nfixed = r.num_params + r.num_motives + r.num_minors;
            (
                r.num_params as u32,
                nfixed as u32,
                (nfixed + r.num_indices) as u32,
                r.k_indices.is_some(),
                r.structure,
                r.structure_sort,
                r.major_sort_check,
                r.rules.len(),
            )
        };
        let na = self.nargs(v);
        if pos >= na || nrules == 0 {
            return Ok(None);
        }
        let sub = self.sub_of(rec_fn)?;
        let mut major = self.arg(v, pos);
        // A type with one constructor without fields, in `Prop`: where the
        // indices are that constructor's, any proof is it.
        if has_k {
            let (rhs, indices) = {
                let r = &self.k().recursors[&name];
                match r.rules[..] {
                    [(_, rhs, 0)] => (rhs.raw(), r.k_indices.clone().unwrap()),
                    _ => (0, Vec::new()),
                }
            };
            if rhs != 0 && indices.len() == (pos - nfixed) as usize {
                // The parameters lie as a frame does.
                // SAFETY: the first `np` of the arguments, last first.
                let top = unsafe { self.rest(v).add((na - np) as usize) };
                let cx = u64::from(np) << 32 | u64::from(sub);
                let mut all = true;
                for (i, index) in indices.iter().enumerate() {
                    let row = index.raw();
                    if row > self.nrows || self.reads(row) >> np.min(63) != 0 {
                        fail!(self, "index outside the export");
                    }
                    let expected = self.value(row, top, cx)?;
                    let actual = self.arg(v, nfixed + i as u32);
                    if expected != actual && !self.def_eq(expected, actual)? {
                        // "Not equal" for want of budget must not end up in
                        // what is known of `v`.
                        if self.spent() {
                            return Err(self.out_of_steps());
                        }
                        all = false;
                        break;
                    }
                }
                if all {
                    return self.apply_rule(v, rhs, sub, nfixed, &[], pos).map(Some);
                }
            }
        }
        if let Some(r) = self.ctor_rule(v, major, name, sub, nfixed, pos)? {
            return Ok(Some(r));
        }
        // A proof need not have a normal form, and is not asked for one.
        if !self.is_proof(major)? {
            major = self.whnf(major)?;
            if self.tag(major) == T_NAT {
                if !self.has_nat {
                    return Ok(None);
                }
                major = self.nat_lit_to_ctor(major)?;
            }
            if let Some(r) = self.ctor_rule(v, major, name, sub, nfixed, pos)? {
                return Ok(Some(r));
            }
        }
        // A structure is its constructor applied to its fields, unless it
        // is a proposition.
        let Some(structure) = structure else { return Ok(None) };
        let h = self.head(major);
        if self.tag(h) == T_CONST && self.kind(h).1 & CK_CTOR != 0 {
            return Ok(None);
        }
        if major_sort_check {
            let ty = self.type_of(major)?;
            let ty = self.whnf(ty)?;
            if !self.is_const(self.head(ty), structure.raw()) || self.is_prop(ty)? {
                return Ok(None);
            }
        }
        if let Some(sort) = structure_sort {
            let u = self.lvl(sort, sub)?;
            if self.is_zero(u)? {
                return Ok(None);
            }
        }
        let (rhs, nfields) = {
            let r = &self.k().recursors[&name];
            (r.rules[0].1.raw(), r.rules[0].2)
        };
        if nfields > 1 << 16 {
            fail!(self, "too many fields");
        }
        let base = self.stk.len();
        for i in (0..nfields as u32).rev() {
            let p = self.mk_proj(structure.raw(), i, major)?;
            self.stk.push(p);
        }
        let fields: Vec<V> = self.stk.split_off(base);
        self.apply_rule(v, rhs, sub, nfixed, &fields, pos).map(Some)
    }

    fn quot_reduce(&mut self, v: V) -> R<Option<V>> {
        let names = self.names();
        let f = self.at(v).a;
        let (mk_pos, arg_pos) = match self.at(f).a {
            n if n == names.quot_lift => (5, 3),
            n if n == names.quot_ind => (4, 3),
            _ => return Ok(None),
        };
        let quotient = |fk: &Self, name: u32| {
            fk.k()
                .fast_const(Name::from_raw(name))
                .is_some_and(|fc| fc.flags & FLAG_QUOTIENT != 0)
        };
        if !quotient(self, self.at(f).a) {
            return Ok(None);
        }
        let na = self.nargs(v);
        if na <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(self.arg(v, mk_pos))?;
        let mk_fn = self.head(mk);
        if !self.is_const(mk_fn, names.quot_mk) || self.nargs(mk) != 3 || !quotient(self, names.quot_mk) {
            return Ok(None);
        }
        let r = self.mk_app1(self.arg(v, arg_pos), self.arg(mk, 2))?;
        self.mk_app(r, self.rest(v), na - (mk_pos + 1)).map(Some)
    }

    /// `v` is an application whose head is a constant.
    fn reduce_rec(&mut self, v: V) -> R<Option<V>> {
        let h = self.at(v).a;
        let flags = match self.k().fast_const(Name::from_raw(self.at(h).a)) {
            Some(fc) => fc.flags,
            None => return Ok(None),
        };
        if flags & FLAG_QUOTIENT != 0 {
            return self.quot_reduce(v);
        }
        if flags & FLAG_RECURSOR != 0 {
            return self.ind_reduce(v);
        }
        Ok(None)
    }

    /// Field `idx` of a constructor's application.
    #[inline(always)]
    pub(super) fn reduce_proj_core(&self, c: V, sname: u32, idx: u32) -> Option<V> {
        let mk = self.head(c);
        if self.tag(mk) != T_CONST {
            return None;
        }
        let (induct, k) = self.kind(mk);
        if k & CK_CTOR == 0 || induct != sname {
            return None;
        }
        let at = u64::from(k & 0x7FFF) + u64::from(idx);
        (at < u64::from(self.nargs(c))).then(|| self.arg(c, at as u32))
    }

    // -----------------------------------------------------------------------
    // Weak head normal form without unfolding.

    /// May `whnf_core` do anything with it?
    #[inline(always)]
    pub(super) fn may_core(&self, v: V) -> bool {
        const _: () = assert!(T_APP == 4 && T_PROJ == 5);
        self.at(v).w & 0x1E == T_APP | F_CORE
    }

    #[inline(always)]
    pub(super) fn whnf_core(&mut self, v: V, cheap: bool) -> R<V> {
        if !self.may_core(v) {
            return Ok(v);
        }
        let n = self.at(v);
        let m = if cheap { n.m1 } else { n.m0 };
        if m != 0 {
            return Ok(m);
        }
        self.whnf_core_miss(v, cheap)
    }

    #[inline(never)]
    fn whnf_core_miss(&mut self, v0: V, cheap: bool) -> R<V> {
        count!(self, WhnfCore);
        self.deep()?;
        let mut v = v0;
        loop {
            self.tick()?;
            let h0 = self.at(v).a;
            let next;
            if self.tag(v) == T_PROJ {
                let s = self.at(v).b;
                let r = if cheap {
                    let c = self.whnf_core(s, true)?;
                    self.reduce_proj_core(c, h0, self.field(v))
                } else {
                    self.read_field(s, h0, self.field(v))?
                };
                match r {
                    Some(r) => next = r,
                    None => break,
                }
            } else {
                match self.tag(h0) {
                    // Iota and quotient steps.
                    T_CONST => match self.reduce_rec(v)? {
                        Some(r) => next = r,
                        None => break,
                    },
                    T_PROJ => {
                        let h = self.whnf_core(h0, cheap)?;
                        if h == h0 {
                            break;
                        }
                        next = self.mk_app(h, self.rest(v), self.nargs(v))?;
                    }
                    _ => break,
                }
            }
            v = next;
            if !self.may_core(v) {
                break;
            }
            let n = self.at(v);
            let m = if cheap { n.m1 } else { n.m0 };
            if m != 0 {
                v = m;
                break;
            }
        }
        let v = self.keep(v0, v)?;
        if cheap {
            self.at_mut(v0).m1 = v;
        } else {
            self.at_mut(v0).m0 = v;
        }
        Ok(v)
    }

    // -----------------------------------------------------------------------
    // Unfolding definitions.

    #[inline(always)]
    pub(super) fn may_unfold(&self, v: V) -> bool {
        self.at(v).w & F_DELTA != 0
    }

    /// The height of the definition that a value unfolds by, if it does.
    #[inline(always)]
    pub(super) fn delta_height(&self, v: V) -> Option<u32> {
        self.may_unfold(v).then(|| self.kind(self.head(v)).0)
    }

    /// A definition that is nothing but a field of its last argument, as
    /// Lean makes one for every field of a structure: how many arguments it
    /// has, which field it is, and of what. No arguments: the definition is
    /// something else.
    pub(super) fn field_fn(&self, value: u32) -> (u32, u32, u32) {
        let mut row = value;
        let mut n = 0u32;
        while self.word(row) >> 62 == 1 {
            row = pair(self.word(row)).1;
            n += 1;
        }
        if n == 0 || n > 0xFF || self.word(row) >> 62 != 3 {
            return (0, 0, 0);
        }
        match self.node(row) {
            Node::Proj(s, idx, e) if matches!(self.node(e.raw()), Node::Bvar(0)) => (n, s.raw(), idx),
            _ => (0, 0, 0),
        }
    }

    /// A call of one, with all its arguments?
    #[inline(always)]
    pub(super) fn is_field_call(&self, v: V) -> bool {
        let n = self.at(v);
        if n.w & (15 | F_DELTA) != T_APP | F_DELTA {
            return false;
        }
        let arity = self.kind(n.a).1;
        arity != 0 && n.w >> SUB_SHIFT >= arity
    }

    /// The row of the value that a constant unfolds by.
    fn value_row(&mut self, c: V) -> R<u32> {
        let name = Name::from_raw(self.at(c).a);
        match self.k().fast_const(name).and_then(|fc| fc.value) {
            Some(v) => Ok(v.raw()),
            None => fail!(self, "unknown constant"),
        }
    }

    /// Delta, and beta with the arguments at hand.
    #[inline(never)]
    pub(super) fn unfold(&mut self, v: V) -> R<Option<V>> {
        if !self.may_unfold(v) {
            return Ok(None);
        }
        let m = self.at(v).m3;
        if m != 0 {
            return Ok(Some(m));
        }
        count!(self, Unfold);
        let h = self.head(v);
        let r;
        if self.tag(v) == T_CONST {
            let row = self.value_row(v)?;
            let sub = self.sub_of(v)?;
            r = self.eval_decl(row, sub)?;
        } else if self.is_field_call(v) {
            // Instances are found inside one another, by a chain of such
            // calls. The projection in between would be made only to be
            // reduced.
            self.deep()?;
            let (arity, sname, idx) = {
                // SAFETY: the fourth word of a constant's record.
                let w = unsafe { *self.mem.add(h as usize + 6) };
                (self.kind(h).1, w as u32, (w >> 32) as u32)
            };
            let s = self.arg(v, arity - 1);
            let f = match self.read_field(s, sname, idx)? {
                Some(f) => f,
                None => {
                    let p = self.mk_proj(sname, idx, s)?;
                    if self.tag(p) == T_PROJ {
                        let n = self.at_mut(p);
                        n.m0 = p;
                        n.m1 = p;
                    }
                    p
                }
            };
            r = self.mk_app(f, self.rest(v), self.nargs(v) - arity)?;
        } else {
            let n = self.nargs(v);
            let row = self.value_row(h)?;
            let sub = self.sub_of(h)?;
            let (f, used) = self.eval_call(row, sub, self.rest(v), n)?;
            r = self.mk_app(f, self.rest(v), n - used)?;
        }
        let r = self.keep(v, r)?;
        self.at_mut(v).m3 = r;
        Ok(Some(r))
    }

    // -----------------------------------------------------------------------
    // Natural number literals.

    /// A native function of two numbers with all its arguments?
    #[inline(always)]
    pub(super) fn is_nat_op(&self, v: V) -> bool {
        let n = self.at(v);
        n.w & (15 | F_NAT) == T_APP | F_NAT && n.w >> SUB_SHIFT == 2
    }

    #[inline(always)]
    pub(super) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        if self.at(v).w & (15 | F_NAT) != T_APP | F_NAT {
            return Ok(None);
        }
        self.reduce_nat_op(v)
    }

    #[inline(never)]
    fn reduce_nat_op(&mut self, v: V) -> R<Option<V>> {
        let op = self.at(self.at(v).a).w >> SUB_SHIFT;
        if op == OP_SUCC {
            if self.nargs(v) != 1 {
                return Ok(None);
            }
            let a = self.whnf(self.arg(v, 0))?;
            let Some(x) = self.nat_lit_ext(a) else { return Ok(None) };
            let r = match x.to_u64() {
                Some(k) if k < u64::MAX => NatLit::from_u64(k + 1),
                _ => fail!(self, "large number"),
            };
            return self.mk_nat(r).map(Some);
        }
        if self.nargs(v) != 2 || op == 0 || op as usize > OPS.len() {
            return Ok(None);
        }
        let op = OPS[op as usize - 1];
        let a = self.whnf(self.arg(v, 0))?;
        let Some(x) = self.nat_lit_ext(a) else { return Ok(None) };
        let b = self.whnf(self.arg(v, 1))?;
        let Some(y) = self.nat_lit_ext(b) else { return Ok(None) };
        if let (Some(p), Some(q)) = (x.to_u64(), y.to_u64())
            && let Some(r) = arithmetic::compute_small(op, p, q)
        {
            return match r {
                NatValue::Small(n) => self.mk_nat(NatLit::from_u64(n)),
                NatValue::Big(n) => self.mk_nat(NatLit::from_big(n)),
                NatValue::Bool(b) => self.boolean(b),
            }
            .map(Some);
        }
        // Numbers this large are the other checker's, which knows when to
        // stop.
        if x.bits() > 4096 || y.bits() > 4096 || matches!(op, NatOp::Pow | NatOp::Shl) {
            fail!(self, "large number");
        }
        match arithmetic::compute(op, &x.to_biguint(), &y.to_biguint()) {
            Ok(NatResult::Nat(n)) => self.mk_nat(NatLit::from_big(n)).map(Some),
            Ok(NatResult::Bool(b)) => self.boolean(b).map(Some),
            Err(_) => fail!(self, "large number"),
        }
    }

    fn boolean(&mut self, b: bool) -> R<V> {
        let names = self.names();
        self.mk_const(if b { names.yes } else { names.no }, 0)
    }

    // -----------------------------------------------------------------------
    // Weak head normal form.

    #[inline(always)]
    pub(super) fn whnf(&mut self, v: V) -> R<V> {
        let n = self.at(v);
        match n.w & 15 {
            T_APP | T_PROJ | T_CONST => {}
            _ => return Ok(v),
        }
        if n.m2 != 0 {
            return Ok(n.m2);
        }
        self.whnf_miss(v)
    }

    #[inline(never)]
    fn whnf_miss(&mut self, v: V) -> R<V> {
        count!(self, Whnf);
        self.deep()?;
        let mut t = v;
        let r = loop {
            self.tick()?;
            let t1 = self.whnf_core(t, false)?;
            if let Some(r) = self.reduce_nat(t1)? {
                break r;
            }
            let Some(next) = self.unfold(t1)? else { break t1 };
            t = next;
            let n = self.at(t);
            match n.w & 15 {
                T_APP | T_PROJ | T_CONST => {
                    if n.m2 != 0 {
                        break n.m2;
                    }
                }
                _ => break t,
            }
        };
        let r = self.keep(v, r)?;
        self.at_mut(v).m2 = r;
        Ok(r)
    }

    fn find_field_row(&mut self, c: V, sname: u32, idx: u32) -> R<FieldRow> {
        let name = self.at(c).a;
        let at = (name.wrapping_mul(0x9E37_79B1).wrapping_add(idx.wrapping_mul(0x85EB_CA77)) >> 22) as usize
            & (FIELD_ROWS - 1);
        let f = self.field_rows[at];
        if f.name == name && f.idx == idx && f.sname == sname {
            return Ok(f);
        }
        let mut f = FieldRow { name, sname, idx, row: 0, arity: 0 };
        let value = self.value_row(c)?;
        if value <= self.nrows && self.closed_row(value) {
            let mut row = value;
            let mut n = 0u32;
            while self.word(row) >> 62 == 1 {
                row = pair(self.word(row)).1;
                n += 1;
            }
            let mut h = row;
            let mut m = 0u64;
            while self.word(h) >> 62 == 0 {
                h = pair(self.word(h)).0;
                m += 1;
            }
            if let Node::Const(ctor, _) = self.node(h)
                && let Some(c) = self.k().h_ctor_uncached(ctor)
                && c.induct.raw() == sname
                && u64::from(c.params) + u64::from(idx) < m
            {
                for _ in 0..m - 1 - (u64::from(c.params) + u64::from(idx)) {
                    row = pair(self.word(row)).0;
                }
                f.row = pair(self.word(row)).1;
                f.arity = n;
            }
        }
        self.field_rows[at] = f;
        Ok(f)
    }

    /// A field of the structure that `s` reduces to; `None` if it does not
    /// get that far. Most structures are instances, and their definitions
    /// say outright how they are made of their fields, twenty of them at
    /// times. Then this one is read where the export has it and the others
    /// are not made. So the normal form of `s` may remain unknown.
    #[inline(never)]
    pub(super) fn read_field(&mut self, mut s: V, sname: u32, idx: u32) -> R<Option<V>> {
        count!(self, ReadField);
        loop {
            self.tick()?;
            s = self.whnf_core(s, false)?;
            if !self.may_unfold(s) || self.at(s).m2 != 0 {
                let w = self.whnf(s)?;
                return Ok(self.reduce_proj_core(w, sname, idx));
            }
            let u = self.at(s).m3;
            if u != 0 {
                s = u;
                continue;
            }
            let h = self.head(s);
            let n = self.nargs(s);
            let f = self.find_field_row(h, sname, idx)?;
            if f.row == 0 || f.arity != n {
                s = self.unfold(s)?.unwrap();
                continue;
            }
            let cx = u64::from(n) << 32 | u64::from(self.sub_of(h)?);
            let args = if n != 0 { self.rest(s) } else { std::ptr::null() };
            let r = self.value(f.row, args, cx)?;
            return self.keep(s, r).map(Some);
        }
    }
}
