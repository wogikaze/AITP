//! Typing. The rules are Lean's; what differs is how terms are held.
//!
//!  - Rows are checked where they stand, with a frame that gives each loose
//!    variable its value: a local for an opened binder, its value for a
//!    `let`. What comes out is the row's type, a value.
//!  - The type of a function `fun x : A => b` is not built. It is the value
//!    `T_PILAM`: asked for its codomain at `x`, it types `b` at `x`. So no
//!    term is ever abstracted over a variable.
//!  - A function that is to have a given type is taken through its binders
//!    side by side with that type, and neither is made a value on the way.
//!  - A value is its row with the values of the variables put in, so where
//!    the value has been checked the row need not be. The exception are rows
//!    with a `let`, whose type and value the value of the row no longer
//!    shows.

use super::eval::pair;
use crate::kernel::hc::imax;
use super::*;

const ARGS_INLINE: usize = 24;
const FAR: u64 = 1 << 63;
/// The top bits of the word of a row that is kept apart: a `let`, a
/// projection.
const KIND_WIDE: u64 = 0b11_0111;

impl Fk {
    // -----------------------------------------------------------------------
    // Types of values that are known to be well typed.

    pub(super) fn ensure_sort(&mut self, t: V) -> R<V> {
        if self.tag(t) == T_SORT {
            return Ok(t);
        }
        let n = self.whnf(t)?;
        if self.tag(n) == T_SORT {
            return Ok(n);
        }
        fail!(self, "type expected");
    }

    pub(super) fn ensure_pi(&mut self, t: V) -> R<V> {
        if self.is_pi(t) {
            return Ok(t);
        }
        let n = self.whnf(t)?;
        if self.is_pi(n) {
            return Ok(n);
        }
        fail!(self, "function expected");
    }

    /// The level of a sort.
    #[inline(always)]
    pub(super) fn level(&self, s: V) -> Univ {
        debug_assert!(self.tag(s) == T_SORT);
        Univ::from_raw(self.at(s).a)
    }

    /// The type is a proposition.
    pub(super) fn is_prop(&mut self, ty: V) -> R<bool> {
        let marks = self.at(ty).ty;
        if marks & (TY_PROP | TY_TYPE) != 0 {
            return Ok(marks & TY_PROP != 0);
        }
        let h = self.head(ty);
        match self.tag(h) {
            T_SORT => return Ok(false),
            T_CONST => {
                let ci = self.info(h);
                if ci & (CI_PROP | CI_TYPE) != 0 {
                    return Ok(ci & CI_PROP != 0);
                }
            }
            T_PI => {
                let k = self.row_is_prop(self.at(ty).a);
                if k != Q_UNDEF {
                    self.at_mut(ty).ty |= if k == Q_TRUE { TY_PROP } else { TY_TYPE };
                    return Ok(k == Q_TRUE);
                }
            }
            _ => {}
        }
        let t = self.type_of(ty)?;
        let s = self.ensure_sort(t)?;
        let r = self.is_zero(self.level(s))?;
        self.at_mut(ty).ty |= if r { TY_PROP } else { TY_TYPE };
        Ok(r)
    }

    /// Is it a proof, as far as that shows.
    pub(super) fn known_proof(&self, v: V) -> u8 {
        let marks = self.at(v).ty;
        if marks & TY_DATA != 0 {
            return Q_FALSE;
        }
        if marks & TY_PROOF != 0 {
            return Q_TRUE;
        }
        match self.tag(v) {
            T_APP | T_CONST => {
                let h = self.head(v);
                if self.tag(h) != T_CONST {
                    return Q_UNDEF;
                }
                let ci = self.info(h);
                if ci & CI_DATA != 0 {
                    Q_FALSE
                } else if ci & CI_PROOF != 0 {
                    Q_TRUE
                } else {
                    Q_UNDEF
                }
            }
            T_LAM | T_LOCAL | T_PROJ => Q_UNDEF,
            // Types and literals.
            _ => Q_FALSE,
        }
    }

    pub(super) fn is_proof(&mut self, v: V) -> R<bool> {
        let k = self.known_proof(v);
        if k != Q_UNDEF {
            return Ok(k == Q_TRUE);
        }
        let t = self.type_of(v)?;
        let r = self.is_prop(t)?;
        self.at_mut(v).ty |= if r { TY_PROOF } else { TY_DATA };
        Ok(r)
    }

    /// A new variable of this type: named by the type and by how many of
    /// the type are open.
    pub(super) fn open_local(&mut self, d: V) -> R<V> {
        let c = self.lcount.entry(d).or_insert(0);
        let k = *c;
        *c += 1;
        self.open_ty.push(d);
        self.mk_local(k, d)
    }

    pub(super) fn close_locals(&mut self, left: usize) {
        while self.open_ty.len() > left {
            let d = self.open_ty.pop().unwrap();
            *self.lcount.get_mut(&d).unwrap() -= 1;
        }
    }

    fn const_type(&mut self, c: V) -> R<V> {
        let name = Name::from_raw(self.at(c).a);
        let Some(fc) = self.k().fast_const(name) else { fail!(self, "unknown constant") };
        let Some(ty) = fc.ty else { fail!(self, "unknown constant") };
        let sub = self.sub_of(c)?;
        self.eval_decl(ty.raw(), sub)
    }

    pub(super) fn names(&mut self) -> Names {
        if let Some(n) = self.names {
            return n;
        }
        use crate::kernel::literal::{BYTE_ARRAY, NAT, NAT_SUCC, NAT_ZERO, STRING};
        let n = Names {
            nat: Name::new(NAT).raw(),
            zero: Name::new(NAT_ZERO).raw(),
            succ: Name::new(NAT_SUCC).raw(),
            string: Name::new(STRING).raw(),
            byte_array: Name::new(BYTE_ARRAY).raw(),
            yes: Name::new("s4:Bools4:true").raw(),
            no: Name::new("s4:Bools5:false").raw(),
            quot_mk: Name::new("s4:Quots2:mk").raw(),
            quot_lift: Name::new("s4:Quots4:lift").raw(),
            quot_ind: Name::new("s4:Quots3:ind").raw(),
        };
        self.names = Some(n);
        n
    }

    /// A literal has a type only where the environment gives it one.
    #[inline(never)]
    fn infer_lit(&mut self, v: V) -> R<V> {
        let names = self.names();
        match self.tag(v) {
            T_NAT => {
                if !self.has_nat {
                    fail!(self, "number literal, but Nat is not Lean's Nat");
                }
                self.mk_const(names.nat, 0)
            }
            T_STR => {
                let ok = match self.has_string {
                    Some(ok) => ok,
                    None => {
                        // SAFETY: the kernel is this check's for its
                        // duration, and nothing else of it is borrowed here.
                        let ok = unsafe { (*self.k).has_string() };
                        self.has_string = Some(ok);
                        ok
                    }
                };
                if !ok {
                    fail!(self, "string literal without Lean's String");
                }
                self.mk_const(names.string, 0)
            }
            _ => self.mk_const(names.byte_array, 0),
        }
    }

    /// The type left after the arguments. Through the binders as the export
    /// wrote them: only what is left at the end is made a value.
    #[inline(never)]
    fn type_of_app(&mut self, v: V) -> R<V> {
        let h = self.at(v).a;
        // Arguments still to come; last first, the next is `args[i - 1]`.
        let mut i = self.nargs(v);
        let args = self.rest(v);
        let save = self.fsp;
        let mut ty = self.type_of(h)?;
        while i != 0 {
            ty = self.ensure_pi(ty)?;
            let c = self.at(ty).m2;
            if c != 0 {
                ty = c;
                i -= 1;
                continue;
            }
            let lam = self.tag(ty) == T_PILAM;
            let want = if lam { 1 } else { 2 };
            let row0 = self.at(ty).a;
            let mut row = row0;
            let mut k = 0;
            loop {
                row = pair(self.word(row)).1;
                k += 1;
                if k >= i || self.word(row) >> 62 != want {
                    break;
                }
            }
            i -= k;
            let (top, cx): (*const V, u64);
            if self.closed_row(row0) {
                // The arguments lie as the frame does.
                // SAFETY: `k` of the arguments from `i` on.
                top = unsafe { args.add(i as usize) };
                cx = u64::from(k) << 32 | u64::from(self.at(ty).w >> SUB_SHIFT);
            } else {
                let (t, c) = self.open_frame(ty, k)?;
                // SAFETY: `open_frame` left room for `k` cells.
                unsafe {
                    let t = t.sub(k as usize);
                    std::ptr::copy_nonoverlapping(args.add(i as usize), t, k as usize);
                    top = t;
                }
                cx = c + u64::from(k) * CELL;
            }
            ty = if lam { self.typed::<false>(row, top, cx)? } else { self.value(row, top, cx)? };
            self.fsp = save;
        }
        Ok(ty)
    }

    /// What a projection out of a value of this type needs: the type's head
    /// constant, the constructor's type and its substitution, the numbers of
    /// parameters.
    fn proj_parts(&mut self, ty: V, sname: u32, idx: u32) -> R<(u32, u32, u32)> {
        if idx > SUB_MAX {
            fail!(self, "invalid projection");
        }
        let i = self.head(ty);
        if !self.is_const(i, sname) {
            fail!(self, "invalid projection");
        }
        let Some(s) = self.k().structures.get(&Name::from_raw(sname)) else {
            fail!(self, "invalid projection")
        };
        let (ctor, np, fields) = (s.ctor, s.num_params, s.fields);
        if idx as usize >= fields || self.nargs(ty) as usize != np {
            fail!(self, "invalid projection");
        }
        if !self.format_v32 {
            // Out of a proposition only proofs, which is the other checker's
            // to see.
            fail!(self, "projection in an old format");
        }
        let Some(fc) = self.k().fast_const(ctor) else { fail!(self, "unknown constant") };
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            fail!(self, "unsafe constant");
        }
        let (Some(cty), params) = (fc.ty, fc.params) else { fail!(self, "unknown constant") };
        let sub = self.mk_sub(params, self.lvls(i))?;
        self.need_closed(cty.raw())?;
        Ok((cty.raw(), sub, np as u32))
    }

    /// The type of field `idx` of a structure, given the structure's type.
    fn proj_type(
        &mut self,
        stype: V,
        sname: u32,
        idx: u32,
        structure: impl FnOnce(&mut Self) -> R<V>,
    ) -> R<V> {
        let ty = self.whnf(stype)?;
        let (cty, sub, np) = self.proj_parts(ty, sname, idx)?;
        let total = np + idx;
        let mut row = cty;
        let mut k = 0;
        while k < total && self.word(row) >> 62 == 2 {
            row = pair(self.word(row)).1;
            k += 1;
        }
        if k < total || self.word(row) >> 62 != 2 {
            let s = structure(self)?;
            return self.proj_type_slow(ty, cty, sub, np, sname, idx, s);
        }
        // As written: the parameters, then the fields before this one, of
        // which only those that its type mentions are made.
        let d = pair(self.word(row)).0;
        let save = self.fsp;
        self.need_cells(u64::from(total))?;
        // SAFETY: `need_cells` found the room.
        let t = unsafe { self.fsp.sub(total as usize) };
        let mut need = false;
        if idx != 0 {
            let m = self.reads(d);
            need = m & FAR != 0 || m & (if idx < 63 { (1u64 << idx) - 1 } else { !0 }) != 0;
        }
        self.fsp = t;
        let s = if need { structure(self)? } else { 0 };
        for j in 0..idx {
            let x = if s != 0 { self.mk_proj(sname, idx - 1 - j, s)? } else { PH };
            // SAFETY: one of the `total` cells.
            unsafe { *t.add(j as usize) = x };
        }
        // SAFETY: the type has `np` arguments, last first.
        unsafe { std::ptr::copy_nonoverlapping(self.rest(ty), t.add(idx as usize), np as usize) };
        let r = self.value(d, t, u64::from(total) << 32 | u64::from(sub));
        self.fsp = save;
        r
    }

    /// The same step by step, with whatever reduction the constructor's
    /// type needs.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn proj_type_slow(&mut self, ty: V, cty: u32, sub: u32, np: u32, sname: u32, idx: u32, s: V) -> R<V> {
        let mut r = self.eval_decl(cty, sub)?;
        for i in 0..np {
            r = self.whnf(r)?;
            if self.tag(r) != T_PI {
                fail!(self, "invalid projection");
            }
            r = self.inst(r, self.arg(ty, i))?;
        }
        for i in 0..idx {
            r = self.whnf(r)?;
            if self.tag(r) != T_PI {
                fail!(self, "invalid projection");
            }
            let x = if self.body_reads0(r) { self.mk_proj(sname, i, s)? } else { PH };
            r = self.inst(r, x)?;
        }
        r = self.whnf(r)?;
        if self.tag(r) != T_PI {
            fail!(self, "invalid projection");
        }
        self.dom(r)
    }

    /// The type of a value that is known to be well typed.
    #[inline(always)]
    pub(super) fn type_of(&mut self, v: V) -> R<V> {
        let m = self.at(v).ty & ID_MASK;
        if m != 0 {
            return Ok(m);
        }
        self.type_of_miss(v)
    }

    #[inline(never)]
    fn type_of_miss(&mut self, v: V) -> R<V> {
        count!(self, TypeOfMiss);
        self.deep()?;
        self.tick()?;
        let w = self.at(v).w;
        let r = match w & 15 {
            T_SORT => self.mk_sort(Univ::succ(self.level(v)))?,
            T_CONST => self.const_type(v)?,
            T_LOCAL => self.at(v).b,
            T_NAT | T_STR | T_BYTES => self.infer_lit(v)?,
            T_APP => self.type_of_app(v)?,
            T_PROJ => {
                let s = self.at(v).b;
                let st = self.type_of(s)?;
                self.proj_type(st, self.at(v).a, self.field(v), |_| Ok(s))?
            }
            T_LAM => {
                // The same row and values.
                let k = self.words(v);
                let mut newest = 0;
                for i in 0..2 * k as usize - 1 {
                    // SAFETY: the record has `k` words behind its head.
                    newest = newest.max(unsafe { *self.rest(v).add(i) });
                }
                // SAFETY: as above.
                let at = unsafe { self.mem.add(v as usize + 3) };
                let mut q = [0u64; 4];
                let p = if k <= 4 {
                    // SAFETY: as above.
                    unsafe { std::ptr::copy_nonoverlapping(at, q.as_mut_ptr(), k as usize) };
                    q.as_ptr()
                } else {
                    at.cast_const()
                };
                self.intern((w & !15) | T_PILAM, p, k, newest)?
            }
            T_PI => {
                let save = self.fsp;
                let (t, cx) = self.open_frame(v, 0)?;
                let r = self.type_pi::<false>(self.at(v).a, t, cx);
                self.fsp = save;
                r?
            }
            T_PILAM => {
                let open0 = self.open_ty.len();
                let d = self.dom(v)?;
                let td = self.type_of(d)?;
                let s1 = self.ensure_sort(td)?;
                let x = if self.body_reads0(v) { self.open_local(d)? } else { PH };
                let b = self.inst(v, x)?;
                let tb = self.type_of(b)?;
                let s2 = self.ensure_sort(tb)?;
                self.close_locals(open0);
                self.mk_sort(imax(self.level(s1), self.level(s2)))?
            }
            _ => fail!(self, "no type"),
        };
        if self.at(v).ty & ID_MASK == 0 {
            let r = self.keep(v, r)?;
            self.at_mut(v).ty |= r;
        }
        Ok(r)
    }

    // -----------------------------------------------------------------------
    // Types of rows.

    /// The type of a row at the values of its variables. `CHK`: check it as
    /// well, and all rows it is made of; else it is known to be well typed.
    #[inline(always)]
    fn type_row<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let m = self.meta(row);
        if m & IS_BVAR_BIT != 0 {
            let i = self.bvar(row, m);
            debug_assert!((i as u64) < cx >> 32);
            // SAFETY: a frame has a cell for every loose variable of the
            // rows that are typed in it.
            let x = unsafe { *top.add(i) };
            debug_assert!(x > PH, "variable {i} of row {row} was not to be read");
            count!(self, TypeBvar);
            return self.type_of(x);
        }
        if m & READS_ANY == 0 {
            return self.type_closed::<CHK>(row, if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 });
        }
        self.type_open::<CHK>(row, m, top, cx)
    }

    /// The same by a call, see `value`.
    #[inline(never)]
    pub(super) fn typed<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        self.type_row::<CHK>(row, top, cx)
    }

    fn type_closed<const CHK: bool>(&mut self, row: u32, sub: u32) -> R<V> {
        let key = u64::from(row) << 32 | u64::from(sub);
        // SAFETY: inside the cache.
        let s = unsafe { *self.shut_at(key) };
        if s.key == key && s.typ != 0 && (!CHK || s.typ & UNCHECKED == 0) {
            count!(self, TypeShutHit);
            return Ok(s.typ & ID_MASK);
        }
        count!(self, TypeShutMiss);
        let r = self.type_miss::<CHK>(row, std::ptr::null(), u64::from(sub))?;
        // SAFETY: inside the cache.
        unsafe { (*self.shut_take(row, sub)).typ = if CHK { r } else { r | UNCHECKED } };
        Ok(r)
    }

    #[inline(always)]
    fn type_open<const CHK: bool>(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        if self.word(row) >> 62 == 1 {
            return self.type_lam::<CHK>(row, top, cx);
        }
        self.cached::<CHK>(row, m, top, cx)
    }

    /// The type of a row that is no function and reads variables, in this
    /// frame. Much else goes on while a type is worked out, so the entry is
    /// looked for again afterwards.
    #[inline(always)]
    fn cached<const CHK: bool>(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        let mask = m & READS;
        if m & BVAR_MASK_OVERFLOW != 0 || mask.count_ones() > KEY_VALUES {
            return self.cached_far::<CHK>(row, m, top, cx);
        }
        let sub = if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 };
        let first = self.first_copy(row);
        // SAFETY: the frame has a cell for every variable the row reads.
        let key = unsafe { Self::key_of(u64::from(mask), top, first, sub) };
        let e = self.loose_at(&key);
        // SAFETY: inside the cache.
        unsafe {
            if (*e).is(&key) {
                let had = (*e).typ;
                if had != 0 && (!CHK || had & UNCHECKED == 0) {
                    count!(self, TypeLooseHit);
                    return Ok(had & ID_MASK);
                }
            }
        }
        count!(self, TypeLooseMiss);
        self.cached_miss::<CHK>(row, top, cx, e, &key)
    }

    #[inline(never)]
    fn cached_miss<const CHK: bool>(
        &mut self,
        row: u32,
        top: *const V,
        cx: u64,
        e: *mut Loose,
        key: &super::store::Key,
    ) -> R<V> {
        // An open row whose type is not known is nearly always an
        // application.
        let v = if CHK && self.word(row) >> 62 == 0 {
            self.deep()?;
            self.tick()?;
            self.type_app::<true>(row, top, cx)?
        } else {
            self.type_miss::<CHK>(row, top, cx)?
        };
        // SAFETY: inside the cache.
        unsafe {
            if !(*e).is(key) {
                (*e).take(key);
            }
            (*e).typ = if CHK { v } else { v | UNCHECKED };
        }
        Ok(v)
    }

    /// The same for rows whose variables are far, or many, or none.
    #[inline(never)]
    fn cached_far<const CHK: bool>(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        count!(self, TypeFar);
        let sub = if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 };
        let mask = self.reads(row);
        if mask == 0 {
            return self.type_closed::<CHK>(row, sub);
        }
        if mask & FAR != 0 || mask.count_ones() > KEY_VALUES {
            if !self.seen_wide(row, false) {
                return self.type_miss::<CHK>(row, top, cx);
            }
            let r = self.mk_closure(T_RUN, row, m, top, cx)?;
            // The marks are the same as in the caches.
            let had = self.at(r).ty;
            if had != 0 && (!CHK || had & UNCHECKED == 0) {
                return Ok(had & ID_MASK);
            }
            let v = self.type_miss::<CHK>(row, top, cx)?;
            let v = self.keep(r, v)?;
            self.at_mut(r).ty = if CHK { v } else { v | UNCHECKED };
            return Ok(v);
        }
        let first = self.first_copy(row);
        // SAFETY: the frame has a cell for every variable the row reads.
        let key = unsafe { Self::key_of(mask, top, first, sub) };
        let e = self.loose_at(&key);
        // SAFETY: inside the cache.
        unsafe {
            if (*e).is(&key) {
                let had = (*e).typ;
                if had != 0 && (!CHK || had & UNCHECKED == 0) {
                    return Ok(had & ID_MASK);
                }
            }
        }
        self.cached_miss::<CHK>(row, top, cx, e, &key)
    }

    #[inline(never)]
    fn type_miss<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        self.deep()?;
        self.tick()?;
        let w = self.word(row);
        match w >> 62 {
            0 => return self.type_app::<CHK>(row, top, cx),
            1 => return self.type_lam::<CHK>(row, top, cx),
            2 => return self.type_pi::<CHK>(row, top, cx),
            _ => {}
        }
        match self.node(row) {
            Node::Sort(u) => {
                let u = self.lvl(u, cx as u32)?;
                self.mk_sort(Univ::succ(u))
            }
            Node::Const(..) | Node::Nat(_) | Node::String(_) | Node::ByteArray(_) => {
                let v = self.value(row, top, cx)?;
                self.type_of(v)
            }
            Node::Let(..) => self.type_let::<CHK>(row, top, cx),
            Node::Proj(s, i, e) => {
                let st = self.typed::<CHK>(e.raw(), top, cx)?;
                self.proj_type(st, s.raw(), i, |fk| fk.value(e.raw(), top, cx))
            }
            Node::Bvar(i) => {
                if i as u64 >= cx >> 32 {
                    fail!(self, "loose bound variable");
                }
                // SAFETY: the frame has the cell.
                let x = unsafe { *top.add(i) };
                self.type_of(x)
            }
            _ => fail!(self, "unexpected row"),
        }
    }

    /// Check a row whose value `x` is known: the type. `all`: `x` shows all
    /// of the row.
    #[inline(always)]
    fn type_valued(&mut self, row: u32, top: *const V, cx: u64, x: V, all: bool) -> R<V> {
        let ty = self.at(x).ty;
        if ty & TY_CHECKED != 0 && all {
            return Ok(ty & ID_MASK);
        }
        if all && self.word(row) >> 62 == 0 {
            self.shown = x;
        }
        let a = self.typed::<true>(row, top, cx);
        self.shown = 0;
        let a = a?;
        if all && a & !x & OPEN == 0 {
            let n = self.at_mut(x);
            n.ty = (n.ty & !(ID_MASK | TY_CHECKED)) | a | TY_CHECKED;
        }
        Ok(a)
    }

    /// Check that a row is a type, and give its value and its sort.
    #[inline(always)]
    pub(super) fn check_type(&mut self, row: u32, top: *const V, cx: u64) -> R<(V, V)> {
        let before = self.left_out;
        let x = self.value(row, top, cx)?;
        let all = self.left_out == before;
        let a = self.type_valued(row, top, cx, x, all)?;
        let s = self.ensure_sort(a)?;
        Ok((x, s))
    }

    /// Check an argument against its binder's domain. Returns its value, or
    /// the placeholder if no later type mentions it. `known`: the value, if
    /// the value of the whole application is known and shows all of it.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn check_arg(
        &mut self,
        row: u32,
        top: *const V,
        cx: u64,
        dom_row: u32,
        dtop: *const V,
        dcx: u64,
        need: bool,
        known: V,
    ) -> R<V> {
        let m = self.meta(row);
        let (x, a);
        if m & IS_BVAR_BIT != 0 {
            // SAFETY: the frame has a cell for the variable.
            x = unsafe { *top.add(self.bvar(row, m)) };
            debug_assert!(x > PH);
            count!(self, ArgBvar);
            a = self.type_of(x)?;
        } else {
            let w = self.word(row);
            if w >> 62 == 1 {
                count!(self, ArgLam);
                return self.check_lam_arg(row, top, cx, dom_row, dtop, dcx, need, known);
            }
            let mut all = false;
            let mut ty = 0;
            let mut v = PH;
            if known != 0 || need {
                let before = self.left_out;
                v = if known != 0 { known } else { self.eval(row, top, cx)? };
                all = self.left_out == before;
                ty = self.at(v).ty;
            }
            x = v;
            if ty & TY_CHECKED != 0 && all {
                count!(self, ArgChecked);
                a = ty & ID_MASK;
            } else {
                count!(self, ArgTyped);
                if all && w >> 62 == 0 {
                    self.shown = x;
                }
                let r = self.type_row::<true>(row, top, cx);
                self.shown = 0;
                a = r?;
                if all && a & !x & OPEN == 0 {
                    let n = self.at_mut(x);
                    n.ty = (n.ty & !(ID_MASK | TY_CHECKED)) | a | TY_CHECKED;
                }
            }
        }
        let d = self.eval(dom_row, dtop, dcx)?;
        if a != d {
            self.match_arg(a, d)?;
        }
        Ok(x)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_lam_arg(
        &mut self,
        row: u32,
        top: *const V,
        cx: u64,
        dom_row: u32,
        dtop: *const V,
        dcx: u64,
        need: bool,
        known: V,
    ) -> R<V> {
        let d = self.value(dom_row, dtop, dcx)?;
        self.check_fun(row, top, cx, d)?;
        if known != 0 {
            return Ok(known);
        }
        if need { self.value(row, top, cx) } else { Ok(PH) }
    }

    /// The type of an argument and its binder's domain are not the same
    /// value.
    #[inline(never)]
    fn match_arg(&mut self, a: V, d: V) -> R<()> {
        count!(self, ArgMatch);
        if !self.def_eq(a, d)? {
            fail!(self, "application type mismatch");
        }
        Ok(())
    }

    /// `(fun x : A => b) a`, where the function reads far: check its body
    /// under a new variable before the argument is put in.
    #[inline(never)]
    fn type_redex(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let save = self.fsp;
        let (f, arg) = pair(self.word(row));
        let (d, b) = pair(self.word(f));
        let s = self.typed::<true>(d, top, cx)?;
        self.ensure_sort(s)?;
        let open0 = self.open_ty.len();
        // SAFETY: `grow_frame` leaves room for the cell.
        let t = unsafe { self.grow_frame(top, cx, 1)?.sub(1) };
        let used = self.reads0(b);
        let x = if used {
            let dv = self.value(d, top, cx)?;
            self.open_local(dv)?
        } else {
            PH
        };
        // SAFETY: the cell in front of the frame.
        unsafe { *t = x };
        let mut bt = self.typed::<true>(b, t, cx + CELL)?;
        self.close_locals(open0);
        let dependent = used && Self::is_open(bt);
        let x = self.check_arg(arg, top, cx, d, top, cx, dependent, 0)?;
        // SAFETY: as above.
        unsafe { *t = x };
        if dependent {
            bt = self.typed::<false>(b, t, cx + CELL)?;
        }
        self.fsp = save;
        Ok(bt)
    }

    #[inline(always)]
    fn type_app<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let whole = if CHK { std::mem::take(&mut self.shown) } else { 0 };
        let save = self.fsp;
        // The rows of the arguments, last first.
        let mut small = [0u32; ARGS_INLINE];
        let mut ar: *const u32 = small.as_ptr();
        let mut n = 0usize;
        let mut f = row;
        loop {
            let w = self.word(f);
            if w >> 62 != 0 {
                break;
            }
            let (g, a) = pair(w);
            if n < ARGS_INLINE {
                small[n] = a;
            }
            n += 1;
            f = g;
        }
        if n == 0 {
            fail!(self, "unexpected row");
        }
        if n > ARGS_INLINE {
            self.need_cells(n as u64)?;
            // SAFETY: `need_cells` found the room.
            unsafe {
                let p = self.fsp.sub(n);
                self.fsp = p;
                let mut r = row;
                for k in 0..n {
                    let (g, a) = pair(self.word(r));
                    *p.add(k) = a;
                    r = g;
                }
                ar = p;
            }
        }
        let mine = self.fsp;
        let fw = self.word(f);
        // A function that is given its argument at once, in a long frame,
        // need not become a closure.
        if CHK && n == 1 && fw >> 62 == 1 && self.meta(f) & BVAR_MASK_OVERFLOW != 0 {
            return self.type_redex(row, top, cx);
        }
        // The values of the arguments, last first as the rows are. There may
        // be more behind them: those that the value of the function has
        // itself.
        let vals: *const V = if whole != 0 && self.tag(whole) == T_APP && self.nargs(whole) as usize >= n {
            self.rest(whole)
        } else {
            std::ptr::null()
        };
        let mut ty = self.type_row::<CHK>(f, top, cx)?;
        // The next argument is `ar[i - 1]`.
        let mut i = n;
        while i != 0 {
            ty = self.ensure_pi(ty)?;
            let lam = self.tag(ty) == T_PILAM;
            let want = if lam { 1 } else { 2 };
            let mut row_t = self.at(ty).a;
            let cod = self.at(ty).m2;
            if CHK {
                // Open consecutive binders as the export has them. Every
                // argument is checked against its domain at the arguments
                // before it.
                let (mut t, mut tcx) = self.open_frame(ty, i as u32)?;
                loop {
                    let (d, b) = pair(self.word(row_t));
                    let need = self.reads0(b);
                    // SAFETY: `i - 1 < n` rows and values.
                    let (arow, known) =
                        unsafe { (*ar.add(i - 1), if vals.is_null() { 0 } else { *vals.add(i - 1) }) };
                    let x = self.check_arg(arow, top, cx, d, t, tcx, need, known)?;
                    // SAFETY: `open_frame` left room for `i` cells.
                    unsafe {
                        t = t.sub(1);
                        *t = x;
                    }
                    tcx += CELL;
                    i -= 1;
                    row_t = b;
                    if cod != 0 || i == 0 || self.word(row_t) >> 62 != want {
                        break;
                    }
                }
                ty = if cod != 0 {
                    // The same for every argument.
                    cod
                } else if lam {
                    self.type_row::<false>(row_t, t, tcx)?
                } else {
                    self.eval(row_t, t, tcx)?
                };
            } else {
                if cod != 0 {
                    ty = cod;
                    i -= 1;
                    continue;
                }
                // Only what the type that is left mentions gets a value.
                let mut k = 0usize;
                loop {
                    row_t = pair(self.word(row_t)).1;
                    k += 1;
                    if k >= i || self.word(row_t) >> 62 != want {
                        break;
                    }
                }
                let (t, c) = self.open_frame(ty, k as u32)?;
                // SAFETY: `open_frame` left room for `k` cells.
                let t = unsafe { t.sub(k) };
                i -= k;
                let mut m = self.reads(row_t);
                let far = m & FAR != 0;
                m &= !FAR;
                if k < 63 {
                    m &= (1u64 << k) - 1;
                }
                #[cfg(debug_assertions)]
                for j in 0..k {
                    // SAFETY: one of the `k` cells.
                    unsafe { *t.add(j) = PH };
                }
                while m != 0 {
                    let j = m.trailing_zeros() as usize;
                    // SAFETY: `i + j < n` rows; one of the `k` cells.
                    unsafe {
                        let x = self.value(*ar.add(i + j), top, cx)?;
                        *t.add(j) = x;
                    }
                    m &= m - 1;
                }
                if far && k > 63 {
                    for j in 63..k {
                        // SAFETY: as above.
                        unsafe {
                            let x = self.value(*ar.add(i + j), top, cx)?;
                            *t.add(j) = x;
                        }
                    }
                }
                let tcx = c + k as u64 * CELL;
                ty = if lam { self.typed::<false>(row_t, t, tcx)? } else { self.value(row_t, t, tcx)? };
            }
            self.fsp = mine;
        }
        self.fsp = save;
        Ok(ty)
    }

    /// The type of a function's variable, which must be a type and equal to
    /// `d`, the domain of the function type that is asked for. `d` is known
    /// to be a type. If the row's value is the same and shows all of the row,
    /// the row is one too.
    #[inline(never)]
    fn check_dom(&mut self, row: u32, top: *const V, cx: u64, d: V) -> R<V> {
        let before = self.left_out;
        let a = self.value(row, top, cx)?;
        let all = self.left_out == before;
        if a == d && all {
            return Ok(a);
        }
        let t = self.type_valued(row, top, cx, a, all)?;
        self.ensure_sort(t)?;
        if !self.def_eq(a, d)? {
            fail!(self, "function type mismatch");
        }
        Ok(a)
    }

    #[inline(never)]
    fn type_lam<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let p = self.mk_closure(T_PILAM, row, self.meta(row), top, cx)?;
        count!(self, TypeLam);
        if !CHK || self.at(p).m3 != 0 {
            count!(self, TypeLamDone);
            return Ok(p);
        }
        self.deep()?;
        self.tick()?;
        let save = self.fsp;
        let open0 = self.open_ty.len();
        let mut depth = 0u32;
        let mut r = row;
        while self.word(r) >> 62 == 1 {
            depth += 1;
            r = pair(self.word(r)).1;
        }
        let mut t = self.grow_frame(top, cx, depth)?;
        let (mut row, mut cx) = (row, cx);
        loop {
            let (d, b) = pair(self.word(row));
            let x = if self.reads0(b) {
                let dv = self.check_type(d, t, cx)?.0;
                self.open_local(dv)?
            } else {
                let s = self.typed::<true>(d, t, cx)?;
                self.ensure_sort(s)?;
                PH
            };
            // SAFETY: `grow_frame` left room for one cell per binder.
            unsafe {
                t = t.sub(1);
                *t = x;
            }
            cx += CELL;
            row = b;
            if self.word(row) >> 62 != 1 {
                break;
            }
        }
        let bt = self.typed::<true>(row, t, cx)?;
        self.close_locals(open0);
        self.fsp = save;
        // Putting an argument in the variable's place leaves a closed type
        // as it is.
        if depth == 1 && !Self::is_open(bt) {
            self.at_mut(p).m2 = bt;
        }
        self.at_mut(p).m3 = 1;
        Ok(p)
    }

    #[inline(never)]
    fn type_pi<const CHK: bool>(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        self.deep()?;
        let save = self.fsp;
        let open0 = self.open_ty.len();
        let base = self.stk.len();
        let mut depth = 0u32;
        let mut r = row;
        while self.word(r) >> 62 == 2 {
            depth += 1;
            r = pair(self.word(r)).1;
        }
        let t0 = self.grow_frame(top, cx, depth)?;
        let (row0, cx0) = (row, cx);
        let (mut t, mut row, mut cx) = (t0, row, cx);
        loop {
            let (d, b) = pair(self.word(row));
            let r0 = self.reads0(b);
            let mut x = PH;
            if CHK && r0 {
                let (a, s) = self.check_type(d, t, cx)?;
                self.stk.push(self.at(s).a);
                x = self.open_local(a)?;
            } else {
                if CHK {
                    let ty = self.typed::<true>(d, t, cx)?;
                    let s = self.ensure_sort(ty)?;
                    self.stk.push(self.at(s).a);
                }
                if r0 {
                    let a = self.value(d, t, cx)?;
                    x = self.open_local(a)?;
                }
            }
            // SAFETY: `grow_frame` left room for one cell per binder.
            unsafe {
                t = t.sub(1);
                *t = x;
            }
            cx += CELL;
            row = b;
            if self.word(row) >> 62 != 2 {
                break;
            }
        }
        let ty = self.typed::<CHK>(row, t, cx)?;
        let s = self.ensure_sort(ty)?;
        let mut l = self.level(s);
        if CHK {
            while self.stk.len() > base {
                let d = Univ::from_raw(self.stk.pop().unwrap());
                l = imax(d, l);
            }
        } else if !l.is_zero() {
            // Into a proposition, the domains' universes do not matter; else
            // from the innermost out. The frame of an outer binder is the end
            // of the inner's.
            let mut r = row0;
            for _ in 0..depth {
                let (d, b) = pair(self.word(r));
                self.stk.push(d);
                r = b;
            }
            for k in (0..depth).rev() {
                let d = self.stk.pop().unwrap();
                // SAFETY: the frame as it was after `k` binders.
                let tk = unsafe { t0.sub(k as usize) };
                let ty = self.typed::<false>(d, tk, cx0 + u64::from(k) * CELL)?;
                let s = self.ensure_sort(ty)?;
                l = imax(self.level(s), l);
            }
        }
        self.close_locals(open0);
        self.fsp = save;
        self.mk_sort(l)
    }

    fn check_let(&mut self, ty: u32, val: u32, top: *const V, cx: u64) -> R<()> {
        let d = self.check_type(ty, top, cx)?.0;
        if self.word(val) >> 62 == 1 {
            return self.check_fun(val, top, cx, d);
        }
        let a = self.typed::<true>(val, top, cx)?;
        if a != d && !self.def_eq(a, d)? {
            fail!(self, "let value type mismatch");
        }
        Ok(())
    }

    /// Through the `let`s that a row begins with: the frame with their
    /// values, and the row and `cx` behind them.
    fn enter_lets<const CHK: bool>(&mut self, row: &mut u32, top: *const V, cx: &mut u64) -> R<*mut V> {
        let mut depth = 0u32;
        let mut r = *row;
        while let Node::Let(_, _, body) = self.node(r) {
            depth += 1;
            r = body.raw();
        }
        let mut t = self.grow_frame(top, *cx, depth)?;
        while let Node::Let(ty, val, body) = self.node(*row) {
            if CHK {
                self.check_let(ty.raw(), val.raw(), t, *cx)?;
            }
            let x = if self.reads0(body.raw()) { self.value(val.raw(), t, *cx)? } else { PH };
            // SAFETY: `grow_frame` left room for one cell per `let`.
            unsafe {
                t = t.sub(1);
                *t = x;
            }
            *cx += CELL;
            *row = body.raw();
        }
        Ok(t)
    }

    #[inline(never)]
    fn type_let<const CHK: bool>(&mut self, mut row: u32, top: *const V, mut cx: u64) -> R<V> {
        let save = self.fsp;
        let t = self.enter_lets::<CHK>(&mut row, top, &mut cx)?;
        let r = self.typed::<CHK>(row, t, cx)?;
        self.fsp = save;
        Ok(r)
    }

    /// Check a row against the type it is to have; a function, binder by
    /// binder.
    #[inline(never)]
    pub(super) fn check_row(&mut self, mut row: u32, top: *const V, mut cx: u64, ty: V) -> R<()> {
        let w = self.word(row);
        if w >> 62 == 1 {
            return self.check_fun(row, top, cx, ty);
        }
        if w >> 58 == KIND_WIDE && matches!(self.node(row), Node::Let(..)) {
            self.deep()?;
            let save = self.fsp;
            let f = self.enter_lets::<true>(&mut row, top, &mut cx)?;
            self.check_row(row, f, cx, ty)?;
            self.fsp = save;
            return Ok(());
        }
        let a = self.typed::<true>(row, top, cx)?;
        if a != ty && !self.def_eq(a, ty)? {
            fail!(self, "type mismatch");
        }
        Ok(())
    }

    #[inline(never)]
    fn check_fun(&mut self, row: u32, top: *const V, cx: u64, ty: V) -> R<()> {
        self.deep()?;
        self.tick()?;
        let m = self.meta(row);
        // A long frame is kept only when the row comes a second time.
        let cache = m & BVAR_MASK_OVERFLOW == 0 || self.tag(ty) != T_PI || self.seen_wide(row, false);
        let p = if cache { self.mk_closure(T_PILAM, row, m, top, cx)? } else { 0 };
        if p == 0 || self.at(p).m3 == 0 {
            let w = if self.is_pi(ty) { ty } else { self.whnf(ty)? };
            if self.tag(w) == T_PI {
                // Both through their binders, each with its own frame.
                let save = self.fsp;
                let open0 = self.open_ty.len();
                let mut depth = 0u32;
                let mut tr = self.at(w).a;
                let (mut r, mut q) = (row, tr);
                while self.word(r) >> 62 == 1 && self.word(q) >> 62 == 2 {
                    depth += 1;
                    r = pair(self.word(r)).1;
                    q = pair(self.word(q)).1;
                }
                let mut f = self.grow_frame(top, cx, depth)?;
                let (mut t, mut tcx) = self.open_frame(w, depth)?;
                let (mut row, mut cx) = (row, cx);
                for _ in 0..depth {
                    let (bd, bb) = pair(self.word(row));
                    let (ed, eb) = pair(self.word(tr));
                    let dv = self.value(ed, t, tcx)?;
                    let a = self.check_dom(bd, f, cx, dv)?;
                    let x = if self.reads0(bb) || self.reads0(eb) { self.open_local(a)? } else { PH };
                    // SAFETY: both frames have room for `depth` cells.
                    unsafe {
                        f = f.sub(1);
                        *f = x;
                        t = t.sub(1);
                        *t = x;
                    }
                    cx += CELL;
                    tcx += CELL;
                    row = bb;
                    tr = eb;
                }
                let expected = self.value(tr, t, tcx)?;
                // The type's frame is dead: the body can go on in `f`.
                self.fsp = f;
                self.check_row(row, f, cx, expected)?;
                self.close_locals(open0);
                self.fsp = save;
                if p != 0 {
                    self.at_mut(p).m3 = 1;
                    self.put_eq(p, ty);
                }
                return Ok(());
            }
            self.type_lam::<true>(row, top, cx)?;
        }
        if p == 0 {
            fail!(self, "function type mismatch");
        }
        if !self.def_eq(p, ty)? {
            fail!(self, "function type mismatch");
        }
        Ok(())
    }
}
