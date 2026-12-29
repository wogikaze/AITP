//! Rows, frames, universe levels, and the evaluation of rows into values.

use super::store::Key;
use super::*;

/// The two rows of an application, a function or a function type.
#[inline(always)]
pub(super) fn pair(w: u64) -> (u32, u32) {
    (((w >> 31) & 0x7FFF_FFFF) as u32, (w & 0x7FFF_FFFF) as u32)
}

const KIND_SHIFT: u32 = 58;
const PAYLOAD: u64 = (1 << KIND_SHIFT) - 1;

/// Which variables a row reads whose own word does not say: bit `i` of
/// `mask` is variable `i`; bit 63: also some from the 63rd on, which
/// `fars[far..]` lists behind their number.
#[derive(Clone, Copy, Default)]
pub(super) struct WideSlot {
    row: u32,
    far: u32,
    mask: u64,
}

const FAR: u64 = 1 << 63;
/// Arguments that an application's evaluation keeps on the stack.
const APP_INLINE: u32 = 22;

impl Fk {
    // -----------------------------------------------------------------------
    // Rows.

    #[inline(always)]
    pub(super) fn word(&self, row: u32) -> u64 {
        debug_assert!(row != 0 && row <= self.nrows);
        if row > self.nflat {
            return self.word_cold(row);
        }
        // SAFETY: rows come from rows, and the first was checked by
        // `need_closed`.
        unsafe { *self.words.add(row as usize - 1) }
    }

    /// A row of the base that does not lie with the first ones.
    #[cold]
    #[inline(never)]
    fn word_cold(&self, row: u32) -> u64 {
        self.k().arena.word(Self::id(row))
    }

    #[inline(always)]
    pub(super) fn meta(&self, row: u32) -> u32 {
        debug_assert!(row != 0 && row <= self.nrows);
        if row > self.nflat {
            return self.meta_cold(row);
        }
        // SAFETY: as in `word`.
        let m = unsafe { (*self.metas.add(row as usize - 1)).load(Relaxed) };
        if m & META_READY_BIT != 0 {
            return m;
        }
        self.meta_cold(row)
    }

    #[cold]
    #[inline(never)]
    fn meta_cold(&self, row: u32) -> u32 {
        self.k().arena.meta_of(Self::id(row))
    }

    #[inline(always)]
    pub(super) fn id(row: u32) -> ExprId {
        debug_assert!(row != 0);
        // SAFETY: a row is the raw value of an identifier.
        unsafe { ExprId::from_raw_unchecked(row) }
    }

    #[inline(always)]
    pub(super) fn node(&self, row: u32) -> Node {
        self.k().arena.get(Self::id(row))
    }

    /// The variable that a row which is one stands for.
    #[inline(always)]
    pub(super) fn bvar(&self, row: u32, m: u32) -> usize {
        if m & BVAR_MASK_OVERFLOW == 0 {
            (m & READS).trailing_zeros() as usize
        } else {
            (self.word(row) & PAYLOAD) as usize
        }
    }

    /// Which variables a row reads: bit `i` is variable `i`, bit 63 says
    /// that `far_reads` lists more.
    #[inline(always)]
    pub(super) fn reads(&mut self, row: u32) -> u64 {
        let m = self.meta(row);
        if m & BVAR_MASK_OVERFLOW == 0 {
            return u64::from(m & READS);
        }
        self.wide_reads(row).mask
    }

    #[inline(always)]
    pub(super) fn reads0(&mut self, row: u32) -> bool {
        let m = self.meta(row);
        if m & BVAR_MASK_OVERFLOW == 0 {
            return m & 1 != 0;
        }
        self.wide_reads(row).mask & 1 != 0
    }

    /// The row has no loose variable.
    #[inline(always)]
    pub(super) fn closed_row(&mut self, row: u32) -> bool {
        let m = self.meta(row);
        m & READS_ANY == 0 || (m & BVAR_MASK_OVERFLOW != 0 && self.wide_reads(row).mask == 0)
    }

    /// For the type, value or rule of a declaration: a row of the export
    /// that stays as it is, without loose variables.
    pub(super) fn need_closed(&mut self, row: u32) -> R<()> {
        if row == 0 || row > self.nrows {
            fail!(self, "row outside the export");
        }
        if !self.closed_row(row) {
            fail!(self, "loose bound variable");
        }
        Ok(())
    }

    #[inline(always)]
    fn wide_spot(&self, row: u32) -> usize {
        (row.wrapping_mul(0x9E37_79B1) >> 7) as usize & (self.wide.len() - 1)
    }

    #[inline(always)]
    fn wide_find(&self, row: u32) -> Option<WideSlot> {
        let mut i = self.wide_spot(row);
        loop {
            let s = self.wide[i];
            if s.row == row {
                return Some(s);
            }
            if s.row == 0 {
                return None;
            }
            i = (i + 1) & (self.wide.len() - 1);
        }
    }

    fn wide_put(&mut self, s: WideSlot) {
        if (self.wide_n + 1) * 2 > self.wide.len() as u32 {
            let larger = vec![WideSlot::default(); self.wide.len() * 2];
            let old = std::mem::replace(&mut self.wide, larger);
            for s in old {
                if s.row != 0 {
                    let mut i = self.wide_spot(s.row);
                    while self.wide[i].row != 0 {
                        i = (i + 1) & (self.wide.len() - 1);
                    }
                    self.wide[i] = s;
                }
            }
        }
        let mut i = self.wide_spot(s.row);
        while self.wide[i].row != 0 {
            i = (i + 1) & (self.wide.len() - 1);
        }
        self.wide[i] = s;
        self.wide_n += 1;
    }

    pub(super) fn clear_wide(&mut self) {
        if self.wide.len() > 1 << 16 {
            self.wide = vec![WideSlot::default(); 1 << 12];
        } else {
            self.wide.fill(WideSlot::default());
        }
        self.wide_n = 0;
        self.fars.clear();
        self.fars.push(0);
        self.seen_wide.fill(0);
    }

    #[inline(never)]
    pub(super) fn wide_reads(&mut self, row: u32) -> WideSlot {
        count!(self, WideReads);
        if let Some(s) = self.wide_find(row) {
            return s;
        }
        // What a row reads follows from what its parts read; those that do
        // not say so themselves first.
        let base = self.wide_stk.len();
        self.wide_stk.push(row);
        while self.wide_stk.len() > base {
            let r = *self.wide_stk.last().unwrap();
            if self.wide_find(r).is_some() {
                self.wide_stk.pop();
                continue;
            }
            let node = self.node(r);
            let (parts, n): ([u32; 3], usize) = match node {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => ([a.raw(), b.raw(), 0], 2),
                Node::Let(a, b, c) => ([a.raw(), b.raw(), c.raw()], 3),
                Node::Proj(_, _, a) => ([a.raw(), 0, 0], 1),
                _ => ([0; 3], 0),
            };
            let mut waits = false;
            for &p in &parts[..n] {
                if self.meta(p) & BVAR_MASK_OVERFLOW != 0 && self.wide_find(p).is_none() {
                    self.wide_stk.push(p);
                    waits = true;
                }
            }
            if waits {
                continue;
            }
            let of = |fk: &Self, p: u32| -> (u64, u32) {
                let m = fk.meta(p);
                if m & BVAR_MASK_OVERFLOW == 0 {
                    return (u64::from(m & READS), 0);
                }
                let s = fk.wide_find(p).unwrap();
                (s.mask, s.far)
            };
            let (mask, far) = match node {
                Node::Bvar(i) if i < 63 => (1u64 << i, 0),
                Node::Bvar(i) => {
                    let at = self.fars.len() as u32;
                    self.fars.push(1);
                    self.fars.push(i.min(u32::MAX as usize) as u32);
                    (FAR, at)
                }
                Node::App(a, b) => {
                    let (x, y) = (of(self, a.raw()), of(self, b.raw()));
                    self.both(x, y)
                }
                Node::Lam(a, b) | Node::Pi(a, b) => {
                    let (x, y) = (of(self, a.raw()), of(self, b.raw()));
                    let y = self.under(y);
                    self.both(x, y)
                }
                Node::Let(a, b, c) => {
                    let (x, y, z) = (of(self, a.raw()), of(self, b.raw()), of(self, c.raw()));
                    let z = self.under(z);
                    let xy = self.both(x, y);
                    self.both(xy, z)
                }
                Node::Proj(_, _, a) => of(self, a.raw()),
                _ => (0, 0),
            };
            self.wide_put(WideSlot { row: r, far, mask });
            self.wide_stk.pop();
        }
        self.wide_find(row).unwrap()
    }

    /// The variables of two parts.
    fn both(&mut self, a: (u64, u32), b: (u64, u32)) -> (u64, u32) {
        let mask = a.0 | b.0;
        if a.1 == 0 || a.1 == b.1 {
            return (mask, b.1);
        }
        if b.1 == 0 {
            return (mask, a.1);
        }
        let (na, nb) = (self.fars[a.1 as usize] as usize, self.fars[b.1 as usize] as usize);
        let (mut i, mut j) = (a.1 as usize + 1, b.1 as usize + 1);
        let (ea, eb) = (i + na, j + nb);
        let at = self.fars.len();
        self.fars.push(0);
        while i < ea || j < eb {
            let x = if i < ea { self.fars[i] } else { u32::MAX };
            let y = if j < eb { self.fars[j] } else { u32::MAX };
            self.fars.push(x.min(y));
            i += usize::from(x <= y);
            j += usize::from(y <= x);
        }
        self.fars[at] = (self.fars.len() - at - 1) as u32;
        (mask, at as u32)
    }

    /// The variables of a part that is under one more binder.
    fn under(&mut self, a: (u64, u32)) -> (u64, u32) {
        let mut mask = (a.0 & !FAR) >> 1;
        if a.1 == 0 {
            return (mask, 0);
        }
        let n = self.fars[a.1 as usize] as usize;
        let at = self.fars.len();
        self.fars.push(0);
        for i in 0..n {
            let v = self.fars[a.1 as usize + 1 + i] - 1;
            if v < 63 {
                mask |= 1 << v;
            } else {
                self.fars.push(v);
            }
        }
        let left = self.fars.len() - at - 1;
        if left == 0 {
            self.fars.pop();
            return (mask, 0);
        }
        self.fars[at] = left as u32;
        (mask | FAR, at as u32)
    }

    /// How many values a closure of this row keeps.
    pub(super) fn captured(&self, row: u32) -> u32 {
        let m = self.meta(row);
        if m & BVAR_MASK_OVERFLOW == 0 {
            return (m & READS).count_ones();
        }
        // Whoever made the closure asked what the row reads.
        let s = self.wide_find(row).expect("a closure's row is known");
        (s.mask & !FAR).count_ones() + if s.far != 0 { self.fars[s.far as usize] } else { 0 }
    }

    /// A row that reads far was met before; for values or for types.
    pub(super) fn seen_wide(&mut self, row: u32, value: bool) -> bool {
        let key = u64::from(row) * 2 + u64::from(value) + 1;
        let i = spot(key, 12);
        let seen = self.seen_wide[i] == key;
        self.seen_wide[i] = key;
        seen
    }

    // -----------------------------------------------------------------------
    // Universe levels.

    /// The parameters every declaration's own are renamed to.
    pub(super) fn canonical(&mut self, n: usize) -> Levels {
        if let Some(&levels) = self.canon_lists.get(n) {
            return levels;
        }
        while self.canon.len() < n {
            let name = Name::new(&format!("{}{}", crate::arena::name::RESERVED, self.canon.len()));
            self.canon.push(Univ::param(name));
        }
        for k in self.canon_lists.len()..=n {
            self.canon_lists.push(Levels::from_univs(&self.canon[..k]));
        }
        self.canon_lists[n]
    }

    pub(super) fn mk_sub(&mut self, params: Params, levels: Levels) -> R<u32> {
        if params.len() != levels.len() {
            fail!(self, "universe level count mismatch");
        }
        if params.len() == 0 {
            return Ok(0);
        }
        if let Some(&id) = self.sub_ids.get(&(params.raw(), levels.raw())) {
            return Ok(id);
        }
        let id = self.subs.len() as u32;
        if id > SUB_MAX {
            fail!(self, "too many universe substitutions");
        }
        self.subs.push((params, levels));
        self.sub_ids.insert((params.raw(), levels.raw()), id);
        Ok(id)
    }

    /// A constant's levels for its declaration's parameters.
    pub(super) fn sub_of(&mut self, c: V) -> R<u32> {
        let n = *self.at(c);
        if n.m1 != 0 {
            return Ok(n.m1 - 1);
        }
        let Some(fc) = self.k().fast_const(Name::from_raw(n.a)) else {
            fail!(self, "unknown constant")
        };
        let params = fc.params;
        let s = self.mk_sub(params, Levels::from_raw(n.b))?;
        self.at_mut(c).m1 = s + 1;
        Ok(s)
    }

    pub(super) fn lvl(&mut self, u: Univ, sub: u32) -> R<Univ> {
        if !u.has_param() {
            return Ok(u);
        }
        if sub == 0 {
            fail!(self, "universe parameter where none is declared");
        }
        let key = u64::from(sub) << 32 | u64::from(u.raw());
        let s = self.lvc[spot(key, LEVEL_BITS)];
        if s.used != 0 && s.key == key {
            return Ok(Univ::from_raw(s.val));
        }
        let (params, levels) = self.subs[sub as usize];
        let Some(r) = crate::kernel::hc::subst_univ(u, params.as_slice(), levels.as_slice()) else {
            fail!(self, "undeclared universe parameter")
        };
        self.lvc[spot(key, LEVEL_BITS)] = LevelSlot { key, val: r.raw(), used: 1 };
        Ok(r)
    }

    #[inline(always)]
    pub(super) fn lvl_list(&mut self, ls: Levels, sub: u32) -> R<Levels> {
        if !ls.has_param() {
            return Ok(ls);
        }
        let key = u64::from(sub) << 32 | u64::from(ls.raw());
        let s = self.llc[spot(key, LIST_BITS)];
        if s.used != 0 && s.key == key {
            return Ok(Levels::from_raw(s.val));
        }
        self.lvl_list_miss(ls, sub)
    }

    #[inline(never)]
    fn lvl_list_miss(&mut self, ls: Levels, sub: u32) -> R<Levels> {
        let slice = ls.as_slice();
        let mut out = [Univ::ZERO; 8];
        let r = if slice.len() <= 8 {
            for (i, &u) in slice.iter().enumerate() {
                out[i] = self.lvl(u, sub)?;
            }
            Levels::from_univs(&out[..slice.len()])
        } else {
            let mut big = Vec::with_capacity(slice.len());
            for &u in slice {
                big.push(self.lvl(u, sub)?);
            }
            Levels::from_univs(&big)
        };
        let key = u64::from(sub) << 32 | u64::from(ls.raw());
        self.llc[spot(key, LIST_BITS)] = LevelSlot { key, val: r.raw(), used: 1 };
        Ok(r)
    }

    pub(super) fn univ_eq(&mut self, a: Univ, b: Univ) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let key = if a.raw() < b.raw() { (a.raw(), b.raw()) } else { (b.raw(), a.raw()) };
        if let Some(&r) = self.univ_eq.get(&key) {
            return Ok(r);
        }
        // SAFETY: the kernel is this check's for its duration, and nothing
        // else of it is borrowed here.
        let r = match unsafe { (*self.k).level_eq(a, b) } {
            Ok(r) => r,
            Err(_) => fail!(self, "universe levels too hard"),
        };
        self.univ_eq.insert(key, r);
        Ok(r)
    }

    /// Whether a level is zero for every value of its parameters.
    pub(super) fn is_zero(&mut self, u: Univ) -> R<bool> {
        if u.is_zero() {
            return Ok(true);
        }
        self.univ_eq(u, Univ::ZERO)
    }

    pub(super) fn same_levels(&mut self, a: Levels, b: Levels) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let (x, y) = (a.as_slice(), b.as_slice());
        if x.len() != y.len() {
            return Ok(false);
        }
        for i in 0..x.len() {
            if !self.univ_eq(x[i], y[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // -----------------------------------------------------------------------
    // Frames. With one goes `cx`: the universe substitution, and above bit
    // 32 how many cells the frame has.

    #[inline(always)]
    pub(super) fn need_cells(&mut self, k: u64) -> R<()> {
        // SAFETY: both point into the frames' mapping.
        if k > unsafe { self.fsp.offset_from(self.fbase) } as u64 {
            fail!(self, "too many variables");
        }
        Ok(())
    }

    /// The frame `top` with room for `more` cells in front, in place if
    /// nothing is in the way. Who calls takes the cells back by setting
    /// `fsp` to what it was.
    #[inline(never)]
    pub(super) fn grow_frame(&mut self, top: *const V, cx: u64, more: u32) -> R<*mut V> {
        if top == self.fsp.cast_const() {
            self.need_cells(u64::from(more))?;
            // SAFETY: `need_cells` found the room.
            self.fsp = unsafe { self.fsp.sub(more as usize) };
            return Ok(top.cast_mut());
        }
        let n = (cx >> 32) as usize;
        self.need_cells(n as u64 + u64::from(more))?;
        // SAFETY: there is room for the copy and the cells in front of it.
        unsafe {
            let t = self.fsp.sub(n);
            std::ptr::copy_nonoverlapping(top, t, n);
            self.fsp = t.sub(more as usize);
            Ok(t)
        }
    }

    /// The frame of a closure, likewise: what it keeps, each at the
    /// variable it is the value of.
    #[inline(always)]
    pub(super) fn open_frame(&mut self, v: V, more: u32) -> R<(*mut V, u64)> {
        let n = *self.at(v);
        let m = self.meta(n.a);
        if m & BVAR_MASK_OVERFLOW != 0 {
            return self.open_frame_far(v, more);
        }
        let mut mask = m & READS;
        let width = 32 - mask.leading_zeros();
        self.need_cells(u64::from(width + 8 + more))?;
        let mut c = self.rest(v);
        // SAFETY: the cells were found; the closure keeps one value for
        // every variable of the mask.
        unsafe {
            let t = self.fsp.sub(((width + 7) & !7) as usize);
            #[cfg(debug_assertions)]
            for i in 0..width as usize {
                *t.add(i) = PH;
            }
            while mask != 0 {
                *t.add(mask.trailing_zeros() as usize) = *c;
                c = c.add(1);
                mask &= mask - 1;
            }
            self.fsp = t.sub(more as usize);
            Ok((t, u64::from(width) << 32 | u64::from(n.w >> SUB_SHIFT)))
        }
    }

    #[inline(never)]
    fn open_frame_far(&mut self, v: V, more: u32) -> R<(*mut V, u64)> {
        let n = *self.at(v);
        let s = self.wide_reads(n.a);
        let mut mask = s.mask & !FAR;
        let nfar = if s.far != 0 { self.fars[s.far as usize] as usize } else { 0 };
        let width = if nfar != 0 {
            self.fars[s.far as usize + nfar] + 1
        } else {
            64 - mask.leading_zeros()
        };
        self.need_cells(u64::from(width) + 8 + u64::from(more))?;
        let mut c = self.rest(v);
        // SAFETY: as in `open_frame`.
        unsafe {
            let t = self.fsp.sub(((width + 7) & !7) as usize);
            // Far apart, most cells are no variable's that the row reads.
            for i in 0..width as usize {
                *t.add(i) = PH;
            }
            while mask != 0 {
                *t.add(mask.trailing_zeros() as usize) = *c;
                c = c.add(1);
                mask &= mask - 1;
            }
            for i in 1..=nfar {
                *t.add(self.fars[s.far as usize + i] as usize) = *c;
                c = c.add(1);
            }
            self.fsp = t.sub(more as usize);
            Ok((t, u64::from(width) << 32 | u64::from(n.w >> SUB_SHIFT)))
        }
    }

    // -----------------------------------------------------------------------
    // Closures.

    /// What the row reads of the frame, behind the row itself. `m`: the
    /// row's metadata.
    #[inline(always)]
    pub(super) fn mk_closure(&mut self, t: u32, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        if m & BVAR_MASK_OVERFLOW != 0 {
            return self.mk_closure_far(t, row, m, top, cx);
        }
        let w = t | if m & UNIV_PARAM_BIT != 0 { (cx as u32) << SUB_SHIFT } else { 0 };
        // The first copy: its other copies are the same function of what
        // they read, in the same order.
        let first = self.first_copy(row);
        let p: *mut u32 = self.gathered.as_mut_ptr().cast();
        let mut mask = m & READS;
        let n = mask.count_ones();
        let mut k = 1usize;
        let mut newest = 0;
        // SAFETY: the buffer has room for the row, the values and the zeros
        // behind them; the frame has a cell for every variable the row reads.
        unsafe {
            *p = first;
            while mask != 0 {
                let x = *top.add(mask.trailing_zeros() as usize);
                debug_assert!(x > PH, "a closure keeps a variable that nothing was to read");
                *p.add(k) = x;
                newest = newest.max(x);
                k += 1;
                mask &= mask - 1;
            }
            let end = (k + 1).max(8);
            while k < end {
                *p.add(k) = 0;
                k += 1;
            }
        }
        self.intern(w, p.cast(), (n + 2) / 2, newest)
    }

    #[inline(never)]
    fn mk_closure_far(&mut self, t: u32, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        let w = t | if m & UNIV_PARAM_BIT != 0 { (cx as u32) << SUB_SHIFT } else { 0 };
        let s = self.wide_reads(row);
        let mut mask = s.mask & !FAR;
        let nfar = if s.far != 0 { self.fars[s.far as usize] as usize } else { 0 };
        let n = mask.count_ones() as usize + nfar;
        let mut buf: Vec<u64> = vec![0; (n + 2) / 2 + 4];
        let p: *mut u32 = buf.as_mut_ptr().cast();
        let mut k = 1usize;
        let mut newest = 0;
        // SAFETY: the buffer has room; the frame has a cell for every
        // variable the row reads.
        unsafe {
            *p = row;
            while mask != 0 {
                let x = *top.add(mask.trailing_zeros() as usize);
                *p.add(k) = x;
                newest = newest.max(x);
                k += 1;
                mask &= mask - 1;
            }
            for i in 1..=nfar {
                let x = *top.add(self.fars[s.far as usize + i] as usize);
                *p.add(k) = x;
                newest = newest.max(x);
                k += 1;
            }
        }
        self.intern(w, buf.as_ptr(), (n as u32 + 2) / 2, newest)
    }

    #[inline(always)]
    pub(super) fn body_row(&self, b: V) -> u32 {
        pair(self.word(self.at(b).a)).1
    }

    #[inline(always)]
    pub(super) fn dom_row(&self, b: V) -> u32 {
        pair(self.word(self.at(b).a)).0
    }

    #[inline(always)]
    pub(super) fn body_reads0(&mut self, b: V) -> bool {
        let r = self.body_row(b);
        self.reads0(r)
    }

    /// The type of the variable that a binder binds.
    #[inline(always)]
    pub(super) fn dom(&mut self, b: V) -> R<V> {
        let d = self.at(b).m0;
        if d != 0 {
            return Ok(d);
        }
        self.dom_miss(b)
    }

    #[inline(never)]
    fn dom_miss(&mut self, b: V) -> R<V> {
        let save = self.fsp;
        let (t, cx) = self.open_frame(b, 0)?;
        let d = self.value(self.dom_row(b), t, cx);
        self.fsp = save;
        let d = self.keep(b, d?)?;
        self.at_mut(b).m0 = d;
        Ok(d)
    }

    /// What a binder gives for `x`: a function's body, a function type's
    /// codomain, or for the type of a function the type of its body.
    pub(super) fn inst(&mut self, b: V, x: V) -> R<V> {
        let c = self.at(b).m2;
        if c != 0 {
            return Ok(c);
        }
        count!(self, Inst);
        let body = self.body_row(b);
        let r0 = self.reads0(body);
        let save = self.fsp;
        let (t, cx) = self.open_frame(b, 1)?;
        // SAFETY: `open_frame` left room for the cell.
        let t = unsafe {
            let t = t.sub(1);
            *t = if r0 { x } else { PH };
            t
        };
        let cx = cx + CELL;
        let r = if self.tag(b) == T_PILAM {
            self.typed::<false>(body, t, cx)
        } else {
            self.value(body, t, cx)
        };
        self.fsp = save;
        let r = r?;
        if !r0 {
            let r = self.keep(b, r)?;
            self.at_mut(b).m2 = r;
        }
        Ok(r)
    }

    // -----------------------------------------------------------------------
    // Evaluation. Nothing is reduced: an application becomes an application
    // value whatever its head, a function a closure, a constant itself. The
    // one exception is a `let`, whose variable is its value.

    /// A value with `PART`, from one of the caches.
    #[inline(always)]
    fn known(&mut self, val: u32) -> V {
        self.left_out += u64::from(val >> 31);
        val & ID_MASK
    }

    #[inline(always)]
    pub(super) fn eval(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let m = self.meta(row);
        if m & IS_BVAR_BIT != 0 {
            let i = self.bvar(row, m);
            debug_assert!((i as u64) < cx >> 32);
            // SAFETY: a frame has a cell for every loose variable of the
            // rows that are evaluated in it.
            let x = unsafe { *top.add(i) };
            debug_assert!(x > PH, "variable {i} of row {row} was not to be read");
            count!(self, EvalBvar);
            return Ok(x);
        }
        if m & READS_ANY == 0 {
            return self.eval_closed(row, if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 });
        }
        self.eval_open(row, m, top, cx)
    }

    /// The same by a call: `eval` is long, which is good for the few places
    /// that run all the time. All others share this copy.
    #[inline(never)]
    pub(super) fn value(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        self.eval(row, top, cx)
    }

    #[inline(always)]
    pub(super) fn shut_at(&self, key: u64) -> *mut Shut {
        // SAFETY: inside the cache.
        unsafe { self.shut.add(spot(key, SHUT_BITS)) }
    }

    /// The place, made this key's own.
    #[inline(always)]
    pub(super) fn shut_take(&self, row: u32, sub: u32) -> *mut Shut {
        let key = u64::from(row) << 32 | u64::from(sub);
        let s = self.shut_at(key);
        // SAFETY: inside the cache.
        unsafe {
            if (*s).key != key {
                *s = Shut { key, val: 0, typ: 0 };
            }
        }
        s
    }

    #[inline(always)]
    pub(super) fn eval_closed(&mut self, row: u32, sub: u32) -> R<V> {
        let key = u64::from(row) << 32 | u64::from(sub);
        // SAFETY: inside the cache.
        let s = unsafe { *self.shut_at(key) };
        if s.key == key && s.val != 0 {
            count!(self, EvalShutHit);
            return Ok(self.known(s.val));
        }
        count!(self, EvalShutMiss);
        self.eval_closed_miss(row, sub)
    }

    #[inline(never)]
    fn eval_closed_miss(&mut self, row: u32, sub: u32) -> R<V> {
        let before = self.left_out;
        let v = self.eval_miss(row, std::ptr::null(), u64::from(sub))?;
        let part = if self.left_out != before { PART } else { 0 };
        // SAFETY: inside the cache.
        unsafe { (*self.shut_take(row, sub)).val = v | part };
        Ok(v)
    }

    #[inline(always)]
    fn eval_open(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        match self.word(row) >> 62 {
            1 => {
                count!(self, EvalClosure);
                self.mk_closure(T_LAM, row, m, top, cx)
            }
            2 => {
                count!(self, EvalClosure);
                self.mk_closure(T_PI, row, m, top, cx)
            }
            _ => self.cached_value(row, m, top, cx),
        }
    }

    /// The key of a row that reads the variables of `mask`, at most twelve.
    #[inline(always)]
    pub(super) unsafe fn key_of(mut mask: u64, top: *const V, row: u32, sub: u32) -> Key {
        let mut key = Key([0; 14]);
        let mut i = 0;
        while mask != 0 {
            // SAFETY: the caller's frame has these cells.
            key.0[i] = unsafe { *top.add(mask.trailing_zeros() as usize) };
            i += 1;
            mask &= mask - 1;
        }
        key.0[12] = row;
        key.0[13] = sub;
        key
    }

    #[inline(always)]
    pub(super) fn loose_at(&self, key: &Key) -> *mut Loose {
        // SAFETY: inside the cache.
        unsafe { self.loose.add(key.place()) }
    }

    /// What a row that is no function and reads variables is worth in this
    /// frame. Most often the cache knows. If it does not, the entry gets its
    /// key at once, and nothing has to be kept.
    #[inline(always)]
    fn cached_value(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        let mask = m & READS;
        if m & BVAR_MASK_OVERFLOW != 0 || mask.count_ones() > KEY_VALUES {
            return self.cached_value_far(row, m, top, cx);
        }
        let sub = if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 };
        let first = self.first_copy(row);
        // SAFETY: the frame has a cell for every variable the row reads.
        let key = unsafe { Self::key_of(u64::from(mask), top, first, sub) };
        let e = self.loose_at(&key);
        // SAFETY: inside the cache.
        unsafe {
            if (*e).is(&key) {
                if (*e).val != 0 {
                    count!(self, EvalLooseHit);
                    return Ok(self.known((*e).val));
                }
            } else {
                (*e).take(&key);
            }
        }
        count!(self, EvalLooseMiss);
        self.value_miss(row, top, cx, e)
    }

    /// The same for rows whose variables are far, or many, or none: a row
    /// under very many binders may not show that it is closed.
    #[inline(never)]
    fn cached_value_far(&mut self, row: u32, m: u32, top: *const V, cx: u64) -> R<V> {
        count!(self, EvalFar);
        let sub = if m & UNIV_PARAM_BIT != 0 { cx as u32 } else { 0 };
        let mask = self.reads(row);
        if mask == 0 {
            return self.eval_closed(row, sub);
        }
        if mask & FAR != 0 || mask.count_ones() > KEY_VALUES {
            // A chain of applications can read longer and longer runs of the
            // frame: to keep each of them would take quadratic space.
            if !self.seen_wide(row, true) {
                return self.eval_miss(row, top, cx);
            }
            let r = self.mk_closure(T_RUN, row, m, top, cx)?;
            let had = self.at(r).m0;
            if had != 0 {
                return Ok(self.known(had));
            }
            let before = self.left_out;
            let v = self.eval_miss(row, top, cx)?;
            let v = self.keep(r, v)?;
            self.at_mut(r).m0 = v | if self.left_out != before { PART } else { 0 };
            return Ok(v);
        }
        let first = self.first_copy(row);
        // SAFETY: the frame has a cell for every variable the row reads.
        let key = unsafe { Self::key_of(mask, top, first, sub) };
        let e = self.loose_at(&key);
        // SAFETY: inside the cache.
        unsafe {
            if (*e).is(&key) {
                if (*e).val != 0 {
                    return Ok(self.known((*e).val));
                }
            } else {
                (*e).take(&key);
            }
        }
        self.value_miss(row, top, cx, e)
    }

    /// An open row whose value is not known is nearly always an
    /// application. Its entry has the key already. What is evaluated on the
    /// way may take the entry for itself, and then has put a value there:
    /// evaluation asks for no types.
    #[inline(never)]
    fn value_miss(&mut self, row: u32, top: *const V, cx: u64, e: *mut Loose) -> R<V> {
        let before = self.left_out;
        let v = if self.word(row) >> 62 == 0 {
            self.deep()?;
            self.steps += 1;
            self.eval_app(row, top, cx)?
        } else {
            self.eval_miss(row, top, cx)?
        };
        // SAFETY: inside the cache.
        unsafe {
            if (*e).val == 0 {
                (*e).val = v | if self.left_out != before { PART } else { 0 };
            }
        }
        Ok(v)
    }

    #[inline(never)]
    pub(super) fn eval_miss(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        count!(self, EvalMiss);
        self.deep()?;
        self.steps += 1;
        let w = self.word(row);
        match w >> 62 {
            0 => return self.eval_app(row, top, cx),
            1 => return self.mk_closure(T_LAM, row, self.meta(row), top, cx),
            2 => return self.mk_closure(T_PI, row, self.meta(row), top, cx),
            _ => {}
        }
        match self.node(row) {
            Node::Sort(u) => {
                let u = self.lvl(u, cx as u32)?;
                self.mk_sort(u)
            }
            Node::Const(n, ls) => {
                let ls = self.lvl_list(ls, cx as u32)?;
                self.mk_const(n.raw(), ls.raw())
            }
            Node::Let(..) => self.eval_let(row, top, cx),
            Node::Proj(s, i, e) => {
                let x = self.value(e.raw(), top, cx)?;
                self.mk_proj(s.raw(), i, x)
            }
            Node::Nat(n) => self.mk_nat(n),
            Node::String(s) => self.intern1(T_STR, s.raw(), 0, 0),
            Node::ByteArray(b) => self.intern1(T_BYTES, b.raw(), 0, 0),
            Node::Bvar(i) => {
                if i as u64 >= cx >> 32 {
                    fail!(self, "loose bound variable");
                }
                // SAFETY: the frame has the cell.
                Ok(unsafe { *top.add(i) })
            }
            Node::App(..) => self.eval_app_long(row, top, cx),
            Node::Lam(..) => self.mk_closure(T_LAM, row, self.meta(row), top, cx),
            Node::Pi(..) => self.mk_closure(T_PI, row, self.meta(row), top, cx),
            Node::Local(_) | Node::ErasedProof => fail!(self, "unexpected row"),
        }
    }

    #[inline(always)]
    fn eval_app(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        // As the record has them: the head, which is found last, then the
        // arguments from the back.
        let mut buf = [0u64; 12];
        let p: *mut u32 = buf.as_mut_ptr().cast();
        let mut n = 0u32;
        let mut newest = 0;
        let mut f = row;
        let mut w = self.word(f);
        loop {
            let (g, a) = pair(w);
            let x = self.eval(a, top, cx)?;
            // SAFETY: at most `APP_INLINE` arguments behind the head.
            unsafe { *p.add(1 + n as usize) = x };
            newest = newest.max(x);
            n += 1;
            f = g;
            w = self.word(f);
            if w >> 62 != 0 {
                break;
            }
            if n >= APP_INLINE {
                return self.eval_app_long(row, top, cx);
            }
        }
        let h = self.eval(f, top, cx)?;
        let hw = self.at(h).w;
        if hw & 15 == T_APP || hw & 15 == T_LAM {
            // SAFETY: the arguments lie behind the head's cell.
            return self.mk_app(h, unsafe { p.add(1) }, n);
        }
        // SAFETY: the head's cell.
        unsafe { *p = h };
        newest = newest.max(h);
        self.intern(T_APP | (hw & F_HEAD) | n << SUB_SHIFT, buf.as_ptr(), (n + 2) / 2, newest)
    }

    #[inline(never)]
    fn eval_app_long(&mut self, row: u32, top: *const V, cx: u64) -> R<V> {
        let mut n = 0u32;
        let mut f = row;
        loop {
            let w = self.word(f);
            if w >> 62 != 0 {
                break;
            }
            n += 1;
            f = pair(w).0;
        }
        if n == 0 {
            // An application too large for a word.
            fail!(self, "unexpected row");
        }
        self.need_cells(u64::from(n))?;
        let save = self.fsp;
        // SAFETY: `need_cells` found the room.
        let args = unsafe { self.fsp.sub(n as usize) };
        self.fsp = args;
        let r = (|| {
            let mut r = row;
            let mut i = 0;
            while r != f {
                let (g, a) = pair(self.word(r));
                let x = self.value(a, top, cx)?;
                // SAFETY: one of the `n` cells.
                unsafe { *args.add(i) = x };
                i += 1;
                r = g;
            }
            let h = self.value(f, top, cx)?;
            self.mk_app(h, args, n)
        })();
        self.fsp = save;
        r
    }

    #[inline(never)]
    fn eval_let(&mut self, mut row: u32, top: *const V, mut cx: u64) -> R<V> {
        self.left_out += 1;
        let mut depth = 0u32;
        let mut r = row;
        while let Node::Let(_, _, body) = self.node(r) {
            depth += 1;
            r = body.raw();
        }
        let save = self.fsp;
        let mut t = self.grow_frame(top, cx, depth)?;
        let r = (|| {
            while let Node::Let(_, val, body) = self.node(row) {
                let x = if self.reads0(body.raw()) { self.value(val.raw(), t, cx)? } else { PH };
                // SAFETY: `grow_frame` left room for one cell per `let`.
                unsafe {
                    t = t.sub(1);
                    *t = x;
                }
                cx += CELL;
                row = body.raw();
            }
            self.value(row, t, cx)
        })();
        self.fsp = save;
        r
    }

    /// The type, value or rule of a declaration.
    pub(super) fn eval_decl(&mut self, row: u32, sub: u32) -> R<V> {
        self.need_closed(row)?;
        self.value(row, std::ptr::null(), u64::from(sub))
    }

    /// Pass `n` arguments, last first, to the functions that a declaration's
    /// row is, one inside the other, for as many as there are; with the
    /// result goes how many were used.
    #[inline(never)]
    pub(super) fn eval_call(&mut self, mut row: u32, sub: u32, args: *const V, n: u32) -> R<(V, u32)> {
        count!(self, EvalCall);
        self.need_closed(row)?;
        let mut k = 0;
        while k < n {
            let w = self.word(row);
            if w >> 62 != 1 {
                break;
            }
            row = pair(w).1;
            k += 1;
        }
        // The arguments lie as a frame does.
        // SAFETY: the last `k` of the `n` arguments.
        let v = self.eval(row, unsafe { args.add((n - k) as usize) }, u64::from(k) << 32 | u64::from(sub))?;
        Ok((v, k))
    }

    /// The body with the arguments in place, for as many as `f` takes; the
    /// arguments are last first.
    #[inline(never)]
    pub(super) fn apply(&mut self, f: V, args: *const V, n: u32) -> R<V> {
        count!(self, Apply);
        self.tick()?;
        self.deep()?;
        self.left_out += 1;
        let lam = self.at(f).a;
        let mut row = lam;
        let mut k = 0;
        loop {
            row = pair(self.word(row)).1;
            k += 1;
            if k >= n || self.word(row) >> 62 != 1 {
                break;
            }
        }
        let save = self.fsp;
        let r = (|| {
            let (mut top, mut cx): (*const V, u64);
            if self.closed_row(lam) {
                // SAFETY: the last `k` of the `n` arguments.
                top = unsafe { args.add((n - k) as usize) };
                cx = u64::from(k) << 32 | u64::from(self.at(f).w >> SUB_SHIFT);
            } else {
                let (t, c) = self.open_frame(f, k)?;
                // SAFETY: `open_frame` left room for `k` cells.
                unsafe {
                    let t = t.sub(k as usize);
                    std::ptr::copy_nonoverlapping(args.add((n - k) as usize), t, k as usize);
                    top = t;
                }
                cx = c + u64::from(k) * CELL;
            }
            // Go on in this frame while the body is a function with its
            // argument: to close over all of the frame at each such step
            // would be quadratic.
            loop {
                let w = self.word(row);
                if w >> 62 != 0 {
                    break;
                }
                let (g, a) = pair(w);
                let wg = self.word(g);
                if wg >> 62 != 1 {
                    break;
                }
                self.tick()?;
                let body = pair(wg).1;
                let x = if self.reads0(body) { self.value(a, top, cx)? } else { PH };
                let t = self.grow_frame(top, cx, 1)?;
                // SAFETY: `grow_frame` left room for the cell.
                unsafe {
                    let t = t.sub(1);
                    *t = x;
                    top = t;
                }
                cx += CELL;
                row = body;
            }
            self.eval(row, top, cx)
        })();
        self.fsp = save;
        self.mk_app(r?, args, n - k)
    }
}
