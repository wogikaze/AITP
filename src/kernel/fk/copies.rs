//! First copies: one row for all that differ only in which variables they
//! read.
//!
//! `f #0 #2` and `f #1 #5` are the same function of two values, taken in
//! the order of the variables. So is every pair of rows of one shape whose
//! parts are such pairs and read their variables in the same order. Such
//! rows are copies of each other, and one of them stands for all: it is the
//! row in the key of the caches and in a closure, so that what was found for
//! one copy under some values is found again for another.
//!
//! Which row stands for a row is worked out when it is first asked, from
//! what stands for its parts. That two rows are copies is always seen by
//! comparing them, never taken from a hash; and a row that is not found to
//! be a copy stands for itself, which is always right. The words are shared
//! by all threads and may be forgotten at any time (`arena::copies`).

use super::{Fk, count, eval::pair};
use crate::arena::{
    copies::{COPY, DONE, REST},
    expr::Node,
    interner::{BVAR_MASK_OVERFLOW, IS_BVAR_BIT},
};
use std::sync::atomic::Ordering::Relaxed;

/// What stands for a part that is a variable.
const VAR: u32 = 0;
/// A link holds this much about what the row it names is made of.
const MARK_BITS: u32 = 6;
/// A link reaches this far, both ways.
const MIDDLE: u32 = 1 << (30 - MARK_BITS - 1);
/// A row that is dropped from memory with its proof stands only for rows
/// this near: those are in memory as long as it is.
const NEAR: u32 = 1 << 18;

const APP: u32 = 0;
const PROJ: u32 = 3;

/// What a row is made of, as far as its copies have it in common.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Parts {
    /// An application, a function, a function type, or a projection.
    kind: u32,
    /// What stands for the parts.
    ca: u32,
    cb: u32,
    /// A binder's variable is read.
    inner: u32,
    /// Which of the row's variables each part reads, the variables counted
    /// without gaps.
    px: u32,
    py: u32,
    /// A projection's structure and field.
    of: u64,
}

impl Parts {
    #[inline(always)]
    fn hash(&self) -> u64 {
        let a = (u64::from(self.ca) << 32 | u64::from(self.cb)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let b = (u64::from(self.px) << 32 | u64::from(self.py))
            ^ self.of.rotate_left(23)
            ^ u64::from(self.kind | self.inner << 2) << 59;
        let h = (a ^ (a >> 29) ^ b).wrapping_mul(0xD6E8_FEB8_6659_FD93);
        (h ^ (h >> 31)).wrapping_mul(0xC2B2_AE3D_27D4_EB4F)
    }
}

/// The bits of `x` at the places of `u`'s bits, without the gaps.
#[inline(always)]
fn squeeze(x: u32, u: u32) -> u32 {
    if x == u {
        return (1u32 << u.count_ones()) - 1;
    }
    if x == 0 {
        return 0;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
    // SAFETY: the processor this was built for has the instruction.
    unsafe {
        core::arch::x86_64::_pext_u32(x, u)
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    {
        let (mut out, mut bit, mut m) = (0, 1, u);
        while m != 0 {
            let low = m & m.wrapping_neg();
            if x & low != 0 {
                out |= bit;
            }
            bit <<= 1;
            m ^= low;
        }
        out
    }
}

impl Fk {
    #[inline(always)]
    fn copy_word(&self, row: u32) -> u32 {
        debug_assert!(row != 0 && row <= self.ncopy);
        // SAFETY: the slab has a word for each of the first `ncopy` rows.
        unsafe { (*self.reps.add(row as usize - 1)).load(Relaxed) }
    }

    /// Say what a row is. Threads may say so at the same time, and a word
    /// may be forgotten in between: each says something that is right, and
    /// the last stays.
    #[inline(always)]
    fn set_copy_word(&self, row: u32, word: u32) {
        // SAFETY: as in `copy_word`.
        unsafe { (*self.reps.add(row as usize - 1)).store(word, Relaxed) }
    }

    /// The row that stands for `row` and its copies.
    #[inline(always)]
    pub(super) fn first_copy(&mut self, row: u32) -> u32 {
        if row > self.ncopy {
            return row;
        }
        let w = self.copy_word(row);
        if w & DONE != 0 {
            return if w & COPY != 0 { w & REST } else { row };
        }
        self.find_copy(row)
    }

    /// The same for a row that nobody has asked about, or that was
    /// forgotten: its parts first, as deep as they go.
    #[inline(never)]
    fn find_copy(&mut self, row: u32) -> u32 {
        let base = self.copy_stk.len();
        self.copy_stk.push(row);
        let mut first = row;
        while self.copy_stk.len() > base {
            let r = *self.copy_stk.last().unwrap();
            let had = self.copy_word(r);
            if had & DONE != 0 {
                first = if had & COPY != 0 { had & REST } else { r };
                self.copy_stk.pop();
                continue;
            }
            let w = self.word(r);
            let (parts, n): ([u32; 2], usize) = if w >> 62 != 3 {
                let (a, b) = pair(w);
                ([a, b], 2)
            } else if crate::arena::packed::is_wide(w) {
                match self.node(r) {
                    Node::Proj(_, _, e) => ([e.raw(), 0], 1),
                    _ => ([0; 2], 0),
                }
            } else {
                ([0; 2], 0)
            };
            let mut waits = false;
            for &p in &parts[..n] {
                if p != 0
                    && p <= self.ncopy
                    && self.meta(p) & IS_BVAR_BIT == 0
                    && self.copy_word(p) & DONE == 0
                {
                    self.copy_stk.push(p);
                    waits = true;
                }
            }
            if waits {
                continue;
            }
            if n == 0 {
                count!(self, CopyLeaf);
            } else {
                if self.meta(r) & super::READS_ANY == 0 {
                    count!(self, CopyClosed);
                }
                if r <= self.kept {
                    count!(self, CopyKept);
                }
            }
            first = if n == 0 { r } else { self.settle(r, w) };
            self.set_copy_word(r, if first == r { DONE } else { DONE | COPY | first });
            self.copy_stk.pop();
        }
        // The last one settled is `row`, which was pushed first.
        first
    }

    /// What stands for a part whose row is known.
    #[inline(always)]
    fn part(&self, row: u32, meta: u32) -> Option<u32> {
        if meta & IS_BVAR_BIT != 0 {
            return Some(VAR);
        }
        if row == 0 || row > self.ncopy {
            return None;
        }
        let w = self.copy_word(row);
        if w & DONE == 0 {
            return None;
        }
        Some(if w & COPY != 0 { w & REST } else { row })
    }

    /// What `row` with word `w` is made of; none if it can have no copies
    /// here: a part reads variables that its mask does not show, or it is
    /// not known what stands for a part.
    #[inline(always)]
    fn parts_of(&self, row: u32, w: u64) -> Option<Parts> {
        if w >> 62 == 3 {
            let Node::Proj(s, i, e) = self.node(row) else { return None };
            let me = self.meta(e.raw());
            if me & BVAR_MASK_OVERFLOW != 0 {
                return None;
            }
            let ca = self.part(e.raw(), me)?;
            let all = (1u32 << (me & super::READS).count_ones()) - 1;
            return Some(Parts {
                kind: PROJ,
                ca,
                cb: VAR,
                inner: 0,
                px: all,
                py: 0,
                of: u64::from(s.raw()) << 32 | (i as u64 & 0xFFFF_FFFF),
            });
        }
        let kind = (w >> 62) as u32;
        let (a, b) = pair(w);
        if a == 0 || b == 0 {
            return None;
        }
        let (ma, mb) = (self.meta(a), self.meta(b));
        if (ma | mb) & BVAR_MASK_OVERFLOW != 0 {
            return None;
        }
        let (x, mut y) = (ma & super::READS, mb & super::READS);
        let mut inner = 0;
        if kind != APP {
            inner = y & 1;
            y >>= 1;
        }
        let u = x | y;
        Some(Parts {
            kind,
            ca: self.part(a, ma)?,
            cb: self.part(b, mb)?,
            inner,
            px: squeeze(x, u),
            py: squeeze(y, u),
            of: 0,
        })
    }

    /// May `q` stand for `r`? Not if it can leave memory while `r` is in use.
    #[inline(always)]
    fn may_stand(&self, q: u32, r: u32) -> bool {
        q != 0 && q <= self.ncopy && (q <= self.kept || (r > self.kept && r.abs_diff(q) <= NEAR))
    }

    /// Is row `q` made of the same as the row with word `w` and parts `p`?
    #[inline(always)]
    fn same_parts(&mut self, q: u32, p: &Parts, w: u64) -> bool {
        count!(self, CopyCheck);
        let wq = self.word(q);
        // The same parts under other names.
        if wq == w && w >> 62 != 3 {
            return true;
        }
        let kind = if wq >> 62 != 3 {
            (wq >> 62) as u32
        } else if crate::arena::packed::is_wide(wq) {
            PROJ
        } else {
            return false;
        };
        kind == p.kind && self.parts_of(q, wq) == Some(*p)
    }

    /// What stands for a row that was found to be made of the same, if it
    /// may stand for `r`.
    #[inline(always)]
    fn standing(&self, q: u32, r: u32) -> Option<u32> {
        let w = self.copy_word(q);
        let first = if w & (DONE | COPY) == DONE | COPY { w & REST } else { q };
        self.may_stand(first, r).then_some(first)
    }

    /// The first copy of row `r`, whose parts are known; `r` if none is
    /// found, and then later copies find `r`.
    fn settle(&mut self, r: u32, w: u64) -> u32 {
        let Some(p) = self.parts_of(r, w) else {
            count!(self, CopyNone);
            return r;
        };
        let p = &p;
        let h = p.hash();
        let mark = (h >> 32) as u32 & ((1 << MARK_BITS) - 1);
        // The newest of what stands for the parts: a row that is no copy
        // has room for a link to one row made of it.
        let hang = p.ca.max(p.cb);
        if hang != VAR {
            let cur = self.copy_word(hang);
            if cur & (DONE | COPY) == DONE {
                let far = r.wrapping_sub(hang).wrapping_add(MIDDLE);
                let mine = if far.wrapping_sub(1) < 2 * MIDDLE - 1 { far << MARK_BITS | mark } else { 0 };
                let link = cur & REST;
                if link == 0 {
                    if mine != 0 {
                        count!(self, CopyLinkNew);
                        self.set_copy_word(hang, DONE | mine);
                        return r;
                    }
                } else {
                    let q = hang.wrapping_sub(MIDDLE).wrapping_add(link >> MARK_BITS);
                    if q == r {
                        return r;
                    }
                    if !self.may_stand(q, r) {
                        // The row it names is of no use here: take its place.
                        if mine != 0 {
                            count!(self, CopyLinkGone);
                            self.set_copy_word(hang, DONE | mine);
                            return r;
                        }
                    } else if (link ^ mark) & ((1 << MARK_BITS) - 1) == 0 && self.same_parts(q, p, w) {
                        if let Some(first) = self.standing(q, r) {
                            count!(self, CopyLinkHit);
                            return first;
                        }
                    } else {
                        count!(self, CopyLinkOther);
                    }
                }
            }
        } else {
            count!(self, CopyVars);
        }
        // All others are found by a table that keeps the newest.
        // SAFETY: the slab lives as long as the arena, which outlives this
        // call.
        let place = unsafe { (*self.slab).place(h) };
        let e = place.load(Relaxed);
        let tag = h as u32 | 1;
        let q = e as u32;
        if (e >> 32) as u32 == tag && q != r && self.may_stand(q, r) && self.same_parts(q, p, w) {
            if let Some(first) = self.standing(q, r) {
                count!(self, CopyTableHit);
                return first;
            }
        }
        count!(self, CopyTableNew);
        place.store(u64::from(tag) << 32 | u64::from(r), Relaxed);
        r
    }
}
