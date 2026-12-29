//! A first attempt at checking a definition or theorem on hash-consed
//! values, as `leck-kernel` (Apache-2.0) does.
//!
//! Every value is interned in a per-worker heap, and carries a memo of its
//! type, its weak-head forms and its delta step. Environments are interned
//! too, so evaluating the same expression in the same environment gives the
//! same value, whichever declaration asks. The heap survives from one
//! declaration to the next until it grows too large, so the facts it holds
//! (types, normal forms, equalities) are shared by consecutive declarations.
//!
//! It alone decides safe declarations: whenever it cannot establish that a
//! declaration is well typed, it stops (`Stop`) and the declaration is
//! rejected. So it must be sound, and complete on well-typed declarations.

use super::{
    FLAG_HAS_VALUE, FLAG_INDUCTIVE, FLAG_NEVER_PROP, FLAG_PARTIAL, FLAG_QUOTIENT, FLAG_RECURSOR,
    FLAG_UNSAFE, Kernel, PROOF_CLASS_NON_PROOF_ALWAYS, PROOF_CLASS_PROOF_ALWAYS,
};
use crate::arena::{
    expr::{ExprId, Node},
    level::{LevelNode, Levels, Univ},
    lit::{ByteArrayLit, NatLit, StrLit},
    name::{Name, Params, RESERVED},
};
use crate::error::Error;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[cfg(not(feature = "attribution"))]
use crate::hash::HashMap;
#[cfg(feature = "attribution")]
mod observed_map;
#[cfg(feature = "attribution")]
use observed_map::Map as HashMap;
#[cfg(feature = "attribution")]
mod observe;
#[cfg(feature = "attribution")]
use crate::attribution as attr;

macro_rules! observe {
    ($($body:tt)*) => {
        #[cfg(feature = "attribution")]
        { $($body)* }
    };
}

// Both profiling modes use the same event names. Release builds expand
// these hooks to an empty block and never evaluate their arguments.
macro_rules! hc_count {
    ($counter:expr) => {{
        #[cfg(any(feature = "attribution", feature = "profile"))]
        {
            use crate::profiler::Counter;
            let counter: Counter = $counter;
            #[cfg(feature = "attribution")]
            attr::count(crate::profiler::COUNTER_LABELS[counter as usize]);
            #[cfg(feature = "profile")]
            crate::profiler::count(counter, 1);
        }
    }};
}

macro_rules! lookup {
    ($label:literal, $hit:ident, $miss:ident, $map:expr, $key:expr) => {{
        #[cfg(not(feature = "attribution"))]
        let result = $map.get($key);
        #[cfg(feature = "attribution")]
        let result = $map.get($key, concat!($label, ".key_comparisons"),
                              concat!($label, ".estimated_probe_groups"));
        hc_count!(if result.is_some() { Counter::$hit } else { Counter::$miss });
        result
    }};
}

mod eq;
mod derive;
mod table;
mod heap;
use heap::Heap;
use table::Table;
mod infer;
mod quote;
mod reduce;
pub(super) mod fp;

/// Giving up: the declaration is rejected.
#[derive(Debug)]
pub(super) struct Stop;

type R<T> = Result<T, Stop>;

macro_rules! stop {
    () => {
        return Err(Stop)
    };
}
pub(super) use stop;

/// A value: an index into the heap. Zero is never a value (it marks an
/// absent memo entry).
type V = u32;
/// An environment: an index into the heap's environment rows.
type Env = u32;

/// The tag of a local identifier that is unique in the heap, and of a
/// binder scope that abstracts a value over such a local.
const ABS: u32 = 1 << 31;
/// A closed value put in the environment slots a body never reads.
const PLACEHOLDER: V = 1;

/// Steps after which a declaration is rejected (in effect, none).
const STEP_LIMIT: u64 = u64::MAX / 2;
/// Recursion depth after which a declaration is rejected (profiling builds).
#[cfg(any(feature = "profile", feature = "attribution"))]
const DEPTH_LIMIT: u32 = 2_000_000;

/// A binder body: either a source expression with its environment
/// (`Scope(expr, env)`), or a value abstracted over a unique local
/// (`Scope(ABS | local, body)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Scope(u32, u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Val {
    Sort(Univ),
    Local(u32, V),
    Const(Name, Levels),
    /// Head, first argument in `args`, number of arguments.
    App(V, u32, u32),
    Pi(V, Scope),
    Lam(V, Scope),
    Let(V, V, V),
    Proj(Name, u32, V),
    Nat(NatLit),
    Str(StrLit),
    ByteArray(ByteArrayLit),
}
use Val::*;

/// What the heap remembers of a value (12 bytes; `top` is always 0 for Tier 0
/// and stored in `Heap::top1` for Tier 1 only).
#[derive(Clone, Copy, Default)]
pub(super) struct Memo {
    /// The type; with `ABS` set, a type computed for conversion only, which
    /// never stands for a check.
    pub(super) ty: V,
    /// With `SIDE` set, the value also has a weak head normal form in
    /// `Heap::wh0` / `Heap::wh1`.
    pub(super) core: V,
    /// Memoized delta step.
    pub(super) delta: V,
}

const _: () = assert!(std::mem::size_of::<Memo>() == 12);

/// Co-located 32-byte value cell (`Val` 16 B + `Memo` 12 B + union-find parent
/// 4 B): two cells fit in one 64-byte cache line.
#[repr(C, align(32))]
#[derive(Clone, Copy)]
pub(super) struct Cell {
    pub(super) val: Val,
    pub(super) memo: Memo,
    pub(super) uf: V,
}

const _: () = assert!(std::mem::size_of::<Cell>() == 32);

/// The bit of `Memo::core` and `Memo::delta` that marks an entry in a side
/// table: values are below `ABS`, so it is free.
const SIDE: u32 = ABS;

/// Compact 20-byte environment row with 1-, 2-, and 4-step ancestor jumps
/// (`top` is always 0 for Tier 0 and stored in `Heap::env_top1` for Tier 1):
/// - `slot_sub`: `slot (26 bits) | sub_lo (6 bits)`
/// - `parent_sub`: `parent (25 bits) | sub_hi (7 bits)`
/// - `anc1`: 2nd ancestor (`parent.parent()`)
/// - `anc3`: 4th ancestor (`anc1.anc1`)
/// - `pad`: child row whose slot is `PLACEHOLDER` (0 if none yet)
#[derive(Clone, Copy)]
struct Binding {
    slot_sub: u32,
    parent_sub: u32,
    anc1: Env,
    anc3_sub: u32,
    pad: Env,
}

const _: () = assert!(std::mem::size_of::<Binding>() == 20);

impl Binding {
    const SLOT_MASK: u32 = (1 << 28) - 1;
    const PARENT_MASK: u32 = (1 << 27) - 1;
    /// Substitutions from this number on are looked up at the root row
    /// (`Heap::wide_sub`), and rows below it only say so.
    pub(super) const WIDE_SUB: u32 = (1 << 13) - 1;

    #[inline(always)]
    fn new(slot: V, parent: Env, anc1: Env, anc3: Env, sub: u32) -> Self {
        debug_assert!(slot <= Self::SLOT_MASK);
        debug_assert!(parent <= Self::PARENT_MASK);
        debug_assert!(anc3 <= Self::PARENT_MASK);
        debug_assert!(sub <= Self::WIDE_SUB);
        Self {
            slot_sub: slot | ((sub & 0xF) << 28),
            parent_sub: parent | (((sub >> 4) & 0x1F) << 27),
            anc1,
            anc3_sub: anc3 | ((sub >> 9) << 27),
            pad: 0,
        }
    }

    #[inline(always)]
    fn slot(self) -> V {
        self.slot_sub & Self::SLOT_MASK
    }

    #[inline(always)]
    fn parent(self) -> Env {
        self.parent_sub & Self::PARENT_MASK
    }

    #[inline(always)]
    fn anc3(self) -> Env {
        self.anc3_sub & Self::PARENT_MASK
    }

    /// The number of the row's substitution, or `WIDE_SUB` if it is not below.
    #[inline(always)]
    fn sub_tag(self) -> u32 {
        (self.slot_sub >> 28)
            | (((self.parent_sub >> 27) & 0x1F) << 4)
            | ((self.anc3_sub >> 27) << 9)
    }

    #[inline(always)]
    fn matches(self, slot: V, parent: Env) -> bool {
        let pair = u64::from(self.slot_sub) | (u64::from(self.parent_sub) << 32);
        let want = u64::from(slot) | (u64::from(parent) << 32);
        (pair & 0x07FF_FFFF_0FFF_FFFF) == want
    }
}

/// Arguments kept on the stack when there are few.
struct Args {
    inline: [V; 16],
    len: usize,
    heap: Vec<V>,
}

impl Args {
    fn new() -> Self {
        Self {
            inline: [0; 16],
            len: 0,
            heap: Vec::new(),
        }
    }
    fn from_slice(xs: &[V]) -> Self {
        let mut a = Self::new();
        if xs.len() <= 16 {
            a.inline[..xs.len()].copy_from_slice(xs);
        } else {
            a.heap.extend_from_slice(xs);
        }
        a.len = xs.len();
        a
    }
    fn push(&mut self, x: V) {
        if self.len < 16 {
            self.inline[self.len] = x;
        } else {
            if self.len == 16 {
                self.heap.extend_from_slice(&self.inline);
            }
            self.heap.push(x);
        }
        self.len += 1;
    }
    fn as_slice(&self) -> &[V] {
        if self.len <= 16 {
            &self.inline[..self.len]
        } else {
            &self.heap
        }
    }
    fn as_mut_slice(&mut self) -> &mut [V] {
        if self.len <= 16 {
            &mut self.inline[..self.len]
        } else {
            &mut self.heap
        }
    }
}

// ---------------------------------------------------------------------------
// Free locals: a conservative set of local identifiers (`leck-kernel`'s
// `locals`). Small sets record identifiers 0..31; above that, a tagged
// maximum stands for every identifier up to it.

/// Closed numbers given to the fast evaluator, and those it computed.
pub(super) static NAT_COMPUTATIONS: AtomicU64 = AtomicU64::new(0);
pub(super) static NAT_COMPUTED: AtomicU64 = AtomicU64::new(0);

/// Constructor field sorts left to the substitution kernel (diagnostics).
pub(super) static FIELD_SORTS_SKIPPED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// See `Hc::computations`.
const COMPUTATIONS: u32 = 2;

#[inline(always)]
fn merge(a: u32, b: u32) -> u32 {
    let both = a | b;
    if both >= ABS { a.max(b) } else { both }
}

#[inline(always)]
fn mark(i: u32) -> u32 {
    if i & ABS != 0 {
        return 1 << (i & 15);
    }
    if i < 31 { 1 << i } else { ABS + (i - 31) }
}

#[inline]
fn absent(m: u32, i: u32) -> bool {
    if m >= ABS {
        return i < ABS && i > m - ABS + 31;
    }
    mark(i) & m == 0
}

/// An identifier not in `used`, starting from a hint.
#[inline]
fn fresh(used: u32, domain: u32) -> u32 {
    if used >= ABS - 1 {
        used - (ABS - 1) + 31
    } else {
        let off = domain & 31;
        (off + (used | ABS).rotate_right(off).trailing_ones()) & 31
    }
}

// ---------------------------------------------------------------------------
// Hash tables

#[inline(always)]
fn fold(x: u32, y: u32) -> u32 {
    x.wrapping_mul(0x9e37_79b1).rotate_left(11) ^ y
}

#[inline(always)]
fn mix(x: u32, y: u32) -> u32 {
    fold(x, y).wrapping_mul(0x85eb_ca6b)
}

fn fingerprint(t: Val) -> u32 {
    let (x, y) = match t {
        App(..) => unreachable!(),
        Pi(d, s) => (fold(d, s.0) ^ 0x172d_7111, s.1),
        Lam(d, s) => (fold(d, s.0) ^ 0x537a_dc47, s.1),
        Let(d, x, b) => (fold(d, x) ^ 0xed4e_7789, b),
        Proj(n, i, x) => (fold(n.raw(), i) ^ 0xfb77_836d, x),
        Const(n, l) => (n.raw() ^ 0x615b_e7ab, l.raw()),
        Local(i, t) => (i ^ 0x3972_5e09, t),
        Nat(n) => ((n.raw() >> 32) as u32 ^ 0x1423_3e5d, n.raw() as u32),
        Str(s) => (3, s.raw()),
        ByteArray(b) => (5, b.raw()),
        Sort(u) => (4, u.raw()),
    };
    mix(x, y)
}

/// Hash an application `(f, xs)` and test whether any of `{f} ∪ xs` is Tier 1.
/// Uses hardware SSE4.2 CRC32C (2 arguments per instruction) when available.
#[cfg(all(target_arch = "x86_64", target_feature = "sse4.2"))]
#[inline(always)]
pub(super) fn app_hash_t1(f: V, xs: &[V]) -> (u32, bool) {
    use std::arch::x86_64::{_mm_crc32_u32, _mm_crc32_u64};
    let len = xs.len();
    let mut p = xs.as_ptr();
    // A CRC step sees only `state ^ data`: starting from a bare `f` gives
    // `f a` the hash of every `g b` with `f ^ a == g ^ b`, which consecutive
    // ids hit all the time.
    let mut h = u64::from(f.wrapping_mul(0x9e37_79b1));
    let mut any_t1 = u64::from(f);
    unsafe {
        if len >= 2 {
            let end2 = p.add(len & !1);
            loop {
                let pair = (p as *const u64).read_unaligned();
                h = _mm_crc32_u64(h, pair);
                any_t1 |= pair;
                p = p.add(2);
                if p == end2 {
                    break;
                }
            }
        }
        if (len & 1) != 0 {
            let last = *p;
            h = u64::from(_mm_crc32_u32(h as u32, last));
            any_t1 |= u64::from(last);
        }
        let h = _mm_crc32_u32(h as u32, len as u32).wrapping_mul(0x85eb_ca6b);
        let t1_mask = (u64::from(heap::TIER1_VAL) << 32) | u64::from(heap::TIER1_VAL);
        (h, (any_t1 & t1_mask) != 0)
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.2")))]
#[inline(always)]
pub(super) fn app_hash_t1(f: V, xs: &[V]) -> (u32, bool) {
    let mut hash = f;
    let mut any_t1 = f;
    for &x in xs {
        hash = fold(hash, x);
        any_t1 |= x;
    }
    (mix(hash, xs.len() as u32), (any_t1 & heap::TIER1_VAL) != 0)
}

#[inline(always)]
fn row_hash(slot: V, parent: Env) -> u32 {
    let key = u64::from(slot) | (u64::from(parent) << 32);
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

/// Fixed-size direct-mapped cache for `(raw_id, sub) -> raw_id` (up to 128 KiB,
/// sized to the heap and allocated lazily on first write). Keeps
/// universe-substitution memos bounded instead of growing multi-MB hash tables
/// per worker.
struct SubCache {
    slots: Table<(u64, u32)>,
    shift: u32,
    writes: usize,
    #[cfg(feature = "attribution")]
    used: usize,
}

impl SubCache {
    fn new(bits: u32) -> Self {
        Self {
            slots: Table::default(),
            shift: 64 - bits,
            writes: 0,
            #[cfg(feature = "attribution")]
            used: 0,
        }
    }

    #[inline(always)]
    fn pack_key(a: u32, sub: u32) -> u64 {
        debug_assert!(sub < 1 << 31);
        (u64::from(a) << 31) | u64::from(sub) | (1u64 << 63)
    }

    #[inline(always)]
    fn get(&self, a: u32, sub: u32) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let key = Self::pack_key(a, sub);
        let p = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        // SAFETY: `p < 1 << (64 - shift) == self.slots.len()`.
        let &(k, v) = unsafe { self.slots.get_unchecked(p) };
        (k == key).then_some(v)
    }

    #[inline]
    fn put(&mut self, a: u32, sub: u32, v: u32) {
        if self.slots.is_empty() {
            let cap = 1usize << (64 - self.shift);
            self.slots = Table::zeroed(cap);
        }
        let key = Self::pack_key(a, sub);
        let p = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        self.writes += 1;
        #[cfg(feature = "attribution")]
        {
            self.used += usize::from(self.slots[p].0 == 0);
        }
        // SAFETY: `p < 1 << (64 - shift) == self.slots.len()`.
        unsafe { *self.slots.get_unchecked_mut(p) = (key, v) };
    }

    fn clear(&mut self) {
        #[cfg(feature = "attribution")]
        {
            self.used = 0;
        }
        if self.writes != 0 {
            self.slots.fill((0, 0));
            self.writes = 0;
        }
    }

    #[cfg(feature = "attribution")]
    fn len(&self) -> usize {
        self.writes.min(self.slots.len())
    }
}

/// A direct-mapped cache of evaluations by expression and environment.
struct ValueCache {
    #[cfg(feature = "attribution")]
    used: usize,
    slots: Table<(u64, V)>,
    /// `64 - log2(slots.len())`.
    shift: u32,
    /// Baseline `log2(slots.len())` set by `ready`; adaptive Tier-1 growth
    /// shrinks back to this size on Tier-1 reset.
    base_bits: u32,
    dirty: bool,
}

impl ValueCache {
    /// Slots: between `1 << MIN_BITS` (256 slots = 4 KiB) and `1 << MAX_BITS`
    /// (16,384 slots = 256 KiB), keeping per-worker cache pressure and RSS lean
    /// while preserving high evaluation hit rates across all large exports.
    const MIN_BITS: u32 = 8;
    const MAX_BITS: u32 = 14;

    fn new() -> Self {
        Self {
            #[cfg(feature = "attribution")]
            used: 0,
            slots: Table::default(),
            shift: 64,
            base_bits: Self::MIN_BITS,
            dirty: false,
        }
    }

    /// Allocate or grow the table for an input of `exprs` expressions and a
    /// heap of `soft` values: `hc_check` calls it before any lookup. Sequential
    /// small/medium inputs grow `exprs` declaration by declaration, so allowing
    /// growth prevents locking `eval` to `MIN_BITS` slots from declaration #1.
    fn ready(&mut self, exprs: usize, soft: usize) {
        let cap = exprs.min(soft.saturating_mul(4));
        let max_bits = if (64_001..=SMALL_TABLES as usize).contains(&soft) {
            Self::MAX_BITS - 1
        } else {
            Self::MAX_BITS
        };
        let bits = (cap / 4)
            .max(1)
            .next_power_of_two()
            .trailing_zeros()
            .clamp(Self::MIN_BITS, max_bits);
        self.base_bits = bits;
        let want = 1usize << bits;
        if self.slots.len() < want {
            self.resize(bits);
        }
    }

    fn resize(&mut self, bits: u32) {
        let want = 1usize << bits;
        let mut next = Table::<(u64, V)>::zeroed(want);
        let shift = 64 - bits;
        if self.dirty {
            for &(k, v) in self.slots.iter() {
                if v != 0 {
                    let p = (k.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize;
                    // SAFETY: `p < want == next.len()`.
                    unsafe { *next.get_unchecked_mut(p) = (k, v) };
                }
            }
        }
        self.slots = next;
        self.shift = shift;
    }

    /// Adaptively expand `eval` during a single giant declaration (e.g. >1M /
    /// >4M Tier 1 values) to eliminate direct-mapped thrashing and cut both
    /// steps and Tier 1 slab RSS; shrunk back to `base_bits` on Tier 1 reset.
    #[cold]
    #[inline(never)]
    fn maybe_grow_for_tier1(&mut self, tier1_vals: u32) {
        let target_bits = if tier1_vals >= (4 << 20) {
            19
        } else if tier1_vals >= (1 << 20) {
            18
        } else {
            return;
        };
        if self.slots.len() < (1usize << target_bits) {
            self.resize(target_bits);
        }
    }

    #[inline(always)]
    fn get(&self, a: u32, b: u32) -> Option<V> {
        debug_assert!(a != 0);
        debug_assert_eq!(self.slots.len() as u64, 1u64 << (64 - self.shift));
        let key = (u64::from(a) << 32) | u64::from(b);
        let p = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        // SAFETY: `p` is below `slots.len()`, by the shift `ready` set.
        let &(k, v) = unsafe { self.slots.get_unchecked(p) };
        if key == k {
            debug_assert!(v != 0);
            Some(v)
        } else {
            None
        }
    }

    #[inline(always)]
    fn put(&mut self, a: u32, b: u32, v: V) {
        debug_assert_eq!(self.slots.len() as u64, 1u64 << (64 - self.shift));
        self.dirty = true;
        let key = (u64::from(a) << 32) | u64::from(b);
        let p = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        observe!(self.used += usize::from(self.slots[p].1 == 0););
        // SAFETY: as in `get`.
        *unsafe { self.slots.get_unchecked_mut(p) } = (key, v);
    }

    fn clear(&mut self) {
        observe!(self.used = 0;);
        let base_want = 1usize << self.base_bits;
        if self.slots.len() > base_want {
            self.slots = Table::zeroed(base_want);
            self.shift = 64 - self.base_bits;
            self.dirty = false;
            return;
        }
        if self.dirty {
            self.slots.fill((0, 0));
            self.dirty = false;
        }
    }

    /// Drop only Tier 1 (open value or open env) entries, preserving all
    /// Tier 0 closed evaluation hits across Tier 1 resets.
    fn clear_tier1(&mut self) {
        self.clear_tier1_and_above(u32::MAX);
    }

    /// Drop Tier 1 entries and any entry whose `ExprId::raw() > floor`,
    /// preserving all base-arena Tier 0 evaluation hits across overlay
    /// truncations, and shrinking back to `base_bits` after adaptive growth.
    fn clear_tier1_and_above(&mut self, floor: u32) {
        let base_want = 1usize << self.base_bits;
        if self.slots.len() > base_want {
            let mut next = Table::<(u64, V)>::zeroed(base_want);
            let shift = 64 - self.base_bits;
            let mut any_kept = false;
            if self.dirty {
                for &(k, v) in self.slots.iter() {
                    if v != 0
                        && (k >> 32) as u32 <= floor
                        && (v & heap::TIER1_VAL) == 0
                        && ((k as u32) & heap::TIER1_ROW) == 0
                    {
                        let p = (k.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize;
                        // SAFETY: `p < base_want == next.len()`.
                        unsafe { *next.get_unchecked_mut(p) = (k, v) };
                        any_kept = true;
                    }
                }
            }
            self.slots = next;
            self.shift = shift;
            self.dirty = any_kept;
            return;
        }
        if self.dirty {
            let mut any_kept = false;
            for slot in self.slots.iter_mut() {
                if slot.1 != 0 {
                    if (slot.0 >> 32) as u32 > floor
                        || (slot.1 & heap::TIER1_VAL) != 0
                        || ((slot.0 as u32) & heap::TIER1_ROW) != 0
                    {
                        *slot = (0, 0);
                    } else {
                        any_kept = true;
                    }
                }
            }
            self.dirty = any_kept;
        }
    }

    /// Drop cached evaluations referencing Tier 1 values `>= v1_mark` or
    /// Tier 1 environment rows `>= r1_mark`, shrinking back to `base_bits` if
    /// the surviving Tier 1 is below the growth threshold.
    #[cold]
    #[inline(never)]
    fn clear_tier1_above(&mut self, v1_mark: V, r1_mark: Env) {
        let base_want = 1usize << self.base_bits;
        let shrink = (v1_mark - heap::TIER1_VAL) < (1 << 20) && self.slots.len() > base_want;
        if shrink {
            let mut next = Table::<(u64, V)>::zeroed(base_want);
            let shift = 64 - self.base_bits;
            let mut any_kept = false;
            if self.dirty {
                for &(k, v) in self.slots.iter() {
                    if v != 0 && v < v1_mark && (k as u32) < r1_mark {
                        let p = (k.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize;
                        unsafe { *next.get_unchecked_mut(p) = (k, v) };
                        any_kept = true;
                    }
                }
            }
            self.slots = next;
            self.shift = shift;
            self.dirty = any_kept;
            return;
        }
        if self.dirty {
            let mut any_kept = false;
            for slot in self.slots.iter_mut() {
                if slot.1 != 0 {
                    if slot.1 >= v1_mark || (slot.0 as u32) >= r1_mark {
                        *slot = (0, 0);
                    } else {
                        any_kept = true;
                    }
                }
            }
            self.dirty = any_kept;
        }
    }
}

/// Exact open-addressing map from ordered value pairs `(lo, hi)` to `bool`,
/// packing `(lo << 32) | (hi << 1) | yes` into one 8-byte word (0 = empty).
struct EqualMap {
    entries: Table<u64>,
    len: usize,
    shift: u32,
}

impl EqualMap {
    fn new() -> Self {
        Self {
            entries: Table::default(),
            len: 0,
            shift: 0,
        }
    }

    #[cfg(feature = "attribution")]
    #[inline(always)]
    fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    fn pack_key(lo: V, hi: V) -> u64 {
        (u64::from(lo) << 32) | u64::from(hi << 1)
    }

    #[inline(always)]
    fn get(&self, lo: V, hi: V) -> Option<bool> {
        let cap = self.entries.len();
        if cap == 0 {
            return None;
        }
        let key = Self::pack_key(lo, hi);
        let mask = cap - 1;
        let mut pos = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        loop {
            // SAFETY: `pos` is masked to `cap`.
            let e = unsafe { *self.entries.get_unchecked(pos) };
            if (e & !1) == key {
                return Some((e & 1) != 0);
            }
            if e == 0 {
                return None;
            }
            pos = (pos + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let cap = (self.entries.len() * 2).max(256);
        let shift = 64 - cap.trailing_zeros();
        let mask = cap - 1;
        let mut next = Table::zeroed(cap);
        for &e in self.entries.iter() {
            if e == 0 {
                continue;
            }
            let key = e & !1;
            let mut pos = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize;
            while unsafe { *next.get_unchecked(pos) } != 0 {
                pos = (pos + 1) & mask;
            }
            unsafe { *next.get_unchecked_mut(pos) = e };
        }
        self.entries = next;
        self.shift = shift;
    }

    #[inline]
    fn insert(&mut self, lo: V, hi: V, yes: bool) {
        if (self.len + 1) * 8 >= self.entries.len() * 5 {
            self.grow();
        }
        let key = Self::pack_key(lo, hi);
        let entry = key | u64::from(yes);
        let mask = self.entries.len() - 1;
        let mut pos = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize;
        loop {
            // SAFETY: `pos` is masked to `self.entries.len()`.
            let slot = unsafe { self.entries.get_unchecked_mut(pos) };
            let cur = *slot;
            if cur == 0 {
                *slot = entry;
                self.len += 1;
                return;
            }
            if (cur & !1) == key {
                *slot = entry;
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn clear_or_shrink(&mut self, max_cap: usize) {
        if self.entries.len() > max_cap {
            self.entries = Table::default();
            self.len = 0;
            self.shift = 0;
        } else if self.len != 0 {
            self.entries.fill(0);
            self.len = 0;
        }
    }

    /// Keep only pairs `(lo, hi)` with both `lo < v1_mark` and `hi < v1_mark`
    /// (since `lo <= hi`, `hi < v1_mark` suffices), shrinking oversized tables.
    #[cold]
    #[inline(never)]
    fn retain_below(&mut self, v1_mark: V, max_idle_cap: usize) {
        if self.len == 0 {
            if self.entries.len() > max_idle_cap {
                self.entries = Table::default();
                self.shift = 0;
            }
            return;
        }
        let mut kept = 0usize;
        for &e in self.entries.iter() {
            if e != 0 {
                let hi = (e as u32) >> 1;
                if hi < v1_mark {
                    kept += 1;
                }
            }
        }
        if kept == 0 {
            self.clear_or_shrink(max_idle_cap);
            return;
        }
        let cap = ((kept * 8 / 5) + 1).next_power_of_two().max(256);
        let shift = 64 - cap.trailing_zeros();
        let mask = cap - 1;
        let mut next = Table::zeroed(cap);
        for &e in self.entries.iter() {
            if e != 0 {
                let hi = (e as u32) >> 1;
                if hi < v1_mark {
                    let key = e & !1;
                    let mut pos = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize;
                    while unsafe { *next.get_unchecked(pos) } != 0 {
                        pos = (pos + 1) & mask;
                    }
                    unsafe { *next.get_unchecked_mut(pos) = e };
                }
            }
        }
        self.entries = next;
        self.len = kept;
        self.shift = shift;
    }
}

/// 2-way set-associative persistent cache for `h_free_mask` (`ExprId -> u128`).
/// Packs masks with `bvar < 63` and `u128::MAX` directly into `u64` slots
/// (24 B/set instead of 40 B/set), and stores `bvar 63..126` masks in a
/// lazily-allocated secondary 2-way `u128` cache. That one starts small, as
/// most inputs have few wide masks, and grows when it loses too many: a lost
/// mask is computed again, and one whose budget runs out is never kept.
struct FreeCache {
    keys: Table<[u32; 2]>,
    vals: Table<[u64; 2]>,
    shift: u32,
    wide_keys: Table<[u32; 2]>,
    wide_vals: Table<[u128; 2]>,
    wide_shift: u32,
    /// Wide masks that had to make room for others.
    wide_lost: u32,
}

impl FreeCache {
    const SENTINEL_BIT: u64 = 1u64 << 63;
    /// Sets for wide masks (40 bytes each), at first and once grown.
    const WIDE_BITS: u32 = 12;
    const WIDE_BITS_GROWN: u32 = 15;
    /// The lost masks after which the cache grows: a worker loses up to
    /// 230,000 in Mathlib, where a bigger cache saves no time.
    const WIDE_LOST_MAX: u32 = 1 << 20;

    /// `2^sets_bits` sets, and `2^wide_bits` for wide masks.
    fn new(sets_bits: u32, wide_bits: u32) -> Self {
        Self {
            keys: Table::default(),
            vals: Table::default(),
            shift: 32 - sets_bits,
            wide_keys: Table::default(),
            wide_vals: Table::default(),
            wide_shift: 32 - wide_bits,
            wide_lost: 0,
        }
    }

    /// Move the wide masks to a table of `WIDE_BITS_GROWN`. Its index extends
    /// the old one, so the two masks of an old set always find room.
    #[cold]
    fn grow_wide(&mut self) {
        let sets = 1usize << Self::WIDE_BITS_GROWN;
        let keys = std::mem::replace(&mut self.wide_keys, Table::zeroed(sets));
        let vals = std::mem::replace(&mut self.wide_vals, Table::zeroed(sets));
        self.wide_shift = 32 - Self::WIDE_BITS_GROWN;
        for (ks, vs) in keys.iter().zip(vals.iter()) {
            for (&raw, &mask) in ks.iter().zip(vs) {
                if raw != 0 {
                    let i = self.wide_idx(raw);
                    let w = usize::from(self.wide_keys[i][0] != 0);
                    self.wide_keys[i][w] = raw;
                    self.wide_vals[i][w] = mask;
                }
            }
        }
    }

    #[inline(always)]
    fn idx(&self, raw: u32) -> usize {
        (raw.wrapping_mul(0x9e37_79b1) >> self.shift) as usize
    }

    #[inline(always)]
    fn wide_idx(&self, raw: u32) -> usize {
        (raw.wrapping_mul(0x9e37_79b1) >> self.wide_shift) as usize
    }

    #[inline(always)]
    fn decode_small(v: u64) -> u128 {
        if v == Self::SENTINEL_BIT {
            u128::MAX
        } else {
            u128::from(v)
        }
    }

    #[inline(always)]
    fn get(&self, raw: u32) -> Option<u128> {
        if !self.keys.is_empty() {
            let i = self.idx(raw);
            // SAFETY: `i < 1 << (32 - shift) == keys.len() == vals.len()`.
            let ks = unsafe { *self.keys.get_unchecked(i) };
            if ks[0] == raw {
                return Some(Self::decode_small(unsafe { self.vals.get_unchecked(i)[0] }));
            }
            if ks[1] == raw {
                return Some(Self::decode_small(unsafe { self.vals.get_unchecked(i)[1] }));
            }
        }
        if !self.wide_keys.is_empty() {
            let i = self.wide_idx(raw);
            // SAFETY: `i < 1 << (32 - wide_shift) == wide_keys.len() == wide_vals.len()`.
            let ks = unsafe { *self.wide_keys.get_unchecked(i) };
            if ks[0] == raw {
                return Some(unsafe { self.wide_vals.get_unchecked(i)[0] });
            }
            if ks[1] == raw {
                return Some(unsafe { self.wide_vals.get_unchecked(i)[1] });
            }
        }
        None
    }

    #[inline]
    fn put(&mut self, raw: u32, mask: u128) {
        if mask < (1u128 << 63) || mask == u128::MAX {
            let encoded = if mask == u128::MAX {
                Self::SENTINEL_BIT
            } else {
                mask as u64
            };
            if self.keys.is_empty() {
                let sets = 1usize << (32 - self.shift);
                self.keys = Table::zeroed(sets);
                self.vals = Table::zeroed(sets);
            }
            let i = self.idx(raw);
            // SAFETY: `i < 1 << (32 - shift) == keys.len() == vals.len()`.
            unsafe {
                let ks = self.keys.get_unchecked_mut(i);
                let vs = self.vals.get_unchecked_mut(i);
                let w = if ks[0] == raw || ks[0] == 0 {
                    0
                } else if ks[1] == raw || ks[1] == 0 {
                    1
                } else {
                    (raw.wrapping_mul(0x85eb_ca6b) >> 31) as usize
                };
                ks[w] = raw;
                vs[w] = encoded;
            }
            return;
        }
        if self.wide_keys.is_empty() {
            let sets = 1usize << (32 - self.wide_shift);
            self.wide_keys = Table::zeroed(sets);
            self.wide_vals = Table::zeroed(sets);
        }
        if self.wide_lost == Self::WIDE_LOST_MAX && self.wide_shift == 32 - Self::WIDE_BITS {
            self.grow_wide();
        }
        let i = self.wide_idx(raw);
        // SAFETY: `i < 1 << (32 - wide_shift) == wide_keys.len() == wide_vals.len()`.
        unsafe {
            let ks = self.wide_keys.get_unchecked_mut(i);
            let vs = self.wide_vals.get_unchecked_mut(i);
            let w = if ks[0] == raw || ks[0] == 0 {
                0
            } else if ks[1] == raw || ks[1] == 0 {
                1
            } else {
                self.wide_lost = self.wide_lost.saturating_add(1);
                (raw.wrapping_mul(0x85eb_ca6b) >> 31) as usize
            };
            ks[w] = raw;
            vs[w] = mask;
        }
    }

    fn clear(&mut self) {
        if !self.keys.is_empty() {
            self.keys.fill([0; 2]);
        }
        if !self.wide_keys.is_empty() {
            self.wide_keys.fill([0; 2]);
        }
    }

    /// Clear only entries with `ExprId::raw() > floor`, keeping base-arena
    /// free-variable masks intact across overlay session truncations.
    fn clear_above(&mut self, floor: u32) {
        for ks in self.keys.iter_mut() {
            if ks[0] > floor {
                ks[0] = 0;
            }
            if ks[1] > floor {
                ks[1] = 0;
            }
        }
        for ks in self.wide_keys.iter_mut() {
            if ks[0] > floor {
                ks[0] = 0;
            }
            if ks[1] > floor {
                ks[1] = 0;
            }
        }
    }
}

/// What a constructor is: its inductive type and its numbers of parameters
/// and fields.
#[derive(Clone, Copy)]
struct Ctor {
    induct: Name,
    params: u32,
    fields: u32,
}

/// Declarations accepted and rejected, for the diagnostics.
pub(super) static ACCEPTED: AtomicU64 = AtomicU64::new(0);
pub(super) static STOPPED: AtomicU64 = AtomicU64::new(0);
pub(super) static SHARED_HITS: AtomicU64 = AtomicU64::new(0);
pub(super) static STEPS: AtomicU64 = AtomicU64::new(0);
pub(super) static CLEARS: AtomicU64 = AtomicU64::new(0);
pub(super) static CLEAR_ORDER: AtomicU64 = AtomicU64::new(0);
pub(super) static CLEAR_SIZE: AtomicU64 = AtomicU64::new(0);
/// Declarations started over on a fresh heap, and checks of a worker's own
/// expressions on its own heap.
pub(super) static RESTARTS: AtomicU64 = AtomicU64::new(0);
pub(super) static OWN_HEAP: AtomicU64 = AtomicU64::new(0);
/// Values of an isolated untrusted-declaration heap (dropped right after use).
const OWN_HEAP_SIZE: u32 = 4096;


/// `AITP_HC_STEPS=N` prints the steps of every declaration that takes at
/// least N, in leck-kernel's `ST` format, to compare the two.
fn step_report() -> u64 {
    static N: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("AITP_HC_STEPS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(u64::MAX)
    })
}

/// Up to this many closed values the caches are small: many workers then share
/// little L2 cache each, and together the tables of one fit a [`Table`] pool.
const SMALL_TABLES: u32 = 140_000;

/// Explicit `AITP_HC_HEAP` override, if set.
fn heap_limit_override() -> Option<usize> {
    static N: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("AITP_HC_HEAP")
            .ok()
            .and_then(|v| v.parse().ok())
            .filter(|&n| n > 0)
    })
}

/// Closed and open values that a lone worker keeps on a small input: the
/// whole of init-prelude just fits, in index tables that are no larger than
/// it needs.
const SOLO_SMALL_HEAP: u32 = 40_900;
const SOLO_SMALL_OPEN: u32 = 52_000;

/// Scale the per-worker heap limit with the input's expression count and
/// worker count unless `AITP_HC_HEAP` overrides it.
pub(super) fn heap_limit_for(arena_nodes: usize, threads: usize) -> usize {
    heap_limit_override().unwrap_or_else(|| {
        if threads == 1 && (20_000..100_000).contains(&arena_nodes) {
            // Below this the bigger tables cost more than they save.
            SOLO_SMALL_HEAP as usize
        } else if arena_nodes < 100_000 {
            // Several workers share the few declarations: their tables, not
            // the work, are most of the memory.
            if threads > 1 { 8_000 } else { 24_000 }
        } else if arena_nodes < 500_000 {
            if threads >= 6 { 40_000 } else { 64_000 }
        } else if arena_nodes < 1_000_000 {
            160_000
        } else if threads == 1 && arena_nodes < 16_000_000 {
            // One worker pays for its heap once: 3-7 % fewer instructions
            // (cedar, init, std, con-leche) at the same wall time for 50-90 MiB.
            1_550_000
        } else if threads >= 6 {
            // The heaps of 8 workers are most of the memory. Keeping less of
            // them costs instructions but no time, since more of it stays in
            // the caches: against 560,000, 100,000 runs 5-8 % more
            // instructions (std, cedar, con-leche) in the same time and
            // 150-200 MiB less. Below that the time grows as well.
            65_000
        } else if arena_nodes < 8_000_000 {
            202_000
        } else if arena_nodes < 13_500_000 {
            278_000
        } else if arena_nodes < 16_000_000 {
            205_000
        } else if arena_nodes < 32_000_000 {
            510_000
        } else {
            415_000
        }
    })
}

/// The most open values a heap of `limit` values keeps, with `threads`
/// workers. They are replaced all the time, so they are what has to fit the
/// L2 cache, and from 6 workers on two share the L2 of a core: init, std,
/// cedar and con-leche ran 2-4 % faster on 8 workers with 50,000 than with
/// 96,000, for at most 1 % more instructions.
pub(super) fn open_limit_for(limit: u32, threads: usize) -> u32 {
    if threads == 1 && limit == SOLO_SMALL_HEAP {
        return SOLO_SMALL_OPEN;
    }
    if threads == 1 && (400_000..1_000_000).contains(&limit) {
        // One worker on 16M expressions or more (cslib, navier-stokes-euler,
        // mathlib): 1.6-2.1 % fewer instructions than with 76,000 or 96,000,
        // for 1-2 % more RSS.
        return 200_000;
    }
    let most = if threads >= 6 {
        50_000
    } else if limit >= 480_000 {
        96_000
    } else {
        76_000
    };
    (limit / 4).clamp(1024, most)
}

#[inline(always)]
const fn free_budget_limit() -> u32 {
    65_536
}

/// Frame for iterative post-order free-bvar mask computation (`h_free_mask`).
#[derive(Clone, Copy)]
struct FreeFrame {
    e: ExprId,
    bound: u128,
    acc: u128,
    c1: Option<(ExprId, bool)>,
    c2: Option<(ExprId, bool)>,
    next: u8,
    exact: bool,
    shift_out: bool,
}

pub(super) struct Hc {
    /// This worker's uniquely owned, non-atomic, in-place-resetting heap.
    heap: Heap,
    // The heap's slab pointers, cached from `heap` (which never reallocates).
    cells: *mut Cell,
    top1: *mut u32,
    args: *mut V,
    env: *mut Binding,
    env_top1: *mut u32,
    /// Free bound-variable masks by expression (2-way cache, cleared on arena truncation).
    free: FreeCache,
    /// Highest 1-based `ExprId::raw()` cached in `free`.
    free_high: usize,
    /// `ExprId::raw()` boundary above which overlay nodes live in parallel
    /// worker sessions (`u32::MAX` in sequential mode). Any `Lam`/`Pi` whose
    /// `Scope` references `raw > overlay_floor` is routed to Tier 1 so overlay
    /// truncations reset only Tier 1 and keep 100% of Tier 0 intact.
    overlay_floor: u32,
    free_budget: u32,
    free_stack: Vec<FreeFrame>,
    /// Hot definition templates compiled after repeated unfolds.
    derive: derive::DeriveState,
    eval: ValueCache,
    replaced: HashMap<(V, V, V), V>,
    equal0: EqualMap,
    equal1: EqualMap,
    /// The type a lambda or a `let` was last checked against.
    checked_binders: heap::SideMap,
    /// Memoized `h_is_unit_like` results (cleared whenever Tier 1 resets).
    unit_like: crate::hash::HashMap<V, bool>,
    univ_done: SubCache,
    levels_done: SubCache,
    univ_eq: HashMap<(Univ, Univ), bool>,
    /// Canonical universe parameters for a declaration's own.
    canon: Vec<Univ>,
    /// The lists of the first 0, 1, ... of `canon`, 16 at most.
    canon_lists: Vec<Levels>,
    /// Shared path buffer for `h_compare` so deep recursive comparisons do not
    /// put a 256-byte array on every stack frame.
    compare_path: Vec<(V, V)>,
    ctors: HashMap<Name, Option<Ctor>>,
    names: Option<Names>,
    steps: u64,
    /// Steps after which the current computation stops: the declaration's
    /// limit, or a speculation's.
    budget: u64,
    speculating: bool,
    /// Dovetailing token bucket & exponential-backoff threshold for congruence
    /// speculation (`h_speculate`).
    spec_tokens: u64,
    spec_threshold: u64,
    spec_last_step: u64,
    /// Closed numbers the fast evaluator may still compute in this
    /// declaration: it does not share work between calls, so many calls on
    /// related numbers redo what the heap would share.
    computations: u32,
    #[cfg(any(feature = "profile", feature = "attribution"))]
    depth: u32,
    /// The visibility limit the evaluation cache's entries were checked
    /// under.
    eval_limit: u32,
    /// The fast path's state ([`fp`]).
    fp: fp::Fp,
}

// SAFETY: the raw pointers point into `heap`'s `Slab`s, which `Hc` uniquely
// owns and never move.
unsafe impl Send for Hc {}

/// Constants the checker treats specially.
#[derive(Clone, Copy)]
struct Names {
    nat: Name,
    zero: Name,
    succ: Name,
    nat_beq: Name,
    hadd: Name,
    add: Name,
    string: Name,
    byte_array: Name,
    byte_array_size: Name,
    byte_array_get_as_nat: Name,
    bool_ty: Name,
    yes: Name,
    no: Name,
    quot_mk: Name,
    quot_lift: Name,
    quot_ind: Name,
    /// 64-bit Bloom filter over the 14 native `Nat.*` op `Name`s (`1 << (raw & 63)`),
    /// rejecting non-native 2-arg applications before touching `fast_consts`.
    nat_op_bloom: u64,
}

impl Default for Hc {
    fn default() -> Self {
        Self::new()
    }
}

fn clear_or_shrink<K, V>(m: &mut HashMap<K, V>, max_cap: usize) {
    if m.capacity() > max_cap {
        *m = HashMap::default();
    } else {
        m.clear();
    }
}

impl Hc {
    pub(super) fn new() -> Self {
        // Default kernels (sequential small/medium files and main-thread
        // inductive registration): `Heap::new` starts index tables at 512
        // slots (2 KiB) so tiny files stay lean while medium files keep a
        // 32k/8k soft ceiling without Tier 1 thrashing.
        Self::with_limit(32_768)
    }

    /// A heap of `limit` values, for the only checking thread or one of few.
    pub(super) fn with_limit(limit: u32) -> Self {
        Self::with_limits(limit, open_limit_for(limit, 1))
    }

    /// A heap that keeps `limit` closed and `open` open values.
    pub(super) fn with_limits(limit: u32, open: u32) -> Self {
        if limit > 64_000 {
            table::use_pool();
        }
        let heap = Heap::new(limit, open);
        let free_bits = if limit <= 32_768 {
            9
        } else if limit <= 64_000 {
            12
        } else if limit <= SMALL_TABLES {
            13
        } else {
            15
        };
        let sub_bits = if limit <= 32_768 {
            8
        } else if limit <= 64_000 {
            10
        } else if limit <= SMALL_TABLES {
            12
        } else {
            14
        };
        Self {
            cells: heap.cells.ptr(),
            top1: heap.top1.ptr(),
            args: heap.args.ptr(),
            env: heap.env.ptr(),
            env_top1: heap.env_top1.ptr(),
            heap,
            // Many workers have small heaps, where a big table for the few
            // wide masks costs 10 MiB with 8.
            free: FreeCache::new(
                free_bits,
                if limit <= 140_000 { FreeCache::WIDE_BITS } else { FreeCache::WIDE_BITS_GROWN },
            ),
            free_high: 0,
            overlay_floor: u32::MAX,
            free_budget: 0,
            free_stack: Vec::new(),
            derive: derive::DeriveState::new(limit),
            eval: ValueCache::new(),
            replaced: HashMap::default(),
            equal0: EqualMap::new(),
            equal1: EqualMap::new(),
            checked_binders: heap::SideMap::default(),
            unit_like: crate::hash::HashMap::default(),
            univ_done: SubCache::new(sub_bits),
            levels_done: SubCache::new(sub_bits),
            univ_eq: HashMap::default(),
            canon: Vec::new(),
            canon_lists: Vec::new(),
            compare_path: Vec::new(),
            ctors: HashMap::default(),
            names: None,
            steps: 0,
            budget: STEP_LIMIT,
            speculating: false,
            spec_tokens: 0,
            spec_threshold: eq::SPECULATION_MIN,
            spec_last_step: 0,
            computations: 0,
            #[cfg(any(feature = "profile", feature = "attribution"))]
            depth: 0,
            eval_limit: 0,
            fp: fp::Fp::new(),
        }
    }

    /// The same heap for a worker's next kernel, with its caches of the
    /// heap kept: they hold of the heap's values whatever kernel asks.
    pub(super) fn reuse(old: Hc) -> Hc {
        old
    }

    #[inline(always)]
    fn equal_get(&self, lo: V, hi: V) -> Option<bool> {
        if (hi & heap::TIER1_VAL) != 0 {
            self.equal1.get(lo, hi)
        } else {
            self.equal0.get(lo, hi)
        }
    }

    #[inline(always)]
    fn equal_insert(&mut self, lo: V, hi: V, yes: bool) {
        if self.derive.deriving && !yes {
            return; // Reduction stops early in derivations (`h_delta`).
        }
        if (hi & heap::TIER1_VAL) != 0 {
            self.equal1.insert(lo, hi, yes);
        } else {
            self.equal0.insert(lo, hi, yes);
        }
    }

    /// Forget all caches of the heap's values (full Tier 0 + Tier 1 reset).
    fn forget(&mut self) {
        observe!(attr::update(|s| {
            s.clears.push(serde_json::json!({"reason":"heap", "scope":"all", "before":self.tables()}));
        }););
        #[cfg(feature = "profile")]
        crate::profiler::count(crate::profiler::Counter::HcClear, 1);
        self.eval.clear();
        clear_or_shrink(&mut self.replaced, 16384);
        self.equal0.clear_or_shrink(65536);
        self.equal1.clear_or_shrink(32768);
        self.checked_binders.clear(16384);
        if self.unit_like.capacity() > 4096 {
            self.unit_like = crate::hash::HashMap::default();
        } else {
            self.unit_like.clear();
        }
        self.univ_done.clear();
        self.levels_done.clear();
        if self.free_stack.capacity() > 4096 {
            self.free_stack = Vec::new();
        }
        if self.univ_eq.capacity() > 32768 {
            self.univ_eq = HashMap::default();
        }
        self.derive.clear();
    }

    /// Forget only Tier 1 (open) caches, preserving Tier 0 closed facts.
    fn forget_tier1(&mut self) {
        self.eval.clear_tier1();
        clear_or_shrink(&mut self.replaced, 16384);
        self.equal1.clear_or_shrink(65536);
        self.checked_binders.clear(16384);
        if self.unit_like.capacity() > 4096 {
            self.unit_like = crate::hash::HashMap::default();
        } else {
            self.unit_like.clear();
        }
    }

    /// Rewind Tier 1 back to `(v1_mark, a1_mark, r1_mark)`, preserving all
    /// Tier 0 facts and all surviving `< v1_mark` Tier 1 facts.
    #[cold]
    #[inline(never)]
    pub(super) fn rollback_tier1(&mut self, v1_mark: V, a1_mark: u32, r1_mark: Env) {
        self.eval.clear_tier1_above(v1_mark, r1_mark);
        self.equal1.retain_below(v1_mark, 65536);
        clear_or_shrink(&mut self.replaced, 16384);
        self.checked_binders.clear(16384);
        if self.unit_like.capacity() > 4096 {
            self.unit_like = crate::hash::HashMap::default();
        } else {
            self.unit_like.clear();
        }
        self.heap.rollback_tier1(v1_mark, a1_mark, r1_mark);
    }

    /// Set the frozen base-arena `ExprId::raw()` ceiling for a parallel worker.
    pub(super) fn set_overlay_floor(&mut self, floor: usize) {
        self.overlay_floor = u32::try_from(floor).unwrap_or(u32::MAX);
    }

    /// Current frozen base-arena `ExprId::raw()` ceiling.
    #[inline(always)]
    pub(super) fn overlay_floor(&self) -> usize {
        self.overlay_floor as usize
    }

    /// Clear `free` entries invalidated by an arena truncation to `floor`.
    #[inline]
    pub(super) fn clear_free_above(&mut self, floor: usize) {
        if self.free_high > floor {
            if floor == 0 {
                self.free.clear();
            } else {
                self.free.clear_above(floor as u32);
            }
            self.free_high = floor;
        }
    }

    /// Reset only Tier 1 and drop `eval` entries above `floor`, keeping 100% of
    /// Tier 0 closed values, memos, types, WHNFs, and equalities intact.
    pub(super) fn clear_tier1_above(&mut self, floor: usize) {
        self.eval.clear_tier1_and_above(floor as u32);
        clear_or_shrink(&mut self.replaced, 16384);
        self.equal1.clear_or_shrink(65536);
        self.checked_binders.clear(16384);
        self.heap.reset_tier1();
    }

    /// Reset the heap in place. Needed whenever the arena is truncated under
    /// values of this heap, or for untrusted declarations.
    pub(super) fn clear(&mut self, _reason: &str) {
        if self.heap.vals0 <= 2
            && self.heap.vals1 == heap::TIER1_VAL
            && self.heap.rows0 <= 1
            && self.heap.rows1 == heap::TIER1_ROW
        {
            self.eval.clear();
            self.derive.clear();
            return;
        }
        CLEARS.fetch_add(1, Relaxed);
        self.forget();
        self.heap.reset_in_place();
    }

    /// Reset Tier 0+1 if Tier 0 is full, else reset only Tier 1 if Tier 1 is full.
    fn renew(&mut self) -> bool {
        if self.heap.over_soft0() {
            CLEARS.fetch_add(1, Relaxed);
            self.forget();
            self.heap.reset_in_place();
            return true;
        }
        if self.heap.over_soft1() {
            self.forget_tier1();
            self.heap.reset_tier1();
            return false;
        }
        false
    }
}

impl Kernel {
    /// Check a definition, theorem, axiom, or untrusted declaration on
    /// hash-consed values.
    pub(super) fn hc_check(
        &mut self,
        name: Name,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        crate::profile_span!("hc_check");
        observe!(attr::update(|s| if matches!(s.path, "inline" | "decode") { s.path = "hc"; }););
        // Untrusted (`unsafe` / `partial`) declarations run on an isolated
        // heap that is cleared afterward so their memos never leak to safe
        // declarations.
        if self.allow_unsafe || self.allow_partial {
            return self.with_own_heap(|k| k.hc_check_here(name, params, ty, value, theorem));
        }
        self.hc_check_here(name, params, ty, value, theorem)
    }

    fn hc_check_here(
        &mut self,
        name: Name,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        self.hc_begin();
        let result = self.hc_declaration(params, ty, value, theorem);
        self.hc_end(name, result)
    }

    /// Verify that a `Nat.*` definition satisfies Lean's defining structural
    /// equations before enabling native arithmetic for it (prevents unsound
    /// native reduction on a hostile prelude such as `bad-prelude/nat-add-native`).
    pub(super) fn hc_verify_nat_op(&mut self, name: Name, op: crate::kernel::natural::NatOp) -> bool {
        use crate::kernel::natural::NatOp;
        self.with_own_heap(|k| {
            k.hc_begin();
            k.hc.budget = k.hc.steps.saturating_add(16_384);
            let saved_limit = k.order_limit.take();
            let ok = (|| -> R<bool> {
                let names = k.hc_names();
                let nat_ty = k.h_v(Const(names.nat, Levels::EMPTY));
                let f = k.h_v(Const(name, Levels::EMPTY));
                let zero = k.h_v(Const(names.zero, Levels::EMPTY));
                let succ_c = k.h_v(Const(names.succ, Levels::EMPTY));
                let a = k.h_eigen(nat_ty, 0);
                let b = k.h_eigen(nat_ty, k.h_top(a));
                let succ_a = k.h_apps(succ_c, &[a]);
                let succ_b = k.h_apps(succ_c, &[b]);
                let lit = |k: &mut Self, n: u64| k.h_v(Nat(NatLit::from_u64(n)));
                let app2 = |k: &mut Self, g: V, x: V, y: V| k.h_apps(g, &[x, y]);
                let app1 = |k: &mut Self, g: V, x: V| k.h_apps(g, &[x]);
                let has_op = |k: &Self, dep: NatOp| {
                    (k.verified_nat_ops & (1u32 << (dep as u8))) != 0
                };
                match op {
                    NatOp::Add => {
                        let fa0 = app2(k, f, a, zero);
                        let fasb = app2(k, f, a, succ_b);
                        let fab = app2(k, f, a, b);
                        let s_fab = app1(k, succ_c, fab);
                        if k.h_eq(fa0, a)? && k.h_eq(fasb, s_fab)? {
                            return Ok(true);
                        }
                        let f0b = app2(k, f, zero, b);
                        let fsab = app2(k, f, succ_a, b);
                        Ok(k.h_eq(f0b, b)? && k.h_eq(fsab, s_fab)?)
                    }
                    NatOp::Sub => {
                        let fa0 = app2(k, f, a, zero);
                        if !k.h_eq(fa0, a)? {
                            return Ok(false);
                        }
                        let fasb = app2(k, f, a, succ_b);
                        let fab = app2(k, f, a, b);
                        let pred_name = Name::new("s3:Nats4:pred");
                        if k.visible_constant(&pred_name).is_some() {
                            let pred = k.h_v(Const(pred_name, Levels::EMPTY));
                            let p0 = app1(k, pred, zero);
                            let psa = app1(k, pred, succ_a);
                            let pfab = app1(k, pred, fab);
                            if k.h_eq(p0, zero)? && k.h_eq(psa, a)? && k.h_eq(fasb, pfab)? {
                                return Ok(true);
                            }
                        }
                        let f0sb = app2(k, f, zero, succ_b);
                        let fsasb = app2(k, f, succ_a, succ_b);
                        Ok(k.h_eq(f0sb, zero)? && k.h_eq(fsasb, fab)?)
                    }
                    NatOp::Mul => {
                        if !has_op(k, NatOp::Add) {
                            return Ok(false);
                        }
                        let add = k.h_v(Const(Name::new("s3:Nats3:add"), Levels::EMPTY));
                        let fa0 = app2(k, f, a, zero);
                        let fasb = app2(k, f, a, succ_b);
                        let fab = app2(k, f, a, b);
                        let rhs1 = app2(k, add, fab, a);
                        let rhs2 = app2(k, add, a, fab);
                        if k.h_eq(fa0, zero)? && (k.h_eq(fasb, rhs1)? || k.h_eq(fasb, rhs2)?) {
                            return Ok(true);
                        }
                        let f0b = app2(k, f, zero, b);
                        let fsab = app2(k, f, succ_a, b);
                        let rhs3 = app2(k, add, fab, b);
                        let rhs4 = app2(k, add, b, fab);
                        Ok(k.h_eq(f0b, zero)? && (k.h_eq(fsab, rhs3)? || k.h_eq(fsab, rhs4)?))
                    }
                    NatOp::Pow => {
                        if !has_op(k, NatOp::Mul) {
                            return Ok(false);
                        }
                        let mul = k.h_v(Const(Name::new("s3:Nats3:mul"), Levels::EMPTY));
                        let one = lit(k, 1);
                        let fa0 = app2(k, f, a, zero);
                        let fasb = app2(k, f, a, succ_b);
                        let fab = app2(k, f, a, b);
                        let rhs1 = app2(k, mul, fab, a);
                        let rhs2 = app2(k, mul, a, fab);
                        Ok(k.h_eq(fa0, one)? && (k.h_eq(fasb, rhs1)? || k.h_eq(fasb, rhs2)?))
                    }
                    NatOp::Beq => {
                        let yes = k.h_boolean(true)?;
                        let no = k.h_boolean(false)?;
                        let f00 = app2(k, f, zero, zero);
                        let f0sb = app2(k, f, zero, succ_b);
                        let fsa0 = app2(k, f, succ_a, zero);
                        let fsasb = app2(k, f, succ_a, succ_b);
                        let fab = app2(k, f, a, b);
                        Ok(k.h_eq(f00, yes)?
                            && k.h_eq(f0sb, no)?
                            && k.h_eq(fsa0, no)?
                            && k.h_eq(fsasb, fab)?)
                    }
                    NatOp::Ble => {
                        let yes = k.h_boolean(true)?;
                        let no = k.h_boolean(false)?;
                        let f0b = app2(k, f, zero, b);
                        let fsa0 = app2(k, f, succ_a, zero);
                        let fsasb = app2(k, f, succ_a, succ_b);
                        let fab = app2(k, f, a, b);
                        Ok(k.h_eq(f0b, yes)? && k.h_eq(fsa0, no)? && k.h_eq(fsasb, fab)?)
                    }
                    NatOp::Shl => {
                        let fa0 = app2(k, f, a, zero);
                        if !k.h_eq(fa0, a)? {
                            return Ok(false);
                        }
                        let fasb = app2(k, f, a, succ_b);
                        let fab = app2(k, f, a, b);
                        if has_op(k, NatOp::Mul) {
                            let mul = k.h_v(Const(Name::new("s3:Nats3:mul"), Levels::EMPTY));
                            let two = lit(k, 2);
                            let two_a = app2(k, mul, two, a);
                            let a_two = app2(k, mul, a, two);
                            let r1 = app2(k, f, two_a, b);
                            let r2 = app2(k, f, a_two, b);
                            let r3 = app2(k, mul, two, fab);
                            let r4 = app2(k, mul, fab, two);
                            if k.h_eq(fasb, r1)?
                                || k.h_eq(fasb, r2)?
                                || k.h_eq(fasb, r3)?
                                || k.h_eq(fasb, r4)?
                            {
                                return Ok(true);
                            }
                        }
                        if has_op(k, NatOp::Add) {
                            let add = k.h_v(Const(Name::new("s3:Nats3:add"), Levels::EMPTY));
                            let aa = app2(k, add, a, a);
                            let r1 = app2(k, f, aa, b);
                            let r2 = app2(k, add, fab, fab);
                            if k.h_eq(fasb, r1)? || k.h_eq(fasb, r2)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    NatOp::Shr => {
                        let fa0 = app2(k, f, a, zero);
                        if !k.h_eq(fa0, a)? {
                            return Ok(false);
                        }
                        if has_op(k, NatOp::Div) {
                            let div = k.h_v(Const(Name::new("s3:Nats3:div"), Levels::EMPTY));
                            let two = lit(k, 2);
                            let fasb = app2(k, f, a, succ_b);
                            let fab = app2(k, f, a, b);
                            let a_div_2 = app2(k, div, a, two);
                            let r1 = app2(k, f, a_div_2, b);
                            let r2 = app2(k, div, fab, two);
                            if k.h_eq(fasb, r1)? || k.h_eq(fasb, r2)? {
                                return Ok(true);
                            }
                        }
                        let (l7, l1, l3, l2, l10, l5) =
                            (lit(k, 7), lit(k, 1), lit(k, 3), lit(k, 2), lit(k, 10), lit(k, 5));
                        let f71 = app2(k, f, l7, l1);
                        let f72 = app2(k, f, l7, l2);
                        let f10_1 = app2(k, f, l10, l1);
                        Ok(k.h_eq(f71, l3)? && k.h_eq(f72, l1)? && k.h_eq(f10_1, l5)?)
                    }
                    NatOp::Div => {
                        let (l7, l2, l3, l0) = (lit(k, 7), lit(k, 2), lit(k, 3), zero);
                        let fa0 = app2(k, f, a, l0);
                        let f72 = app2(k, f, l7, l2);
                        let f03 = app2(k, f, l0, l3);
                        Ok(k.h_eq(fa0, l0)? && k.h_eq(f72, l3)? && k.h_eq(f03, l0)?)
                    }
                    NatOp::Mod => {
                        let (l7, l2, l1, l6, l3) =
                            (lit(k, 7), lit(k, 2), lit(k, 1), lit(k, 6), lit(k, 3));
                        let f0b = app2(k, f, zero, b);
                        let f70 = app2(k, f, l7, zero);
                        let f72 = app2(k, f, l7, l2);
                        let f63 = app2(k, f, l6, l3);
                        Ok(k.h_eq(f0b, zero)?
                            && k.h_eq(f70, l7)?
                            && k.h_eq(f72, l1)?
                            && k.h_eq(f63, zero)?)
                    }
                    NatOp::Gcd => {
                        let (l12, l8, l4, l7, l5, l1) = (
                            lit(k, 12),
                            lit(k, 8),
                            lit(k, 4),
                            lit(k, 7),
                            lit(k, 5),
                            lit(k, 1),
                        );
                        let f05 = app2(k, f, zero, l5);
                        let f12_8 = app2(k, f, l12, l8);
                        let f7_5 = app2(k, f, l7, l5);
                        Ok(k.h_eq(f05, l5)? && k.h_eq(f12_8, l4)? && k.h_eq(f7_5, l1)?)
                    }
                    NatOp::And => {
                        let (l6, l3, l2, l5, l1) =
                            (lit(k, 6), lit(k, 3), lit(k, 2), lit(k, 5), lit(k, 1));
                        let f05 = app2(k, f, zero, l5);
                        let f63 = app2(k, f, l6, l3);
                        let f53 = app2(k, f, l5, l3);
                        Ok(k.h_eq(f05, zero)? && k.h_eq(f63, l2)? && k.h_eq(f53, l1)?)
                    }
                    NatOp::Or => {
                        let (l6, l3, l7, l4, l1, l5) = (
                            lit(k, 6),
                            lit(k, 3),
                            lit(k, 7),
                            lit(k, 4),
                            lit(k, 1),
                            lit(k, 5),
                        );
                        let f05 = app2(k, f, zero, l5);
                        let f63 = app2(k, f, l6, l3);
                        let f41 = app2(k, f, l4, l1);
                        Ok(k.h_eq(f05, l5)? && k.h_eq(f63, l7)? && k.h_eq(f41, l5)?)
                    }
                    NatOp::Xor => {
                        let (l6, l3, l5) = (lit(k, 6), lit(k, 3), lit(k, 5));
                        let f05 = app2(k, f, zero, l5);
                        let f63 = app2(k, f, l6, l3);
                        let f55 = app2(k, f, l5, l5);
                        Ok(k.h_eq(f05, l5)? && k.h_eq(f63, l5)? && k.h_eq(f55, zero)?)
                    }
                }
            })();
            k.order_limit = saved_limit;
            ok.unwrap_or(false)
        })
    }

    /// Verify `ByteArray.size` satisfies structural recursion on `List UInt8`:
    /// - `size (mk (Array.mk [])) == 0`
    /// - `size (mk (Array.mk (x :: xs))) == succ (size (mk (Array.mk xs)))`
    pub(super) fn hc_verify_byte_array_size(&mut self, name: Name) -> bool {
        let ba_mk = Name::new("s9:ByteArrays2:mk");
        let arr_mk = Name::new("s5:Arrays2:mk");
        let list_ty = Name::new("s4:List");
        let nil = Name::new("s4:Lists3:nil");
        let cons = Name::new("s4:Lists4:cons");
        let uint8 = Name::new("s5:UInt8");
        if self.constructor_info(&ba_mk).map(|(p, f, _)| (p, f)) != Some((0, 1))
            || self.constructor_info(&arr_mk).map(|(p, f, _)| (p, f)) != Some((1, 1))
            || self.constructor_info(&nil).map(|(p, f, _)| (p, f)) != Some((1, 0))
            || self.constructor_info(&cons).map(|(p, f, _)| (p, f)) != Some((1, 2))
            || self.visible_constant(&list_ty).is_none()
            || self.visible_constant(&uint8).is_none()
        {
            return false;
        }
        self.with_own_heap(|k| {
            k.hc_begin();
            k.hc.budget = k.hc.steps.saturating_add(16_384);
            let saved_limit = k.order_limit.take();
            let ok = (|| -> R<bool> {
                let names = k.hc_names();
                let u0 = Levels::from_univs(&[Univ::ZERO]);
                let f = k.h_v(Const(name, Levels::EMPTY));
                let zero = k.h_v(Const(names.zero, Levels::EMPTY));
                let succ = k.h_v(Const(names.succ, Levels::EMPTY));
                let u8_v = k.h_v(Const(uint8, Levels::EMPTY));
                let list_ty_v = k.h_v(Const(list_ty, u0));
                let list_u8 = k.h_app(list_ty_v, u8_v);
                let ba_mk_v = k.h_v(Const(ba_mk, Levels::EMPTY));
                let arr_mk_v = k.h_v(Const(arr_mk, u0));
                let nil_c = k.h_v(Const(nil, u0));
                let nil_v = k.h_app(nil_c, u8_v);
                let cons_v = k.h_v(Const(cons, u0));
                let wrap = |k: &mut Self, l: V| {
                    let a = k.h_apps(arr_mk_v, &[u8_v, l]);
                    k.h_app(ba_mk_v, a)
                };
                let empty_ba = wrap(k, nil_v);
                let sz_empty = k.h_app(f, empty_ba);
                if !k.h_eq(sz_empty, zero)? {
                    return Ok(false);
                }
                let x = k.h_eigen(u8_v, 0);
                let xs = k.h_eigen(list_u8, k.h_top(x));
                let cons_xs = k.h_apps(cons_v, &[u8_v, x, xs]);
                let ba_cons = wrap(k, cons_xs);
                let ba_xs = wrap(k, xs);
                let lhs = k.h_app(f, ba_cons);
                let sz_xs = k.h_app(f, ba_xs);
                let rhs = k.h_app(succ, sz_xs);
                k.h_eq(lhs, rhs)
            })();
            k.order_limit = saved_limit;
            ok.unwrap_or(false)
        })
    }

    /// Verify `ByteArray.getAsNat!` satisfies structural recursion on `List UInt8`:
    /// - `getAsNat! (mk (Array.mk [])) i == 0`
    /// - `getAsNat! (mk (Array.mk (u :: xs))) 0 == u.toBitVec.toFin.val`
    /// - `getAsNat! (mk (Array.mk (u :: xs))) (succ i) == getAsNat! (mk (Array.mk xs)) i`
    pub(super) fn hc_verify_byte_array_get_as_nat(&mut self, name: Name) -> bool {
        let ba_mk = Name::new("s9:ByteArrays2:mk");
        let arr_mk = Name::new("s5:Arrays2:mk");
        let list_ty = Name::new("s4:List");
        let nil = Name::new("s4:Lists3:nil");
        let cons = Name::new("s4:Lists4:cons");
        let uint8 = Name::new("s5:UInt8");
        let bitvec = Name::new("s6:BitVec");
        let fin = Name::new("s3:Fin");
        if self.constructor_info(&ba_mk).map(|(p, f, _)| (p, f)) != Some((0, 1))
            || self.constructor_info(&arr_mk).map(|(p, f, _)| (p, f)) != Some((1, 1))
            || self.constructor_info(&nil).map(|(p, f, _)| (p, f)) != Some((1, 0))
            || self.constructor_info(&cons).map(|(p, f, _)| (p, f)) != Some((1, 2))
            || self.visible_constant(&list_ty).is_none()
            || self.visible_constant(&uint8).is_none()
            || self.visible_constant(&bitvec).is_none()
            || self.visible_constant(&fin).is_none()
        {
            return false;
        }
        self.with_own_heap(|k| {
            k.hc_begin();
            k.hc.budget = k.hc.steps.saturating_add(16_384);
            let saved_limit = k.order_limit.take();
            let ok = (|| -> R<bool> {
                let names = k.hc_names();
                let u0 = Levels::from_univs(&[Univ::ZERO]);
                let f = k.h_v(Const(name, Levels::EMPTY));
                let nat_ty = k.h_v(Const(names.nat, Levels::EMPTY));
                let zero = k.h_v(Const(names.zero, Levels::EMPTY));
                let succ = k.h_v(Const(names.succ, Levels::EMPTY));
                let u8_v = k.h_v(Const(uint8, Levels::EMPTY));
                let list_ty_v = k.h_v(Const(list_ty, u0));
                let list_u8 = k.h_app(list_ty_v, u8_v);
                let ba_mk_v = k.h_v(Const(ba_mk, Levels::EMPTY));
                let arr_mk_v = k.h_v(Const(arr_mk, u0));
                let nil_c = k.h_v(Const(nil, u0));
                let nil_v = k.h_app(nil_c, u8_v);
                let cons_v = k.h_v(Const(cons, u0));
                let wrap = |k: &mut Self, l: V| {
                    let a = k.h_apps(arr_mk_v, &[u8_v, l]);
                    k.h_app(ba_mk_v, a)
                };
                let u = k.h_eigen(u8_v, 0);
                let xs = k.h_eigen(list_u8, k.h_top(u));
                let idx = k.h_eigen(nat_ty, k.h_top(xs));
                let empty_ba = wrap(k, nil_v);
                let get_empty = k.h_apps(f, &[empty_ba, idx]);
                if !k.h_eq(get_empty, zero)? {
                    return Ok(false);
                }
                let cons_xs = k.h_apps(cons_v, &[u8_v, u, xs]);
                let ba_cons = wrap(k, cons_xs);
                let ba_xs = wrap(k, xs);
                let get_zero = k.h_apps(f, &[ba_cons, zero]);
                let p1 = k.h_v(Proj(uint8, 0, u));
                let p2 = k.h_v(Proj(bitvec, 0, p1));
                let u_nat = k.h_v(Proj(fin, 0, p2));
                if !k.h_eq(get_zero, u_nat)? {
                    return Ok(false);
                }
                let succ_idx = k.h_app(succ, idx);
                let lhs = k.h_apps(f, &[ba_cons, succ_idx]);
                let rhs = k.h_apps(f, &[ba_xs, idx]);
                k.h_eq(lhs, rhs)
            })();
            k.order_limit = saved_limit;
            ok.unwrap_or(false)
        })
    }

    /// Verify `UInt8.ofNat n` projects to `Nat.mod n 256` symbolically so
    /// `ByteArray.getAsNat!` on a `ByteArray` literal matches expanding each
    /// byte through `UInt8.ofNat`.
    pub(super) fn hc_verify_uint8_of_nat(&mut self, name: Name) -> bool {
        use crate::kernel::natural::NatOp;
        if (self.verified_nat_ops & (1u32 << (NatOp::Mod as u8))) == 0 {
            return false;
        }
        let uint8 = Name::new("s5:UInt8");
        let bitvec = Name::new("s6:BitVec");
        let fin = Name::new("s3:Fin");
        let nat_mod = Name::new("s3:Nats3:mod");
        if self.visible_constant(&uint8).is_none()
            || self.visible_constant(&bitvec).is_none()
            || self.visible_constant(&fin).is_none()
            || self.visible_constant(&nat_mod).is_none()
        {
            return false;
        }
        self.with_own_heap(|k| {
            k.hc_begin();
            k.hc.budget = k.hc.steps.saturating_add(16_384);
            let saved_limit = k.order_limit.take();
            let ok = (|| -> R<bool> {
                let names = k.hc_names();
                let nat_ty = k.h_v(Const(names.nat, Levels::EMPTY));
                let n = k.h_eigen(nat_ty, 0);
                let of_nat = k.h_v(Const(name, Levels::EMPTY));
                let u = k.h_app(of_nat, n);
                let p1 = k.h_v(Proj(uint8, 0, u));
                let p2 = k.h_v(Proj(bitvec, 0, p1));
                let lhs = k.h_v(Proj(fin, 0, p2));
                let m = k.h_v(Const(nat_mod, Levels::EMPTY));
                let c256 = k.h_v(Nat(NatLit::from_u64(256)));
                let rhs = k.h_apps(m, &[n, c256]);
                k.h_eq(lhs, rhs)
            })();
            k.order_limit = saved_limit;
            ok.unwrap_or(false)
        })
    }

    /// Run `f` on a fresh isolated heap dropped immediately after use so
    /// untrusted (`unsafe`/`partial`) memos never leak into safe declarations
    /// and idle workers keep zero extra RSS.
    #[inline(never)]
    fn with_own_heap<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        OWN_HEAP.fetch_add(1, Relaxed);
        let own = Hc::with_limit(OWN_HEAP_SIZE);
        let prev = std::mem::replace(&mut self.hc, own);
        let high = std::mem::replace(&mut self.hc_high, 0);
        let r = f(self);
        self.hc_high = high;
        let _drop_own = std::mem::replace(&mut self.hc, prev);
        r
    }

    /// The sorts of a constructor's fields, by the hash-consed checker, which
    /// also checks that each field's type is well typed: `None` if it stops.
    /// `parameters` and `fields` form a telescope over the universe
    /// parameters `params`.
    pub(super) fn hc_field_sorts(
        &mut self,
        params: &[Name],
        parameters: &[ExprId],
        fields: &[ExprId],
    ) -> Option<Vec<Univ>> {
        // A heap made under a later visibility limit could vouch for a
        // constant the inductive cannot see; clearing it for one inductive
        // costs the declarations around it more than the kernel's check.
        // The heap's memos may vouch for a constant up to its own limit, but
        // a constant the inductive cannot see is named by its parameters or
        // fields only if they mention it: visible constants are declared
        // before it and their own checks keep their bodies from naming it.
        let limit = self.order_limit.unwrap_or(u32::MAX);
        if self.allow_unsafe
            || self.allow_partial
            || (limit < self.hc.heap.limit
                && self.mentions_constant_from(parameters.iter().chain(fields).copied(), limit))
        {
            FIELD_SORTS_SKIPPED.fetch_add(1, Relaxed);
            return None;
        }
        self.hc_field_sorts_here(params, parameters, fields, limit)
    }

    fn hc_field_sorts_here(
        &mut self,
        params: &[Name],
        parameters: &[ExprId],
        fields: &[ExprId],
        limit: u32,
    ) -> Option<Vec<Univ>> {
        crate::profile_span!("hc_field_sorts");
        let before = self.arena.checkpoint();
        self.hc_begin_under(limit.max(self.hc.heap.limit));
        let result: R<Vec<Univ>> = (|| {
            let own: Vec<Univ> = params.iter().map(|&n| Univ::param(n)).collect();
            let mut env = self.h_root(Params::from_names(params), Levels::from_univs(&own));
            for &p in parameters {
                let d = self.h_eval(p, env)?;
                let x = self.h_local(d);
                env = self.h_push(env, x);
            }
            let mut sorts = Vec::with_capacity(fields.len());
            for &f in fields {
                let d = self.h_eval(f, env)?;
                sorts.push(self.h_sort(d)?);
                let x = self.h_local(d);
                env = self.h_push(env, x);
            }
            Ok(sorts)
        })();
        // Without new nodes, the values refer to the inputs, their
        // subterms and constants, all below the highest input.
        let reach = if self.arena.checkpoint() == before {
            parameters.iter().chain(fields).map(|e| e.raw() as usize + 1).max().unwrap_or(0)
        } else {
            self.arena.checkpoint()
        };
        observe!(attr::update(|s| s.steps += self.hc.steps););
        self.hc_high = self.hc_high.max(reach);
        if result.is_err() {
            self.h_reset_after_stop();
        }
        result.ok()
    }

    /// Whether an expression in `roots` names a constant of order at least
    /// `from`, or a name that is no constant.
    fn mentions_constant_from(&self, roots: impl Iterator<Item = ExprId>, from: u32) -> bool {
        let table = self.fast_consts.as_deref().unwrap_or(&self.local_fast);
        let mut todo: Vec<ExprId> = roots.collect();
        let mut seen = crate::hash::HashSet::default();
        let mut steps = 0usize;
        while let Some(e) = todo.pop() {
            // A few nodes are looked at again for less than remembering them.
            steps += 1;
            if steps > 256 && !seen.insert(e) {
                continue;
            }
            match self.arena.get(e) {
                Node::Const(n, _) => match table.get(n.raw() as usize) {
                    Some(fc) if fc.ty.is_some() && fc.order < from => {}
                    _ => return true,
                },
                Node::App(f, a) | Node::Lam(f, a) | Node::Pi(f, a) => todo.extend([f, a]),
                Node::Let(t, x, b) => todo.extend([t, x, b]),
                Node::Proj(_, _, x) => todo.push(x),
                _ => {}
            }
        }
        false
    }

    /// An interrupted computation can leave the depth counter and a
    /// speculation budget behind, never a wrong memo.
    fn h_reset_after_stop(&mut self) {
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = 0;
        }
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
        self.hc.compare_path.clear();
    }

    /// Prepare the heap for a check under the current visibility limit.
    fn hc_begin(&mut self) {
        let limit = self.order_limit.unwrap_or(u32::MAX);
        self.hc_begin_under(limit);
    }

    /// [`Self::hc_begin`], for a heap valid under visibility limit `limit`.
    fn hc_begin_under(&mut self, limit: u32) {
        // `hc_field_sorts` raises the limit: what its parameters and fields
        // name is visible to the inductive, and evaluation checks the rest
        // against the inductive's own limit.
        let seen = limit;
        self.hc.heap.ensure_ready();
        if self.hc.renew() {
            CLEAR_SIZE.fetch_add(1, Relaxed);
        } else if seen < self.hc.eval_limit {
            CLEAR_ORDER.fetch_add(1, Relaxed);
            // Evaluation checks that the constants a declaration names are
            // visible to it, and the evaluation cache would skip that check
            // for an expression evaluated under a later limit. The checked
            // binders pair values with types from a later declaration's
            // context, which could name what this one cannot see: a
            // conversion stuck on such a constant would be remembered as a
            // failure. The other memos stay: they are functions of values
            // whose constants the declaration may see, and visible
            // constants are declared before it, so their own checks keep
            // their bodies from naming what it cannot see.
            observe!(attr::update(|s| {
                s.clears.push(serde_json::json!({
                    "reason":"order", "scope":["eval","checked_binders"],
                    "from":self.hc.eval_limit, "to":seen, "before":self.hc.tables()
                }));
            }););
            #[cfg(feature = "profile")]
            crate::profiler::count(crate::profiler::Counter::HcPartialClear, 1);
            self.hc.eval.clear();
            self.hc.checked_binders.clear(16384);
        }
        if limit > self.hc.heap.limit {
            self.hc.heap.limit = limit;
        }
        self.hc.eval_limit = seen;
        self.hc.eval.ready(self.arena.checkpoint(), self.hc.heap.soft0 as usize);
        if self.hc.names.is_none() {
            const NAT_OPS: [&str; 14] = [
                "s3:Nats3:add",
                "s3:Nats3:sub",
                "s3:Nats3:mul",
                "s3:Nats3:pow",
                "s3:Nats3:gcd",
                "s3:Nats3:mod",
                "s3:Nats3:div",
                "s3:Nats3:beq",
                "s3:Nats3:ble",
                "s3:Nats4:land",
                "s3:Nats3:lor",
                "s3:Nats3:xor",
                "s3:Nats9:shiftLeft",
                "s3:Nats10:shiftRight",
            ];
            let mut nat_op_bloom = 0u64;
            for spec in NAT_OPS {
                nat_op_bloom |= 1u64 << (Name::new(spec).raw() & 63);
            }
            self.hc.names = Some(Names {
                nat: Name::new(super::literal::NAT),
                zero: Name::new(super::literal::NAT_ZERO),
                succ: Name::new(super::literal::NAT_SUCC),
                nat_beq: Name::new("s3:Nats3:beq"),
                hadd: Name::new("s4:HAdds4:hAdd"),
                add: Name::new("s3:Adds3:add"),
                string: Name::new(super::literal::STRING),
                byte_array: Name::new(super::literal::BYTE_ARRAY),
                byte_array_size: Name::new(super::literal::BYTE_ARRAY_SIZE),
                byte_array_get_as_nat: Name::new(super::literal::BYTE_ARRAY_GET_AS_NAT),
                bool_ty: Name::new("s4:Bool"),
                yes: Name::new("s4:Bools4:true"),
                no: Name::new("s4:Bools5:false"),
                quot_mk: Name::new("s4:Quots2:mk"),
                quot_lift: Name::new("s4:Quots4:lift"),
                quot_ind: Name::new("s4:Quots3:ind"),
                nat_op_bloom,
            });
        }
        self.hc.steps = 0;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = 0;
        }
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
        self.hc.spec_threshold = eq::SPECULATION_MIN;
        self.hc.spec_tokens = eq::SPECULATION_MIN;
        self.hc.spec_last_step = 0;
        self.hc.computations = COMPUTATIONS;
    }

    /// Finish a declaration's check: statistics, and the heap's state after
    /// a stop.
    fn hc_end(&mut self, name: Name, result: R<()>) -> bool {
        self.hc_high = self.hc_high.max(self.arena.checkpoint());
        let steps = self.hc.steps;
        observe!(attr::update(|s| s.steps += steps););
        #[cfg(feature = "profile")]
        {
            use crate::profiler::{Counter, count};
            count(if result.is_ok() { Counter::HcAccept } else { Counter::HcStop }, 1);
            count(Counter::HcSteps, steps);
        }
        if crate::diag::level() >= crate::diag::BASIC {
            STEPS.fetch_add(steps, Relaxed);
        }
        if steps >= step_report() {
            eprintln!("ST {steps} {} {name} @{}", self.hc.heap.values(), self.line);
        }
        let v1_used = self.hc.heap.vals1 - heap::TIER1_VAL;
        if v1_used > self.hc.heap.soft1.saturating_mul(4) {
            self.hc.forget_tier1();
            self.hc.heap.reset_tier1();
        }
        match result {
            Ok(()) => {
                ACCEPTED.fetch_add(1, Relaxed);
                true
            }
            Err(Stop) => {
                STOPPED.fetch_add(1, Relaxed);
                self.h_reset_after_stop();
                false
            }
        }
    }

    #[inline]
    fn hc_names(&self) -> Names {
        self.hc.names.expect("names set at the start of a check")
    }

    // -----------------------------------------------------------------------
    // Values

    #[inline(always)]
    fn h_node(&self, v: V) -> Val {
        debug_assert!(self.hc.heap.valid_value(v));
        // SAFETY: values are only made by `h_v` and `h_reg`, which write them.
        unsafe { (*self.hc.cells.add(v as usize)).val }
    }

    /// What the heap remembers of `v`.
    #[inline(always)]
    fn m(&self, v: V) -> &Memo {
        // SAFETY: as in `h_node`.
        unsafe { &(*self.hc.cells.add(v as usize)).memo }
    }

    #[inline(always)]
    fn m_mut(&mut self, v: V) -> &mut Memo {
        // SAFETY: uniquely owned by this worker; as in `h_node`.
        unsafe { &mut (*self.hc.cells.add(v as usize)).memo }
    }

    /// Stop the current declaration at the next `h_start()` if a pathological
    /// declaration ever approaches the virtual slab ceiling.
    #[cold]
    fn h_hit_hard_limit(&mut self) {
        self.hc.budget = 0;
        self.h_note_limit();
    }

    /// Note that the check gives up for lack of resources: unless it
    /// succeeds in another way, the declaration is undecided, not wrong.
    #[cold]
    #[inline(never)]
    fn h_note_limit(&mut self) {
        self.limit_hit.get_or_insert_with(|| Error::new("kernel resource limit exceeded".into()));
    }

    #[inline]
    fn h_v(&mut self, t: Val) -> V {
        let hash = fingerprint(t);
        let is_t1 = val_is_tier1(t, self.hc.overlay_floor);
        let cells = self.hc.cells;
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        // SAFETY: indices from the index are valid values.
        match ids.find_or_slot(hash, |j| unsafe { (*cells.add(j as usize)).val } == t) {
            Ok(found) => found,
            Err(pos) if is_t1 => self.h_v_new::<true>(t, hash, pos),
            Err(pos) => self.h_v_new::<false>(t, hash, pos),
        }
    }

    #[inline]
    pub(super) fn h_v_const(&mut self, n: Name, ls: Levels) -> V {
        let hash = mix(n.raw() ^ 0x615b_e7ab, ls.raw());
        let cells = self.hc.cells;
        match self.hc.heap.ids0.find_or_slot(hash, |j| {
            matches!(unsafe { (*cells.add(j as usize)).val }, Const(n2, ls2) if n2 == n && ls2 == ls)
        }) {
            Ok(found) => found,
            Err(pos) => self.h_v_new::<false>(Const(n, ls), hash, pos),
        }
    }

    #[inline]
    pub(super) fn h_v_sort(&mut self, u: Univ) -> V {
        let hash = mix(4, u.raw());
        let cells = self.hc.cells;
        match self.hc.heap.ids0.find_or_slot(hash, |j| {
            matches!(unsafe { (*cells.add(j as usize)).val }, Sort(u2) if u2 == u)
        }) {
            Ok(found) => found,
            Err(pos) => self.h_v_new::<false>(Sort(u), hash, pos),
        }
    }

    #[inline]
    fn h_v_local(&mut self, i: u32, ty: V) -> V {
        let hash = mix(i ^ 0x3972_5e09, ty);
        let cells = self.hc.cells;
        match self.hc.heap.ids1.find_or_slot(hash, |j| {
            matches!(unsafe { (*cells.add(j as usize)).val }, Local(i2, ty2) if i2 == i && ty2 == ty)
        }) {
            Ok(found) => found,
            Err(pos) => {
                let id = self.h_v_new::<true>(Local(i, ty), hash, pos);
                self.h_set_ty(id, ty);
                id
            }
        }
    }

    #[inline]
    fn h_v_pi(&mut self, d: V, s: Scope) -> V {
        let hash = mix(fold(d, s.0) ^ 0x172d_7111, s.1);
        let is_t1 = (d & heap::TIER1_VAL) != 0
            || if s.0 & ABS != 0 {
                ((s.1 | (s.0 & !ABS)) & heap::TIER1_VAL) != 0
            } else {
                (s.1 & heap::TIER1_ROW) != 0 || s.0 > self.hc.overlay_floor
            };
        let cells = self.hc.cells;
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        match ids.find_or_slot(hash, |j| {
            matches!(unsafe { (*cells.add(j as usize)).val }, Pi(d2, s2) if d2 == d && s2 == s)
        }) {
            Ok(found) => found,
            Err(pos) if is_t1 => self.h_v_new::<true>(Pi(d, s), hash, pos),
            Err(pos) => self.h_v_new::<false>(Pi(d, s), hash, pos),
        }
    }

    #[inline]
    fn h_v_lam(&mut self, d: V, s: Scope) -> V {
        let hash = mix(fold(d, s.0) ^ 0x537a_dc47, s.1);
        let is_t1 = (d & heap::TIER1_VAL) != 0
            || if s.0 & ABS != 0 {
                ((s.1 | (s.0 & !ABS)) & heap::TIER1_VAL) != 0
            } else {
                (s.1 & heap::TIER1_ROW) != 0 || s.0 > self.hc.overlay_floor
            };
        let cells = self.hc.cells;
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        match ids.find_or_slot(hash, |j| {
            matches!(unsafe { (*cells.add(j as usize)).val }, Lam(d2, s2) if d2 == d && s2 == s)
        }) {
            Ok(found) => found,
            Err(pos) if is_t1 => self.h_v_new::<true>(Lam(d, s), hash, pos),
            Err(pos) => self.h_v_new::<false>(Lam(d, s), hash, pos),
        }
    }

    /// The next value of Tier 1 (`T1`) or 0. Near the end of the slab the
    /// declaration stops at its next step.
    #[inline(always)]
    fn h_new_value<const T1: bool>(&mut self) -> V {
        let id = if T1 { self.hc.heap.alloc_value1() } else { self.hc.heap.alloc_value0() };
        if id >= if T1 { heap::HARD_VALS1 } else { heap::HARD_VALS0 } {
            self.h_hit_hard_limit();
        }
        id
    }

    /// Index the value `id` just written.
    #[inline(always)]
    fn h_index_value<const T1: bool>(&mut self, id: V, hash: u32, pos: usize) {
        let (cells, args) = (self.hc.cells, self.hc.args);
        if T1 {
            let count = self.hc.heap.vals1 - heap::TIER1_VAL;
            self.hc.heap.ids1.insert_at(pos, count, id, hash, |old| Heap::value_hash(cells, args, old));
            if (count & 0xF_FFFF) == 0 {
                self.hc.eval.maybe_grow_for_tier1(count);
            }
        } else {
            let count = self.hc.heap.vals0;
            self.hc.heap.ids0.insert_at(pos, count, id, hash, |old| Heap::value_hash(cells, args, old));
        }
    }

    #[inline(never)]
    fn h_v_new<const T1: bool>(&mut self, t: Val, hash: u32, pos: usize) -> V {
        let id = self.h_new_value::<T1>();
        let (cells, top1, env_top1) = (self.hc.cells, self.hc.top1, self.hc.env_top1);
        if T1 {
            let top = |v: V| -> u32 {
                let idx = if (v & heap::TIER1_VAL) != 0 {
                    (v - heap::TIER1_VAL) + 1
                } else {
                    0
                };
                unsafe { *top1.add(idx as usize) }
            };
            let top_val = match t {
                Local(i, ty) => merge(top(ty), mark(i)),
                App(..) => unreachable!(),
                Proj(_, _, x) => top(x),
                Pi(d, s) | Lam(d, s) => merge(
                    top(d),
                    if s.0 & ABS != 0 {
                        merge(top(s.1), top(s.0 & !ABS))
                    } else {
                        let idx = if (s.1 & heap::TIER1_ROW) != 0 {
                            (s.1 - heap::TIER1_ROW) + 1
                        } else {
                            0
                        };
                        unsafe { *env_top1.add(idx as usize) }
                    },
                ),
                Let(d, x, b) => merge(merge(top(d), top(x)), top(b)),
                _ => 0,
            };
            unsafe {
                *top1.add((id - heap::TIER1_VAL) as usize + 1) = top_val;
            }
        }
        // SAFETY: `id` was freshly allocated below slab capacity.
        unsafe {
            cells.add(id as usize).write(Cell { val: t, memo: Memo::default(), uf: 0 });
        }
        self.h_index_value::<T1>(id, hash, pos);
        observe!(observe::created(t););
        id
    }

    #[inline]
    fn h_app(&mut self, f: V, x: V) -> V {
        if let App(..) = self.h_node(f) {
            return self.h_apps(f, &[x]);
        }
        self.h_reg1(f, x)
    }

    fn h_apps(&mut self, f: V, xs: &[V]) -> V {
        if xs.is_empty() {
            return f;
        }
        if let App(g, ..) = self.h_node(f) {
            let mut args = Args::from_slice(self.h_slice(f));
            for &x in xs {
                args.push(x);
            }
            return self.h_reg(g, args.as_slice());
        }
        self.h_reg(f, xs)
    }

    /// Specialized single-argument application interner (no slice, no loops).
    #[inline(never)]
    fn h_reg1(&mut self, f: V, a0: V) -> V {
        let (hash, is_t1) = app_hash_t1(f, &[a0]);
        let (cells, args) = (self.hc.cells, self.hc.args);
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        let found = ids.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 1) => g == f && unsafe { *args.add(start as usize) } == a0,
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) if is_t1 => self.h_reg_new::<true>(f, &[a0], hash, pos),
            Err(pos) => self.h_reg_new::<false>(f, &[a0], hash, pos),
        }
    }

    /// Specialized two-argument application interner (1 64-bit load + compare).
    #[inline(never)]
    fn h_reg2(&mut self, f: V, a0: V, a1: V) -> V {
        let (hash, is_t1) = app_hash_t1(f, &[a0, a1]);
        let want = u64::from(a0) | (u64::from(a1) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        let found = ids.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 2) => {
                g == f && unsafe { (args.add(start as usize) as *const u64).read_unaligned() } == want
            }
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) if is_t1 => self.h_reg_new::<true>(f, &[a0, a1], hash, pos),
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1], hash, pos),
        }
    }

    /// Specialized three-argument application interner (no slice, no loops).
    #[inline(never)]
    fn h_reg3(&mut self, f: V, a0: V, a1: V, a2: V) -> V {
        let (hash, is_t1) = app_hash_t1(f, &[a0, a1, a2]);
        let want01 = u64::from(a0) | (u64::from(a1) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        let found = ids.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 3) => {
                g == f
                    && unsafe {
                        let p = args.add(start as usize);
                        (p as *const u64).read_unaligned() == want01 && *p.add(2) == a2
                    }
            }
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) if is_t1 => self.h_reg_new::<true>(f, &[a0, a1, a2], hash, pos),
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1, a2], hash, pos),
        }
    }

    /// Specialized four-argument application interner (2 64-bit loads + compares).
    #[inline(never)]
    fn h_reg4(&mut self, f: V, a0: V, a1: V, a2: V, a3: V) -> V {
        let (hash, is_t1) = app_hash_t1(f, &[a0, a1, a2, a3]);
        let want01 = u64::from(a0) | (u64::from(a1) << 32);
        let want23 = u64::from(a2) | (u64::from(a3) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        let found = ids.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 4) => {
                g == f
                    && unsafe {
                        let p = args.add(start as usize);
                        (p as *const u64).read_unaligned() == want01
                            && (p.add(2) as *const u64).read_unaligned() == want23
                    }
            }
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) if is_t1 => self.h_reg_new::<true>(f, &[a0, a1, a2, a3], hash, pos),
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1, a2, a3], hash, pos),
        }
    }

    /// Specialized Tier-0 (closed) 1..4-argument application interners.
    #[inline(never)]
    fn h_reg0_1(&mut self, f: V, a0: V) -> V {
        let hash = app_hash_t1(f, &[a0]).0;
        let (cells, args) = (self.hc.cells, self.hc.args);
        match self.hc.heap.ids0.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 1) => g == f && unsafe { *args.add(start as usize) } == a0,
            _ => false,
        }) {
            Ok(id) => id,
            Err(pos) => self.h_reg_new::<false>(f, &[a0], hash, pos),
        }
    }

    #[inline(never)]
    fn h_reg0_2(&mut self, f: V, a0: V, a1: V) -> V {
        let hash = app_hash_t1(f, &[a0, a1]).0;
        let want = u64::from(a0) | (u64::from(a1) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        match self.hc.heap.ids0.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 2) => {
                g == f && unsafe { (args.add(start as usize) as *const u64).read_unaligned() } == want
            }
            _ => false,
        }) {
            Ok(id) => id,
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1], hash, pos),
        }
    }

    #[inline(never)]
    fn h_reg0_3(&mut self, f: V, a0: V, a1: V, a2: V) -> V {
        let hash = app_hash_t1(f, &[a0, a1, a2]).0;
        let want01 = u64::from(a0) | (u64::from(a1) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        match self.hc.heap.ids0.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 3) => {
                g == f
                    && unsafe {
                        let p = args.add(start as usize);
                        (p as *const u64).read_unaligned() == want01 && *p.add(2) == a2
                    }
            }
            _ => false,
        }) {
            Ok(id) => id,
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1, a2], hash, pos),
        }
    }

    #[inline(never)]
    fn h_reg0_4(&mut self, f: V, a0: V, a1: V, a2: V, a3: V) -> V {
        let hash = app_hash_t1(f, &[a0, a1, a2, a3]).0;
        let want01 = u64::from(a0) | (u64::from(a1) << 32);
        let want23 = u64::from(a2) | (u64::from(a3) << 32);
        let (cells, args) = (self.hc.cells, self.hc.args);
        match self.hc.heap.ids0.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, 4) => {
                g == f
                    && unsafe {
                        let p = args.add(start as usize);
                        (p as *const u64).read_unaligned() == want01
                            && (p.add(2) as *const u64).read_unaligned() == want23
                    }
            }
            _ => false,
        }) {
            Ok(id) => id,
            Err(pos) => self.h_reg_new::<false>(f, &[a0, a1, a2, a3], hash, pos),
        }
    }

    /// Intern a guaranteed-Tier-0 (`top == 0`) application of a non-application head.
    #[inline]
    fn h_reg0(&mut self, f: V, xs: &[V]) -> V {
        debug_assert!((f & heap::TIER1_VAL) == 0);
        let (hash, is_t1) = app_hash_t1(f, xs);
        debug_assert!(!is_t1);
        let n = xs.len() as u32;
        let (cells, args) = (self.hc.cells, self.hc.args);
        let found = self.hc.heap.ids0.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, len) => {
                g == f
                    && len == n
                    && same_args(xs, unsafe {
                        std::slice::from_raw_parts(args.add(start as usize), n as usize)
                    })
            }
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) => self.h_reg_new::<false>(f, xs, hash, pos),
        }
    }

    #[inline]
    fn h_apps0(&mut self, f: V, xs: &[V]) -> V {
        if xs.is_empty() {
            return f;
        }
        if let App(g, ..) = self.h_node(f) {
            let mut args = Args::from_slice(self.h_slice(f));
            for &x in xs {
                args.push(x);
            }
            return self.h_reg0(g, args.as_slice());
        }
        self.h_reg0(f, xs)
    }

    /// Intern an application of a non-application head.
    #[inline]
    fn h_reg(&mut self, f: V, xs: &[V]) -> V {
        let (hash, is_t1) = app_hash_t1(f, xs);
        let n = xs.len() as u32;
        let (cells, args) = (self.hc.cells, self.hc.args);
        let ids = if is_t1 { &self.hc.heap.ids1 } else { &self.hc.heap.ids0 };
        // SAFETY: indices from the index are valid values, whose arguments
        // were written before them.
        let found = ids.find_or_slot(hash, |j| match unsafe { (*cells.add(j as usize)).val } {
            App(g, start, len) => {
                g == f
                    && len == n
                    && same_args(xs, unsafe {
                        std::slice::from_raw_parts(args.add(start as usize), n as usize)
                    })
            }
            _ => false,
        });
        match found {
            Ok(id) => id,
            Err(pos) if is_t1 => self.h_reg_new::<true>(f, xs, hash, pos),
            Err(pos) => self.h_reg_new::<false>(f, xs, hash, pos),
        }
    }

    #[inline(never)]
    fn h_reg_new<const T1: bool>(&mut self, f: V, xs: &[V], hash: u32, pos: usize) -> V {
        let n = u32::try_from(xs.len()).expect("application arity");
        let id = self.h_new_value::<T1>();
        let start = if T1 { self.hc.heap.alloc_args1(n) } else { self.hc.heap.alloc_args0(n) };
        if start >= if T1 { heap::HARD_ARGS1 } else { heap::HARD_ARGS0 } {
            self.h_hit_hard_limit();
        }
        let (cells, top1, args) = (self.hc.cells, self.hc.top1, self.hc.args);
        if T1 {
            let top = |v: V| -> u32 {
                let idx = if (v & heap::TIER1_VAL) != 0 {
                    (v - heap::TIER1_VAL) + 1
                } else {
                    0
                };
                unsafe { *top1.add(idx as usize) }
            };
            let mut t = top(f);
            for (i, &x) in xs.iter().enumerate() {
                t = merge(t, top(x));
                // SAFETY: `start..start+n` were freshly allocated.
                unsafe { *args.add(start as usize + i) = x };
            }
            unsafe {
                *top1.add((id - heap::TIER1_VAL) as usize + 1) = t;
            }
        } else {
            // SAFETY: as above. Few arguments are copied without a call.
            unsafe {
                let to = args.add(start as usize);
                match *xs {
                    [a] => *to = a,
                    [a, b] => to.cast::<[V; 2]>().write([a, b]),
                    [a, b, c] => to.cast::<[V; 3]>().write([a, b, c]),
                    [a, b, c, d] => to.cast::<[V; 4]>().write([a, b, c, d]),
                    _ => std::ptr::copy_nonoverlapping(xs.as_ptr(), to, xs.len()),
                }
            }
        }
        // SAFETY: `id` was freshly allocated.
        unsafe {
            cells.add(id as usize).write(Cell {
                val: App(f, start, n),
                memo: Memo::default(),
                uf: 0,
            });
        }
        self.h_index_value::<T1>(id, hash, pos);
        observe!(observe::created(self.h_node(id)); attr::size("args", xs.len()););
        id
    }

    /// A local that occurs nowhere else in the heap.
    fn h_local(&mut self, ty: V) -> V {
        let unique = self.hc.heap.unique();
        if unique >= ABS {
            self.h_hit_hard_limit();
        }
        self.h_v_local(ABS | unique, ty)
    }

    #[inline(always)]
    fn h_top(&self, v: V) -> u32 {
        // Top is eager: slot 0 holds 0 for all Tier 0 values (branchless cmov).
        hc_count!(Counter::TopHit);
        let idx = if (v & heap::TIER1_VAL) != 0 {
            (v - heap::TIER1_VAL) + 1
        } else {
            0
        };
        unsafe { *self.hc.top1.add(idx as usize) }
    }

    #[inline(always)]
    fn h_row_top(&self, env: Env) -> u32 {
        let idx = if (env & heap::TIER1_ROW) != 0 {
            (env - heap::TIER1_ROW) + 1
        } else {
            0
        };
        unsafe { *self.hc.env_top1.add(idx as usize) }
    }

    /// The memoized type of `v` (0 if none; with `ABS`, for conversion
    /// only).
    #[inline(always)]
    pub(super) fn h_memo_ty(&self, v: V) -> V {
        self.m(v).ty
    }

    /// Record `t` as the checked type of `v`. Never store a Tier 1 value on a
    /// Tier 0 memo so Tier 0 stays self-contained across Tier 1 resets.
    #[inline(always)]
    pub(super) fn h_set_ty(&mut self, v: V, t: V) {
        if (v & heap::TIER1_VAL) != 0 || (t & heap::TIER1_VAL) == 0 {
            self.m_mut(v).ty = t;
        }
    }

    /// Record `t` as a type of `v` for conversion only, unless one is known.
    #[inline(always)]
    pub(super) fn h_set_ty_for_conversion(&mut self, v: V, t: V) {
        if (v & heap::TIER1_VAL) != 0 || (t & heap::TIER1_VAL) == 0 {
            let m = self.m_mut(v);
            if m.ty == 0 {
                m.ty = t | ABS;
            }
        }
    }

    /// The memoized weak head normal form of `v` (0 if none).
    #[inline(always)]
    pub(super) fn h_memo_wh(&self, v: V) -> V {
        let word = if self.m(v).core & SIDE != 0 {
            if (v & heap::TIER1_VAL) != 0 {
                self.hc.heap.wh1.get(v)
            } else {
                self.hc.heap.wh0.get(v)
            }
        } else {
            0
        };
        hc_count!(if word != 0 { Counter::WhHit } else { Counter::WhMiss });
        word
    }

    pub(super) fn h_set_wh(&mut self, v: V, r: V) {
        if v != r {
            self.hc.heap.uf_union(v, r);
        }
        if self.hc.derive.deriving && (v & heap::TIER1_VAL) != 0 {
            return; // Reduction stops early in derivations (`h_delta`).
        }
        if (v & heap::TIER1_VAL) != 0 {
            if self.hc.heap.wh1.insert(v, r) {
                self.m_mut(v).core |= SIDE;
            }
        } else if (r & heap::TIER1_VAL) == 0 && self.hc.heap.wh0.insert(v, r) {
            self.m_mut(v).core |= SIDE;
        }
    }

    #[inline(always)]
    pub(super) fn h_memo_core(&self, v: V) -> V {
        let word = self.m(v).core & !SIDE;
        hc_count!(if word != 0 { Counter::CoreHit } else { Counter::CoreMiss });
        word
    }

    pub(super) fn h_set_core(&mut self, v: V, c: V) {
        if v != c {
            self.hc.heap.uf_union(v, c);
        }
        if self.hc.derive.deriving && (v & heap::TIER1_VAL) != 0 {
            return; // Reduction stops early in derivations (`h_delta`).
        }
        if (v & heap::TIER1_VAL) != 0 || (c & heap::TIER1_VAL) == 0 {
            let m = self.m_mut(v);
            if m.core & !SIDE == 0 {
                m.core |= c;
            }
        }
    }

    #[inline(always)]
    pub(super) fn h_memo_delta(&self, v: V) -> V {
        let word = self.m(v).delta & !SIDE;
        hc_count!(if word != 0 { Counter::DeltaHit } else { Counter::DeltaMiss });
        word
    }

    pub(super) fn h_set_delta(&mut self, v: V, d: V) {
        if v != d {
            self.hc.heap.uf_union(v, d);
        }
        if (v & heap::TIER1_VAL) != 0 || (d & heap::TIER1_VAL) == 0 {
            let m = self.m_mut(v);
            if m.delta & !SIDE == 0 {
                m.delta |= d;
            }
        }
    }

    #[inline(always)]
    fn h_scope_top(&self, s: Scope) -> u32 {
        if s.0 & ABS != 0 {
            merge(self.h_top(s.1), self.h_top(s.0 & !ABS))
        } else {
            self.h_row_top(s.1)
        }
    }

    /// Argument `i` of the heap's argument lists.
    #[inline(always)]
    fn h_arg(&self, i: usize) -> V {
        // SAFETY: callers index a published application's arguments.
        unsafe { *self.hc.args.add(i) }
    }

    /// An environment row.
    #[inline(always)]
    fn h_row(&self, env: Env) -> &Binding {
        debug_assert!(self.hc.heap.valid_row(env));
        // SAFETY: rows are only made by `h_push` and `h_root`, which
        // publish them written.
        unsafe { &*self.hc.env.add(env as usize) }
    }

    /// The number of the universe substitution of `env`.
    #[inline(always)]
    fn h_sub(&self, env: Env) -> u32 {
        let sub = self.h_row(env).sub_tag();
        if sub == Binding::WIDE_SUB { self.hc.heap.wide_sub(env) } else { sub }
    }

    /// A local of type `domain` that does not occur in `top`: the same one
    /// every time, so that opening the same binder gives the same body.
    #[inline]
    fn h_eigen(&mut self, domain: V, top: u32) -> V {
        let used = merge(top, self.h_top(domain));
        self.h_v_local(fresh(used, domain), domain)
    }

    fn h_abstract_pi(&mut self, x: V, b: V) -> V {
        let Local(_, ty) = self.h_node(x) else {
            unreachable!()
        };
        self.h_v_pi(ty, Scope(ABS | x, b))
    }

    #[inline(always)]
    fn h_head(&self, v: V) -> V {
        match self.h_node(v) {
            App(f, ..) => f,
            _ => v,
        }
    }

    #[inline(always)]
    fn h_slice(&self, v: V) -> &[V] {
        match self.h_node(v) {
            App(_, start, len) => {
                // SAFETY: `v` is a valid value whose arguments were written.
                unsafe { std::slice::from_raw_parts(self.hc.args.add(start as usize), len as usize) }
            }
            _ => &[],
        }
    }

    #[inline]
    fn h_args_of(&self, v: V) -> Args {
        Args::from_slice(self.h_slice(v))
    }

    #[inline(always)]
    fn h_start(&mut self) -> R<()> {
        self.hc.steps += 1;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            if self.hc.steps >= self.hc.budget || self.hc.depth >= DEPTH_LIMIT {
                observe!(attr::trace(|| serde_json::json!({
                    "event":"stop", "step":self.hc.steps, "budget":self.hc.budget,
                    "depth":self.hc.depth, "result":"stop",
                    "reason":if self.hc.steps >= self.hc.budget { "budget" } else { "depth" }
                })););
                if self.hc.depth >= DEPTH_LIMIT {
                    self.h_note_limit();
                }
                stop!();
            }
            self.hc.depth += 1;
        }
        #[cfg(not(any(feature = "profile", feature = "attribution")))]
        if self.hc.steps >= self.hc.budget {
            stop!();
        }
        Ok(())
    }

    #[inline(always)]
    fn h_finish(&mut self) {
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth -= 1;
        }
    }

    // -----------------------------------------------------------------------
    // Universes

    fn h_univ(&mut self, u: Univ, sub: u32) -> R<Univ> {
        if !u.has_param() {
            return Ok(u);
        }
        if let Some(raw) = self.hc.univ_done.get(u.raw(), sub) {
            hc_count!(Counter::UnivDoneHit);
            return Ok(Univ::from_raw(raw));
        }
        hc_count!(Counter::UnivDoneMiss);
        let (params, levels) = self.hc.heap.sub(sub);
        let Some(r) = subst_univ(u, params.as_slice(), levels.as_slice()) else {
            stop!();
        };
        self.hc.univ_done.put(u.raw(), sub, r.raw());
        Ok(r)
    }

    fn h_levels(&mut self, ls: Levels, sub: u32) -> R<Levels> {
        if !ls.has_param() {
            return Ok(ls);
        }
        if let Some(raw) = self.hc.levels_done.get(ls.raw(), sub) {
            hc_count!(Counter::LevelsDoneHit);
            return Ok(Levels::from_raw(raw));
        }
        hc_count!(Counter::LevelsDoneMiss);
        let slice = ls.as_slice();
        let r = if slice.len() <= 8 {
            let mut buf = [Univ::ZERO; 8];
            for (i, &u) in slice.iter().enumerate() {
                buf[i] = self.h_univ(u, sub)?;
            }
            Levels::from_univs(&buf[..slice.len()])
        } else {
            let mut out = Vec::with_capacity(slice.len());
            for &u in slice {
                out.push(self.h_univ(u, sub)?);
            }
            Levels::from_univs(&out)
        };
        self.hc.levels_done.put(ls.raw(), sub, r.raw());
        Ok(r)
    }

    fn h_univ_eq(&mut self, a: Univ, b: Univ) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let key = if a.raw() < b.raw() { (a, b) } else { (b, a) };
        if let Some(&r) = lookup!("univ_eq", UnivEqHit, UnivEqMiss, self.hc.univ_eq, &key) {
            return Ok(r);
        }
        let r = match self.level_eq(a, b) {
            Ok(r) => r,
            Err(limit) => {
                self.limit_hit.get_or_insert(limit);
                stop!();
            }
        };
        self.hc.univ_eq.insert(key, r);
        Ok(r)
    }

    fn h_same_levels(&mut self, a: Levels, b: Levels) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let (x, y) = (a.as_slice(), b.as_slice());
        if x.len() != y.len() {
            return Ok(false);
        }
        for i in 0..x.len() {
            if !self.h_univ_eq(x[i], y[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a level is zero for every value of its parameters.
    fn h_zero(&mut self, u: Univ) -> R<bool> {
        if u.is_zero() {
            return Ok(true);
        }
        self.h_univ_eq(u, Univ::ZERO)
    }

    /// The canonical universe parameters of a declaration with `n`.
    fn h_canonical(&mut self, n: usize) -> Levels {
        if let Some(&levels) = self.hc.canon_lists.get(n) {
            return levels;
        }
        while self.hc.canon.len() < n {
            let name = Name::new(&format!("{RESERVED}{}", self.hc.canon.len()));
            self.hc.canon.push(Univ::param(name));
        }
        if n > 16 {
            return Levels::from_univs(&self.hc.canon[..n]);
        }
        for k in self.hc.canon_lists.len()..=n {
            self.hc.canon_lists.push(Levels::from_univs(&self.hc.canon[..k]));
        }
        self.hc.canon_lists[n]
    }

    // -----------------------------------------------------------------------
    // Environments

    #[inline(always)]
    fn h_root(&mut self, params: Params, levels: Levels) -> Env {
        let env = self.hc.heap.root_for(params, levels);
        if env >= heap::HARD_ROWS0 {
            self.h_hit_hard_limit();
        }
        env
    }

    /// The root row of `env`: its universe substitution without variables.
    #[inline(always)]
    fn h_root_row(&self, env: Env) -> Env {
        self.hc.heap.root_row(env, self.h_row(env).sub_tag())
    }

    #[inline(always)]
    fn h_push(&mut self, env: Env, x: V) -> Env {
        // Most pushes find their row: look it up without the work of
        // making one.
        if x == PLACEHOLDER {
            let found = self.h_row(env).pad;
            if found != 0 {
                return found;
            }
            let is_t1 = (env & heap::TIER1_ROW) != 0;
            return if is_t1 {
                self.h_push_new::<true>(env, x, 0, 0)
            } else {
                self.h_push_new::<false>(env, x, 0, 0)
            };
        }
        let is_t1 = ((env & heap::TIER1_ROW) != 0) | ((x & heap::TIER1_VAL) != 0);
        let hash = row_hash(x, env);
        match self.hc.heap.find_row_or_slot(x, env, hash, is_t1) {
            Ok(found) => found,
            Err(pos) if is_t1 => self.h_push_new::<true>(env, x, hash, pos),
            Err(pos) => self.h_push_new::<false>(env, x, hash, pos),
        }
    }

    #[inline(never)]
    fn h_push_new<const T1: bool>(&mut self, env: Env, x: V, hash: u32, pos: usize) -> Env {
        let id = if T1 { self.hc.heap.alloc_row1() } else { self.hc.heap.alloc_row0() };
        if id >= if T1 { heap::HARD_ROWS1 } else { heap::HARD_ROWS0 } {
            self.h_hit_hard_limit();
        }
        let rows = self.hc.env;
        let top1 = self.hc.top1;
        let env_top1 = self.hc.env_top1;
        // SAFETY: `env` is a valid row, `x` a valid value, `id < MAX_ROWS`.
        unsafe {
            let parent = &mut *rows.add(env as usize);
            let anc1 = parent.parent();
            let anc3 = (*rows.add(anc1 as usize)).anc1;
            if T1 {
                let p_idx = if (env & heap::TIER1_ROW) != 0 {
                    (env - heap::TIER1_ROW) + 1
                } else {
                    0
                };
                let x_idx = if (x & heap::TIER1_VAL) != 0 {
                    (x - heap::TIER1_VAL) + 1
                } else {
                    0
                };
                let top_val = merge(*env_top1.add(p_idx as usize), *top1.add(x_idx as usize));
                *env_top1.add((id - heap::TIER1_ROW) as usize + 1) = top_val;
            }
            let b = Binding::new(x, env, anc1, anc3, parent.sub_tag());
            rows.add(id as usize).write(b);
            if x == PLACEHOLDER {
                parent.pad = id;
            }
        }
        if x != PLACEHOLDER {
            let eids = if T1 { &mut self.hc.heap.eids1 } else { &mut self.hc.heap.eids0 };
            eids.insert_at(pos, id, hash, rows);
        }
        observe!(attr::binding_depth(|| {
            let mut depth = 0;
            let mut row = *self.h_row(id);
            while row.slot() != 0 {
                depth += 1;
                row = *self.h_row(row.parent());
            }
            depth
        }););
        id
    }

    /// The environment of `body` under a binder bound to `x`.
    #[inline(always)]
    fn h_extend(&mut self, env: Env, x: V, body: ExprId) -> Env {
        let meta = self.arena.meta_of(body);
        let mask = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        if mask == 0 {
            if env == 0 || (meta & crate::arena::interner::UNIV_PARAM_BIT) == 0 {
                return 0;
            }
            self.h_root_row(env)
        } else if mask & 1 == 0 {
            self.h_push(env, PLACEHOLDER)
        } else {
            self.h_push(env, x)
        }
    }

    fn h_inst(&mut self, s: Scope, arg: V) -> R<V> {
        if s.0 & ABS != 0 {
            return self.h_replace(s.1, s.0 & !ABS, arg);
        }
        let body = expr(s.0);
        let env = self.h_extend(s.1, arg, body);
        self.h_eval(body, env)
    }

    #[inline(always)]
    fn h_outer(&self, mut env: Env, mut n: u32) -> Env {
        // Which of the last steps are taken is not predictable: read each row
        // they may start from (any `env` has one) and choose.
        while n >= 8 {
            env = self.h_row(env).anc3();
            n -= 4;
        }
        env = std::hint::select_unpredictable(n & 4 != 0, self.h_row(env).anc3(), env);
        env = std::hint::select_unpredictable(n & 2 != 0, self.h_row(env).anc1, env);
        std::hint::select_unpredictable(n & 1 != 0, self.h_row(env).parent(), env)
    }

    #[inline(always)]
    fn h_slot(&self, mut env: Env, mut n: u32) -> R<V> {
        // A walk past the outermost binder reaches a root (slot 0), which
        // links to itself; stopping there bounds the walk by the depth.
        while n >= 4 {
            let row = *self.h_row(env);
            if row.slot() == 0 {
                stop!();
            }
            env = row.anc3();
            n -= 4;
        }
        if n >= 2 {
            let row = *self.h_row(env);
            if row.slot() == 0 {
                stop!();
            }
            env = row.anc1;
            n -= 2;
        }
        if n == 1 {
            let row = *self.h_row(env);
            if row.slot() == 0 {
                stop!();
            }
            env = row.parent();
        }
        let v = (*self.h_row(env)).slot();
        if v == 0 {
            stop!();
        }
        Ok(v)
    }

    #[inline(always)]
    fn h_free_fast(&self, e: ExprId) -> Option<u128> {
        let meta = self.arena.meta_of(e);
        let small = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        if small & crate::arena::interner::BVAR_MASK_OVERFLOW == 0 {
            return Some(u128::from(small));
        }
        if (meta & crate::arena::interner::IS_BVAR_BIT) != 0 {
            let word = self.arena.word(e);
            let idx = if let Some(i) = crate::arena::packed::as_bvar(word) {
                i
            } else if let Node::Bvar(i) = self.arena.unpack_word(e, word) {
                i as u64
            } else {
                unreachable!()
            };
            return Some(if idx < 127 { 1u128 << idx } else { u128::MAX });
        }
        None
    }

    #[inline(always)]
    fn h_free_bound(&self, e: ExprId) -> u128 {
        let meta = self.arena.meta_of(e);
        if (meta & crate::arena::interner::BVAR_MASK_OVERFLOW) != 0 {
            u128::MAX
        } else {
            u128::from(meta & crate::arena::interner::BVAR_MASK_ALL_BITS)
        }
    }

    /// The exact free bound variables of `e` below 127 (or a sound conservative
    /// superset bounded by `bv` when the traversal budget runs out), computed
    /// iteratively with no depth cutoff and zero poisoning of `FreeCache`.
    /// Caller has already ruled out non-overflow, `IS_BVAR_BIT`, `bv == BVAR_SAT`,
    /// and that its exact 59-bit mask is incomplete.
    fn h_free_mask(&mut self, root: ExprId) -> u128 {
        let root_raw = root.raw();
        if root_raw != 0 {
            if let Some(m) = self.hc.free.get(root_raw) {
                hc_count!(Counter::FreeHit);
                return m;
            }
            hc_count!(Counter::FreeMiss);
        }
        if self.hc.free_budget == 0 {
            return self.h_free_bound(root);
        }
        self.hc.free_budget -= 1;

        #[inline(always)]
        fn apply_shift(m: u128, shift: bool) -> u128 {
            if !shift || m == u128::MAX { m } else { m >> 1 }
        }

        let make_frame = |arena: &crate::kernel::Arena, e: ExprId, shift_out: bool| -> (FreeFrame, Option<(ExprId, bool)>) {
            let meta = arena.meta_of(e);
            let bound = if (meta & crate::arena::interner::BVAR_MASK_OVERFLOW) != 0 {
                u128::MAX
            } else {
                u128::from(meta & crate::arena::interner::BVAR_MASK_ALL_BITS)
            };
            let word = arena.word(e);
            let (acc, c0, c1, c2) = match word >> 62 {
                0 => {
                    let (f, a) = crate::arena::packed::as_app(word).unwrap();
                    (0, Some((f, false)), Some((a, false)), None)
                }
                1 => {
                    let (d, b) = crate::arena::packed::as_lam(word).unwrap();
                    (0, Some((d, false)), Some((b, true)), None)
                }
                2 => {
                    let (d, b) = crate::arena::packed::as_pi(word).unwrap();
                    (0, Some((d, false)), Some((b, true)), None)
                }
                _ => match arena.unpack_word(e, word) {
                    Node::Bvar(b) => {
                        let m = if b < 127 { 1u128 << b } else { u128::MAX };
                        (m, None, None, None)
                    }
                    Node::Proj(_, _, x) => (0, Some((x, false)), None, None),
                    Node::Let(t, x, b) => (0, Some((t, false)), Some((x, false)), Some((b, true))),
                    _ => (0, None, None, None),
                },
            };
            (
                FreeFrame {
                    e,
                    bound,
                    acc,
                    c1,
                    c2,
                    next: 0,
                    exact: true,
                    shift_out,
                },
                c0,
            )
        };

        let mut stack = std::mem::take(&mut self.hc.free_stack);
        stack.clear();
        let (f0, mut pending) = make_frame(&self.arena, root, false);
        stack.push(f0);

        let result = loop {
            if let Some((child, shift)) = pending.take() {
                let top = stack.last_mut().unwrap();
                // If `acc` already covers `bound` exactly (or is `u128::MAX`),
                // remaining children cannot change `acc & bound`.
                if (top.acc & top.bound) == top.bound {
                    continue;
                }
                if let Some(m) = self.h_free_fast(child) {
                    top.acc |= apply_shift(m, shift);
                    continue;
                }
                let craw = child.raw();
                if craw != 0 {
                    if let Some(m) = self.hc.free.get(craw) {
                        hc_count!(Counter::FreeHit);
                        top.acc |= apply_shift(m, shift);
                        continue;
                    }
                    hc_count!(Counter::FreeMiss);
                }
                if self.hc.free_budget == 0 {
                    let cb = self.h_free_bound(child);
                    top.acc |= apply_shift(cb, shift);
                    top.exact = false;
                    continue;
                }
                self.hc.free_budget -= 1;
                let (nf, nc0) = make_frame(&self.arena, child, shift);
                stack.push(nf);
                pending = nc0;
                continue;
            }

            let top = stack.last_mut().unwrap();
            if (top.acc & top.bound) != top.bound {
                if top.next == 0 {
                    top.next = 1;
                    if let Some(c) = top.c1 {
                        pending = Some(c);
                        continue;
                    }
                }
                if top.next == 1 {
                    top.next = 2;
                    if let Some(c) = top.c2 {
                        pending = Some(c);
                        continue;
                    }
                }
            }

            let done = stack.pop().unwrap();
            let mask = done.acc & done.bound;
            if done.exact {
                let raw = done.e.raw();
                if raw != 0 {
                    self.hc.free.put(raw, mask);
                    self.hc.free_high = self.hc.free_high.max(raw as usize);
                }
            }
            if let Some(parent) = stack.last_mut() {
                parent.acc |= apply_shift(mask, done.shift_out);
                parent.exact &= done.exact;
            } else {
                break mask;
            }
        };

        self.hc.free_stack = stack;
        result
    }

    /// The closure of a binder body: the environment cut down to the slots
    /// the body reads, so that equal closures are the same value.
    fn h_capture(&mut self, b: ExprId, env: Env) -> R<Scope> {
        if b.raw() >= ABS {
            stop!();
        }
        if env == 0 {
            return Ok(Scope(b.raw(), 0));
        }
        let meta = self.arena.meta_of(b);
        let needs = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        let overflow = (needs & crate::arena::interner::BVAR_MASK_OVERFLOW) != 0;
        let open = (meta & crate::arena::interner::UNIV_PARAM_BIT) != 0;
        if needs < 2 && !open {
            return Ok(Scope(b.raw(), 0));
        }
        if self.h_row(env).slot() == 0 {
            return Ok(Scope(b.raw(), if open { env } else { 0 }));
        }
        let scope = if open { self.h_root_row(env) } else { 0 };
        if needs < 2 {
            return Ok(Scope(b.raw(), scope));
        }
        if !overflow {
            let fields = needs >> 1;
            if fields == 0 {
                return Ok(Scope(b.raw(), scope));
            }
            return self.h_capture_mask32(b, env, scope, fields);
        }
        let mask = if (meta & crate::arena::interner::IS_BVAR_BIT) != 0 {
            let word = self.arena.word(b);
            let idx = if let Some(i) = crate::arena::packed::as_bvar(word) {
                i
            } else if let Node::Bvar(i) = self.arena.unpack_word(b, word) {
                i as u64
            } else {
                unreachable!()
            };
            if idx < 127 { 1u128 << idx } else { u128::MAX }
        } else {
            self.hc.free_budget = free_budget_limit();
            self.h_free_mask(b)
        };
        if mask == u128::MAX {
            return Ok(Scope(b.raw(), env));
        }
        self.h_capture_mask128(b, env, scope, mask >> 1)
    }

    /// Single-pass `u32` closure capture using sparse `trailing_zeros` + `h_outer`
    /// jumps (skips zero-bit runs 4 rows per load instead of walking 1 by 1).
    #[inline]
    fn h_capture_mask32(&mut self, e: ExprId, env: Env, root: Env, fields: u32) -> R<Scope> {
        debug_assert!(fields != 0);
        if fields == 1 {
            let row = *self.h_row(env);
            let v = row.slot();
            if v == 0 {
                stop!();
            }
            if row.parent() == root {
                return Ok(Scope(e.raw(), env));
            }
            return Ok(Scope(e.raw(), self.h_push(root, v)));
        }
        let mut slots = [std::mem::MaybeUninit::<(V, u32)>::uninit(); 32];
        let mut count = 0usize;
        let mut old = env;
        let mut rem = fields;
        // The row `keep` of slot `keep_at`, below which no bound slot was
        // left out: if the walk ends at `root`, it is part of the result.
        let (mut keep, mut keep_at) = (env, 0);
        while rem != 0 {
            let tz = rem.trailing_zeros();
            if tz != 0 {
                let mut unchanged = tz <= 4;
                if unchanged {
                    for _ in 0..tz {
                        let r = *self.h_row(old);
                        unchanged &= r.slot() == PLACEHOLDER;
                        old = r.parent();
                    }
                } else {
                    old = self.h_outer(old, tz);
                }
                if !unchanged {
                    (keep, keep_at) = (old, count);
                }
                rem >>= tz;
            }
            let row = *self.h_row(old);
            let v = row.slot();
            if v == 0 {
                stop!();
            }
            slots[count].write((v, tz));
            count += 1;
            old = row.parent();
            rem >>= 1;
        }
        let mut scope = root;
        if old == root {
            scope = keep;
            if keep != env {
                // SAFETY: `keep_at < count`, as a slot follows every gap.
                let (_, tz) = unsafe { slots[keep_at].assume_init() };
                for _ in 0..tz {
                    scope = self.h_push(scope, PLACEHOLDER);
                }
            }
            count = keep_at;
        }
        for idx in (0..count).rev() {
            let (v, tz) = unsafe { slots[idx].assume_init() };
            scope = self.h_push(scope, v);
            for _ in 0..tz {
                scope = self.h_push(scope, PLACEHOLDER);
            }
        }
        Ok(Scope(e.raw(), scope))
    }

    fn h_capture_mask128(&mut self, e: ExprId, env: Env, root: Env, fields: u128) -> R<Scope> {
        if fields == 0 {
            return Ok(Scope(e.raw(), root));
        }
        let mut slots = [std::mem::MaybeUninit::<(V, u32)>::uninit(); 128];
        let mut count = 0usize;
        let mut old = env;
        let mut rem = fields;
        let mut all_pad = true;
        while rem != 0 {
            let tz = rem.trailing_zeros();
            if tz != 0 {
                if all_pad && tz <= 4 {
                    for _ in 0..tz {
                        let r = *self.h_row(old);
                        if r.slot() != PLACEHOLDER {
                            all_pad = false;
                        }
                        old = r.parent();
                    }
                } else {
                    all_pad = false;
                    old = self.h_outer(old, tz);
                }
                rem >>= tz;
            }
            let row = *self.h_row(old);
            let v = row.slot();
            if v == 0 {
                stop!();
            }
            slots[count].write((v, tz));
            count += 1;
            old = row.parent();
            rem >>= 1;
        }
        if old == root && all_pad {
            return Ok(Scope(e.raw(), env));
        }
        let mut scope = root;
        for idx in (0..count).rev() {
            let (v, tz) = unsafe { slots[idx].assume_init() };
            scope = self.h_push(scope, v);
            for _ in 0..tz {
                scope = self.h_push(scope, PLACEHOLDER);
            }
        }
        Ok(Scope(e.raw(), scope))
    }

    /// Evaluate `body` under `base_env` extended with `args` (oldest first,
    /// `args[len - 1]` = `Bvar(0)`), using `body`'s exact `bvar_mask` to skip
    /// unused arguments and even `base_env` when `body` only reads `args`.
    pub(super) fn h_eval_with_args(&mut self, base_env: Env, args: &[V], body: ExprId) -> R<V> {
        let k = args.len();
        if k == 0 {
            return self.h_eval(body, base_env);
        }
        let meta = self.arena.meta_of(body);
        if (meta & crate::arena::interner::IS_BVAR_BIT) != 0 {
            let idx = if (meta & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
                u64::from((meta & crate::arena::interner::BVAR_MASK_ALL_BITS).trailing_zeros())
            } else {
                let word = self.arena.word(body);
                if let Some(i) = crate::arena::packed::as_bvar(word) {
                    i
                } else if let Node::Bvar(i) = self.arena.unpack_word(body, word) {
                    i as u64
                } else {
                    unreachable!()
                }
            };
            return if idx < k as u64 {
                Ok(args[k - 1 - idx as usize])
            } else {
                self.h_slot(base_env, u32::try_from(idx - k as u64).map_err(|_| Stop)?)
            };
        }
        let mask = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        if mask == 0 {
            let env = if (meta & crate::arena::interner::UNIV_PARAM_BIT) != 0 && base_env != 0 {
                self.h_root_row(base_env)
            } else {
                0
            };
            return self.h_eval(body, env);
        }
        let mut env = if (mask & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
            let hi = (31 - mask.leading_zeros()) as usize;
            if hi < k {
                let tz = mask.trailing_zeros() as usize;
                let mut key = if (meta & crate::arena::interner::UNIV_PARAM_BIT) != 0 && base_env != 0
                {
                    self.h_root_row(base_env)
                } else {
                    0
                };
                for j in (k - 1 - hi)..(k - tz) {
                    let bvar_idx = k - 1 - j;
                    let v = if ((mask >> bvar_idx) & 1) != 0 {
                        args[j]
                    } else {
                        PLACEHOLDER
                    };
                    key = self.h_push(key, v);
                }
                if let Some(cached) = self.hc.eval.get(body.raw(), key) {
                    hc_count!(Counter::EvalHit);
                    observe!(attr::size("eval.probes", 1););
                    return Ok(cached);
                }
                let mut e = key;
                for _ in 0..tz {
                    e = self.h_push(e, PLACEHOLDER);
                }
                return self.h_eval_miss(body, e, key);
            }
            base_env
        } else {
            base_env
        };
        for (j, &arg) in args.iter().enumerate() {
            let bvar_idx = k - 1 - j;
            let v = if bvar_idx < crate::arena::interner::BVAR_MASK_BITS
                && ((mask >> bvar_idx) & 1) == 0
            {
                PLACEHOLDER
            } else {
                arg
            };
            env = self.h_push(env, v);
        }
        self.h_eval(body, env)
    }

    /// Like [`Self::h_eval_with_args`], reading arguments directly from
    /// `self.hc.args[start..end]` without copying them.
    pub(super) fn h_eval_with_args_range(
        &mut self,
        base_env: Env,
        start: usize,
        end: usize,
        body: ExprId,
    ) -> R<V> {
        let k = end - start;
        if k == 0 {
            return self.h_eval(body, base_env);
        }
        let meta = self.arena.meta_of(body);
        if (meta & crate::arena::interner::IS_BVAR_BIT) != 0 {
            let idx = if (meta & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
                u64::from((meta & crate::arena::interner::BVAR_MASK_ALL_BITS).trailing_zeros())
            } else {
                let word = self.arena.word(body);
                if let Some(i) = crate::arena::packed::as_bvar(word) {
                    i
                } else if let Node::Bvar(i) = self.arena.unpack_word(body, word) {
                    i as u64
                } else {
                    unreachable!()
                }
            };
            return if idx < k as u64 {
                Ok(self.h_arg(end - 1 - idx as usize))
            } else {
                self.h_slot(base_env, u32::try_from(idx - k as u64).map_err(|_| Stop)?)
            };
        }
        let mask = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        if mask == 0 {
            let env = if (meta & crate::arena::interner::UNIV_PARAM_BIT) != 0 && base_env != 0 {
                self.h_root_row(base_env)
            } else {
                0
            };
            return self.h_eval(body, env);
        }
        let mut env = if (mask & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
            let hi = (31 - mask.leading_zeros()) as usize;
            if hi < k {
                let tz = mask.trailing_zeros() as usize;
                let mut key = if (meta & crate::arena::interner::UNIV_PARAM_BIT) != 0 && base_env != 0
                {
                    self.h_root_row(base_env)
                } else {
                    0
                };
                for j in (k - 1 - hi)..(k - tz) {
                    let bvar_idx = k - 1 - j;
                    let v = if ((mask >> bvar_idx) & 1) != 0 {
                        self.h_arg(start + j)
                    } else {
                        PLACEHOLDER
                    };
                    key = self.h_push(key, v);
                }
                if let Some(cached) = self.hc.eval.get(body.raw(), key) {
                    hc_count!(Counter::EvalHit);
                    observe!(attr::size("eval.probes", 1););
                    return Ok(cached);
                }
                let mut e = key;
                for _ in 0..tz {
                    e = self.h_push(e, PLACEHOLDER);
                }
                return self.h_eval_miss(body, e, key);
            }
            base_env
        } else {
            base_env
        };
        for j in 0..k {
            let bvar_idx = k - 1 - j;
            let v = if bvar_idx < crate::arena::interner::BVAR_MASK_BITS
                && ((mask >> bvar_idx) & 1) == 0
            {
                PLACEHOLDER
            } else {
                self.h_arg(start + j)
            };
            env = self.h_push(env, v);
        }
        self.h_eval(body, env)
    }

    // -----------------------------------------------------------------------
    // Evaluation

    /// Evaluate a closed, universe-free expression (`env == 0`): no `env` or
    /// `key` registers, no `meta_of` loads, and direct Tier 0 interning.
    #[inline(always)]
    pub(super) fn h_eval_closed(&mut self, e: ExprId) -> R<V> {
        if let Some(cached) = self.hc.eval.get(e.raw(), 0) {
            hc_count!(Counter::EvalHit);
            observe!(attr::size("eval.probes", 1););
            return Ok(cached);
        }
        self.h_eval_closed_miss(e)
    }

    #[inline(never)]
    fn h_eval_closed_miss(&mut self, e: ExprId) -> R<V> {
        let word = self.arena.word(e);
        if crate::arena::packed::as_bvar(word).is_some() {
            stop!();
        }
        hc_count!(Counter::EvalMiss);
        observe!(attr::size("eval.probes", 1););
        if let Some((f, a)) = crate::arena::packed::as_app(word) {
            self.h_start()?;
            let v = if e.raw() > self.hc.overlay_floor {
                self.h_eval_call_closed_overlay(f, a)?
            } else {
                self.h_eval_call_closed(f, a)?
            };
            self.h_finish();
            self.hc.eval.put(e.raw(), 0, v);
            return Ok(v);
        }
        if let Some((n, ls)) = crate::arena::packed::as_const(word) {
            if self.fast_const(n).is_none() || ls.has_param() {
                stop!();
            }
            let v = self.h_v_const(n, ls);
            self.hc.eval.put(e.raw(), 0, v);
            return Ok(v);
        }
        self.h_evaluate(e, word, 0, 0)
    }

    #[cold]
    #[inline(never)]
    fn h_eval_bvar_slow(&mut self, e: ExprId, env: Env) -> R<V> {
        let word = self.arena.word(e);
        if let Some(i) = crate::arena::packed::as_bvar(word) {
            return self.h_slot(env, u32::try_from(i).map_err(|_| Stop)?);
        }
        let Node::Bvar(i) = self.arena.unpack_word(e, word) else {
            unreachable!()
        };
        self.h_slot(env, u32::try_from(i).map_err(|_| Stop)?)
    }

    /// Evaluate an expression under a non-empty environment (`env != 0`).
    /// Reads `Arena::metas` first so `Bvar`s and `ValueCache` hits never load
    /// from `Arena::nodes`.
    #[inline(always)]
    fn h_eval_open(&mut self, e: ExprId, env: Env) -> R<V> {
        debug_assert!(env != 0);
        let meta = self.arena.meta_of(e);
        if (meta & crate::arena::interner::IS_BVAR_BIT) != 0 {
            if (meta & 1) != 0 {
                let v = self.h_row(env).slot();
                if v != 0 {
                    return Ok(v);
                }
                stop!();
            }
            if (meta & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
                let idx = (meta & crate::arena::interner::BVAR_MASK_ALL_BITS).trailing_zeros();
                let v = self.h_row(self.h_outer(env, idx)).slot();
                if v != 0 {
                    return Ok(v);
                }
                stop!();
            }
            return self.h_eval_bvar_slow(e, env);
        }
        let mask = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        let key = if mask != 0 {
            if mask & 1 != 0 {
                env
            } else {
                self.h_outer(env, mask.trailing_zeros())
            }
        } else if meta & crate::arena::interner::UNIV_PARAM_BIT == 0 {
            0
        } else {
            self.h_sub(env)
        };
        if let Some(cached) = self.hc.eval.get(e.raw(), key) {
            hc_count!(Counter::EvalHit);
            observe!(attr::size("eval.probes", 1););
            return Ok(cached);
        }
        self.h_eval_miss(e, env, key)
    }

    #[inline(never)]
    fn h_eval(&mut self, e: ExprId, env: Env) -> R<V> {
        if env == 0 {
            self.h_eval_closed(e)
        } else {
            self.h_eval_open(e, env)
        }
    }

    #[inline(never)]
    fn h_eval_const_miss(&mut self, e: ExprId, n: Name, ls: Levels, key: u32) -> R<V> {
        let ls = if ls.has_param() {
            if key == 0 {
                stop!();
            }
            self.h_levels(ls, key)?
        } else {
            ls
        };
        let hash = mix(n.raw() ^ 0x615b_e7ab, ls.raw());
        let cells = self.hc.cells;
        let found = self.hc.heap.ids0.find_or_slot(hash, |j| {
            // SAFETY: indices from the index are valid values.
            matches!(unsafe { (*cells.add(j as usize)).val }, Const(n2, ls2) if n2 == n && ls2 == ls)
        });
        let v = match found {
            // Its type was computed, so it was visible under some limit this
            // heap has served; none was higher than the present one.
            Ok(found)
                if self.m(found).ty != 0
                    && self.order_limit.is_none_or(|limit| self.hc.heap.limit <= limit) =>
            {
                found
            }
            found => {
                let Some(fc) = self.fast_const(n) else { stop!() };
                // Its type is about to be read: fetch it meanwhile.
                if let Some(ty) = fc.ty {
                    self.arena.prefetch_term(ty);
                }
                match found {
                    Ok(found) => found,
                    Err(pos) => self.h_v_new::<false>(Const(n, ls), hash, pos),
                }
            }
        };
        self.hc.eval.put(e.raw(), key, v);
        Ok(v)
    }

    /// Evaluate a non-`App` application head `f` whose packed `word` was
    /// already loaded while walking the spine, returning `(head, is_const)`.
    /// Callers skip `self.h_node(head)` whenever `is_const` is true.
    #[inline(always)]
    fn h_eval_head_closed(&mut self, f: ExprId, word: u64) -> R<(V, bool)> {
        if let Some((n, ls)) = crate::arena::packed::as_const(word) {
            if let Some(cached) = self.hc.eval.get(f.raw(), 0) {
                hc_count!(Counter::EvalHit);
                observe!(attr::size("eval.probes", 1););
                return Ok((cached, true));
            }
            return Ok((self.h_eval_const_miss(f, n, ls, 0)?, true));
        }
        if crate::arena::packed::as_bvar(word).is_some() {
            stop!();
        }
        Ok((self.h_eval_closed(f)?, false))
    }

    #[inline(always)]
    fn h_eval_head_open(&mut self, f: ExprId, word: u64, env: Env) -> R<(V, bool)> {
        if let Some((n, ls)) = crate::arena::packed::as_const(word) {
            let key = if ls.has_param() {
                self.h_sub(env)
            } else {
                0
            };
            if let Some(cached) = self.hc.eval.get(f.raw(), key) {
                hc_count!(Counter::EvalHit);
                observe!(attr::size("eval.probes", 1););
                return Ok((cached, true));
            }
            return Ok((self.h_eval_const_miss(f, n, ls, key)?, true));
        }
        if let Some(idx) = crate::arena::packed::as_bvar(word) {
            return Ok((
                self.h_slot(env, u32::try_from(idx).map_err(|_| Stop)?)?,
                false,
            ));
        }
        Ok((self.h_eval_open(f, env)?, false))
    }

    #[inline(always)]
    fn h_eval_call_closed(&mut self, mut f: ExprId, mut a: ExprId) -> R<V> {
        let mut stack = [std::mem::MaybeUninit::<V>::uninit(); 20];
        for at in (0..20).rev() {
            let w = self.arena.word(f);
            stack[at].write(self.h_eval_closed(a)?);
            match crate::arena::packed::as_app(w) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let (head, is_const) = self.h_eval_head_closed(f, w)?;
                    // SAFETY: entries `at..20` were written.
                    let slice = unsafe {
                        std::slice::from_raw_parts(stack.as_ptr().add(at) as *const V, 20 - at)
                    };
                    return Ok(if is_const {
                        match slice {
                            [x0] => self.h_reg0_1(head, *x0),
                            [x0, x1] => self.h_reg0_2(head, *x0, *x1),
                            [x0, x1, x2] => self.h_reg0_3(head, *x0, *x1, *x2),
                            [x0, x1, x2, x3] => self.h_reg0_4(head, *x0, *x1, *x2, *x3),
                            _ => self.h_reg0(head, slice),
                        }
                    } else {
                        self.h_apps0(head, slice)
                    });
                }
            }
        }
        self.h_eval_call_long(f, a, 0, &stack)
    }

    /// Closed application whose `ExprId` lives in a worker overlay (`> overlay_floor`)
    /// and may therefore contain closed overlay `Lam`/`Pi` nodes routed to Tier 1.
    #[inline(never)]
    fn h_eval_call_closed_overlay(&mut self, mut f: ExprId, mut a: ExprId) -> R<V> {
        let mut stack = [std::mem::MaybeUninit::<V>::uninit(); 20];
        for at in (0..20).rev() {
            stack[at].write(self.h_eval_closed(a)?);
            let w = self.arena.word(f);
            match crate::arena::packed::as_app(w) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let (head, is_const) = self.h_eval_head_closed(f, w)?;
                    // SAFETY: entries `at..20` were written.
                    let slice = unsafe {
                        std::slice::from_raw_parts(stack.as_ptr().add(at) as *const V, 20 - at)
                    };
                    return Ok(if is_const {
                        self.h_reg(head, slice)
                    } else {
                        self.h_apps(head, slice)
                    });
                }
            }
        }
        self.h_eval_call_long(f, a, 0, &stack)
    }

    /// Out-of-line miss handler for open (`env != 0`) evaluation: handles `App`
    /// spines directly and delegates other nodes to `h_evaluate`.
    #[inline(never)]
    fn h_eval_miss(&mut self, e: ExprId, env: Env, key: Env) -> R<V> {
        if key == 0 {
            return self.h_eval_closed_miss(e);
        }
        hc_count!(Counter::EvalMiss);
        observe!(attr::size("eval.probes", 1););
        let word = self.arena.word(e);
        if let Some((f, a)) = crate::arena::packed::as_app(word) {
            self.h_start()?;
            let v = self.h_eval_call(f, a, env)?;
            self.h_finish();
            self.hc.eval.put(e.raw(), key, v);
            return Ok(v);
        }
        if let Some((n, ls)) = crate::arena::packed::as_const(word) {
            return self.h_eval_const_miss(e, n, ls, key);
        }
        self.h_evaluate(e, word, env, key)
    }

    /// `f` applied to its arguments under `env != 0`, from the last one back
    /// to the head, without collecting the spine first.
    #[inline(always)]
    fn h_eval_call(&mut self, mut f: ExprId, mut a: ExprId, env: Env) -> R<V> {
        let mut stack = [std::mem::MaybeUninit::<V>::uninit(); 20];
        for at in (0..20).rev() {
            let w = self.arena.word(f);
            stack[at].write(self.h_eval_open(a, env)?);
            match crate::arena::packed::as_app(w) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let (head, is_const) = self.h_eval_head_open(f, w, env)?;
                    // SAFETY: entries `at..20` were written.
                    let slice = unsafe {
                        std::slice::from_raw_parts(stack.as_ptr().add(at) as *const V, 20 - at)
                    };
                    return Ok(if is_const {
                        match slice {
                            [x0] => self.h_reg1(head, *x0),
                            [x0, x1] => self.h_reg2(head, *x0, *x1),
                            [x0, x1, x2] => self.h_reg3(head, *x0, *x1, *x2),
                            [x0, x1, x2, x3] => self.h_reg4(head, *x0, *x1, *x2, *x3),
                            _ => self.h_reg(head, slice),
                        }
                    } else {
                        self.h_apps(head, slice)
                    });
                }
            }
        }
        self.h_eval_call_long(f, a, env, &stack)
    }

    #[cold]
    #[inline(never)]
    fn h_eval_call_long(
        &mut self,
        mut f: ExprId,
        mut a: ExprId,
        env: Env,
        stack: &[std::mem::MaybeUninit<V>; 20],
    ) -> R<V> {
        // SAFETY: all 20 entries of `stack` were written by `h_eval_call`.
        let mut tail: Vec<V> = (0..20)
            .rev()
            .map(|i| unsafe { stack[i].assume_init() })
            .collect();
        loop {
            tail.push(self.h_eval(a, env)?);
            match self.arena.app(f) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let head = self.h_eval(f, env)?;
                    tail.reverse();
                    return Ok(self.h_apps(head, &tail));
                }
            }
        }
    }

    #[inline(never)]
    fn h_evaluate(&mut self, e: ExprId, word: u64, env: Env, key: Env) -> R<V> {
        let v = match word >> 62 {
            1 => {
                // Packed `Lam(d, b)` — decode directly without constructing `Node`.
                self.h_start()?;
                let (d, b) = crate::arena::packed::as_lam(word).unwrap();
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                let v = self.h_v_lam(d, s);
                self.h_finish();
                v
            }
            2 => {
                // Packed `Pi(d, b)` — decode directly without constructing `Node`.
                self.h_start()?;
                let (d, b) = crate::arena::packed::as_pi(word).unwrap();
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                let v = self.h_v_pi(d, s);
                self.h_finish();
                v
            }
            _ => match self.arena.unpack_word(e, word) {
                Node::App(..) => unreachable!(),
                Node::Const(n, ls) => {
                    if self.fast_const(n).is_none() {
                        stop!();
                    }
                    let ls = if ls.has_param() {
                        self.h_levels(ls, self.h_sub(env))?
                    } else {
                        ls
                    };
                    self.h_v_const(n, ls)
                }
                Node::Sort(u) => {
                    let u = if u.has_param() { self.h_univ(u, self.h_sub(env))? } else { u };
                    self.h_v_sort(u)
                }
                Node::Lam(d, b) => {
                    self.h_start()?;
                    let d = self.h_eval(d, env)?;
                    let s = self.h_capture(b, env)?;
                    let v = self.h_v_lam(d, s);
                    self.h_finish();
                    v
                }
                Node::Pi(d, b) => {
                    self.h_start()?;
                    let d = self.h_eval(d, env)?;
                    let s = self.h_capture(b, env)?;
                    let v = self.h_v_pi(d, s);
                    self.h_finish();
                    v
                }
                Node::Let(t, x, b) => {
                    self.h_start()?;
                    let t = self.h_eval(t, env)?;
                    let x = self.h_eval(x, env)?;
                    let env2 = self.h_push(env, x);
                    let b = self.h_eval(b, env2)?;
                    let v = self.h_v(Let(t, x, b));
                    self.h_finish();
                    v
                }
                Node::Nat(n) => {
                    if self.fast_const(self.hc_names().nat).is_none() {
                        stop!();
                    }
                    self.h_v(Nat(n))
                }
                Node::String(s) => {
                    if self.fast_const(self.hc_names().string).is_none() {
                        stop!();
                    }
                    self.h_v(Str(s))
                }
                Node::ByteArray(b) => {
                    if self.fast_const(self.hc_names().byte_array).is_none() {
                        stop!();
                    }
                    self.h_v(ByteArray(b))
                }
                Node::Proj(n, i, x) => {
                    if self.fast_const(n).is_none() {
                        stop!();
                    }
                    self.h_start()?;
                    let x = self.h_eval(x, env)?;
                    let v = self.h_v(Proj(n, i, x));
                    self.h_finish();
                    v
                }
                Node::Bvar(_) | Node::Local(_) | Node::ErasedProof => stop!(),
            },
        };
        self.hc.eval.put(e.raw(), key, v);
        Ok(v)
    }


    // -----------------------------------------------------------------------
    // Substitution of a value for a local

    /// `v` with `arg` for `local`. A value numbered below `local` cannot
    /// contain it (see `heap::Heap::intern`).
    fn h_replace(&mut self, v: V, local: V, arg: V) -> R<V> {
        if v == local {
            return Ok(arg);
        }
        if v < local || arg == local {
            return Ok(v);
        }
        if let Local(i, _) = self.h_node(local)
            && absent(self.h_top(v), i)
        {
            return Ok(v);
        }
        let key = (v, local, arg);
        if let Some(&r) = lookup!("replaced", ReplacedHit, ReplacedMiss, self.hc.replaced, &key) {
            return Ok(r);
        }
        self.h_start()?;
        let t = match self.h_node(v) {
            App(f, ..) => {
                let mut xs = self.h_args_of(v);
                let g = self.h_replace(f, local, arg)?;
                for x in xs.as_mut_slice() {
                    *x = self.h_replace(*x, local, arg)?;
                }
                let r = self.h_apps(g, xs.as_slice());
                self.h_finish();
                self.hc.replaced.insert(key, r);
                return Ok(r);
            }
            Proj(n, i, x) => Proj(n, i, self.h_replace(x, local, arg)?),
            Lam(d, s) => Lam(
                self.h_replace(d, local, arg)?,
                self.h_replace_scope(s, local, arg)?,
            ),
            Pi(d, s) => Pi(
                self.h_replace(d, local, arg)?,
                self.h_replace_scope(s, local, arg)?,
            ),
            Let(d, x, b) => Let(
                self.h_replace(d, local, arg)?,
                self.h_replace(x, local, arg)?,
                self.h_replace(b, local, arg)?,
            ),
            // A local here is the token of a binder: its domain is on the
            // binder, and it is replaced before the body is looked at.
            t => t,
        };
        self.h_finish();
        let r = self.h_v(t);
        self.hc.replaced.insert(key, r);
        Ok(r)
    }

    /// Whether `y` (a local) may occur in `v`: a value numbered below `y`
    /// does not contain it (see `heap::Heap::intern`).
    fn h_captures(&self, v: V, y: V) -> bool {
        if v <= y {
            return v == y;
        }
        let Local(i, _) = self.h_node(y) else {
            unreachable!()
        };
        if absent(self.h_top(v), i) {
            return false;
        }
        let mut todo = vec![v];
        let mut seen = crate::hash::HashSet::default();
        while let Some(t) = todo.pop() {
            if t == y {
                return true;
            }
            if t < y || !seen.insert(t) {
                continue;
            }
            match self.h_node(t) {
                App(f, ..) => {
                    todo.push(f);
                    todo.extend_from_slice(self.h_slice(t));
                }
                Proj(_, _, a) => todo.push(a),
                Let(d, x, b) => todo.extend([d, x, b]),
                Lam(d, s) | Pi(d, s) => {
                    todo.push(d);
                    if s.0 & ABS != 0 {
                        if s.0 & !ABS != y {
                            todo.push(s.1);
                        }
                    } else {
                        let mut env = s.1;
                        while (*self.h_row(env)).slot() != 0 {
                            let e = *self.h_row(env);
                            todo.push(e.slot());
                            env = e.parent();
                        }
                    }
                }
                Local(_, ty) => todo.push(ty),
                _ => {}
            }
        }
        false
    }

    fn h_replace_scope(&mut self, s: Scope, x: V, a: V) -> R<Scope> {
        if s.0 & ABS != 0 {
            let y = s.0 & !ABS;
            if x == y {
                return Ok(s);
            }
            if !self.h_captures(a, y) {
                return Ok(Scope(s.0, self.h_replace(s.1, x, a)?));
            }
            // Rename the bound local, so that `a` is not captured.
            let Local(_, ty) = self.h_node(y) else {
                unreachable!()
            };
            let d = self.h_replace(ty, x, a)?;
            let z = self.h_local(d);
            let t = self.h_replace(s.1, y, z)?;
            return Ok(Scope(ABS | z, self.h_replace(t, x, a)?));
        }
        let mut env = s.1;
        let mut args = Args::new();
        while (*self.h_row(env)).slot() != 0 {
            let e = *self.h_row(env);
            args.push(self.h_replace(e.slot(), x, a)?);
            env = e.parent();
        }
        for &k in args.as_slice().iter().rev() {
            env = self.h_push(env, k);
        }
        Ok(Scope(s.0, env))
    }

    // -----------------------------------------------------------------------
    // Declarations

    #[inline]
    fn h_ctor(&mut self, n: Name) -> Option<Ctor> {
        let fc = self.fast_const(n)?;
        if fc.flags & (FLAG_HAS_VALUE | FLAG_INDUCTIVE) != 0 {
            return None;
        }
        if let Some(&c) = lookup!("ctors", CtorsHit, CtorsMiss, self.hc.ctors, &n) {
            return c;
        }
        let c = self.h_ctor_uncached(n);
        self.hc.ctors.insert(n, c);
        c
    }

    fn h_ctor_uncached(&self, n: Name) -> Option<Ctor> {
        let fc = self.fast_const(n)?;
        if fc.flags & (FLAG_HAS_VALUE | FLAG_INDUCTIVE) != 0 {
            return None;
        }
        let mut ty = fc.ty?;
        while let Node::Pi(_, body) = self.arena.get(ty) {
            ty = body;
        }
        let (head, _) = self.arena.application_shape(ty);
        let Node::Const(induct, _) = self.arena.get(head) else {
            return None;
        };
        if !self.inductives.contains(&induct) {
            return None;
        }
        if let Some(info) = self.inductive_infos.get(&induct) {
            let &(_, fields) = info.ctors.iter().find(|(name, _)| *name == n)?;
            return Some(Ctor {
                induct,
                params: u32::try_from(info.num_params).ok()?,
                fields: u32::try_from(fields).ok()?,
            });
        }
        let rec = self
            .recursors
            .get(&Name::new(&format!("{}s3:rec", induct.as_str())))?;
        let &(_, _, fields) = rec.rules.iter().find(|(name, _, _)| *name == n)?;
        Some(Ctor {
            induct,
            params: u32::try_from(rec.constructor_params).ok()?,
            fields: u32::try_from(fields).ok()?,
        })
    }

    /// The constructor and number of fields of a structure that has eta.
    fn h_structure(&self, n: Name) -> Option<(Name, u32)> {
        let s = self.structures.get(&n)?;
        if !s.eta {
            return None;
        }
        Some((s.ctor, u32::try_from(s.fields).ok()?))
    }

    #[inline]
    fn h_unfoldable(&self, n: Name) -> Option<(ExprId, Params, u32)> {
        let fc = self.fast_const(n)?;
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            return None;
        }
        Some((fc.value?, fc.params, fc.height))
    }

    /// Diagnostics: a short rendering of a value.
    #[allow(dead_code)]
    fn h_show(&self, v: V, depth: u8) -> String {
        if depth == 0 {
            return format!("#{v}");
        }
        match self.h_node(v) {
            Const(n, _) => n.as_str().to_string(),
            App(f, ..) => format!(
                "({} {})",
                self.h_show(f, depth - 1),
                self.h_slice(v)
                    .iter()
                    .take(8)
                    .map(|&x| self.h_show(x, depth - 1))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            Local(i, _) => format!("x{}", i & !ABS),
            Proj(n, i, x) => format!("{}.{} {}", n.as_str(), i, self.h_show(x, depth - 1)),
            Let(_, _, b) => self.h_show(b, depth - 1),
            Sort(u) => format!("Sort {u:?}"),
            Pi(..) => "Pi".into(),
            Lam(..) => "Lam".into(),
            Nat(n) => format!("{:?}", n.to_u64()),
            Str(_) => "str".into(),
            ByteArray(_) => "byte_array".into(),
        }
    }
}

/// Bit-only tier classification (`true` iff open or overlay-scoped, zero memory loads).
#[inline(always)]
fn val_is_tier1(t: Val, overlay_floor: u32) -> bool {
    match t {
        Local(..) => true,
        Proj(_, _, x) => (x & heap::TIER1_VAL) != 0,
        Pi(d, s) | Lam(d, s) => {
            (d & heap::TIER1_VAL) != 0
                || (s.0 & ABS) != 0
                || (s.1 & heap::TIER1_ROW) != 0
                || s.0 > overlay_floor
        }
        Let(d, x, b) => ((d | x | b) & heap::TIER1_VAL) != 0,
        _ => false,
    }
}

/// Element-wise comparison using 64-bit pairwise loads: avoids a libc
/// `memcmp` call while cutting loop iterations in half for multi-arg calls.
#[inline(always)]
fn same_args(a: &[V], b: &[V]) -> bool {
    debug_assert_eq!(a.len(), b.len());
    let len = a.len();
    let mut ap = a.as_ptr();
    let mut bp = b.as_ptr();
    unsafe {
        if len >= 2 {
            let end2 = ap.add(len & !1);
            loop {
                let wa = (ap as *const u64).read_unaligned();
                let wb = (bp as *const u64).read_unaligned();
                if wa != wb {
                    return false;
                }
                ap = ap.add(2);
                bp = bp.add(2);
                if ap == end2 {
                    break;
                }
            }
        }
        if (len & 1) != 0 && *ap != *bp {
            return false;
        }
    }
    true
}

#[inline(always)]
fn expr(raw: u32) -> ExprId {
    // SAFETY: scope bodies are recorded from `ExprId::raw`, never zero.
    unsafe { ExprId::from_raw_unchecked(raw) }
}

fn subst_univ(u: Univ, params: &[Name], levels: &[Univ]) -> Option<Univ> {
    if !u.has_param() {
        return Some(u);
    }
    Some(match u.node() {
        LevelNode::Zero => u,
        LevelNode::Param(n) => {
            let i = params.iter().position(|&p| p == n)?;
            *levels.get(i)?
        }
        LevelNode::Succ(a) => Univ::succ(subst_univ(a, params, levels)?),
        LevelNode::Max(a, b) => max(subst_univ(a, params, levels)?, subst_univ(b, params, levels)?),
        LevelNode::Imax(a, b) => imax(subst_univ(a, params, levels)?, subst_univ(b, params, levels)?),
    })
}

/// Whether a level is at least 1 for every value of its parameters.
pub(super) fn univ_nonzero(u: Univ) -> bool {
    match u.node() {
        LevelNode::Succ(_) => true,
        LevelNode::Max(a, b) => univ_nonzero(a) || univ_nonzero(b),
        LevelNode::Imax(_, b) => univ_nonzero(b),
        LevelNode::Zero | LevelNode::Param(_) => false,
    }
}

/// The operands of nested `max` and `succ`: levels that are neither, each with
/// its greatest offset, and a literal.
struct MaxTerms {
    atoms: [(Univ, u32); Self::ATOMS],
    len: usize,
    literal: u32,
    visits: usize,
}

impl MaxTerms {
    const ATOMS: usize = 32;
    const VISITS: usize = 256;

    /// Add `u + offset`; `false` when there are too many operands.
    fn add(&mut self, mut u: Univ, mut offset: u32) -> bool {
        loop {
            self.visits += 1;
            if self.visits > Self::VISITS {
                return false;
            }
            match u.node() {
                LevelNode::Zero => {
                    self.literal = self.literal.max(offset);
                    return true;
                }
                LevelNode::Succ(a) => {
                    offset += 1;
                    u = a;
                }
                LevelNode::Max(a, b) => {
                    if !self.add(a, offset) {
                        return false;
                    }
                    u = b;
                }
                LevelNode::Param(_) | LevelNode::Imax(..) => break,
            }
        }
        match self.atoms[..self.len].binary_search_by_key(&u.raw(), |t| t.0.raw()) {
            Ok(i) => self.atoms[i].1 = self.atoms[i].1.max(offset),
            Err(_) if self.len == Self::ATOMS => return false,
            Err(i) => {
                self.atoms.copy_within(i..self.len, i + 1);
                self.atoms[i] = (u, offset);
                self.len += 1;
            }
        }
        true
    }

    fn level(&self) -> Univ {
        let add = |u, n| (0..n).fold(u, |u, _| Univ::succ(u));
        let atoms = &self.atoms[..self.len];
        let Some(least) = atoms.iter().map(|t| t.1).min() else {
            return add(Univ::ZERO, self.literal);
        };
        // An operand `u + n` is at least `n`.
        let literal = atoms.iter().all(|t| t.1 < self.literal).then_some(self.literal);
        let rest = literal.map_or(Univ::ZERO, |n| add(Univ::ZERO, n - least));
        let max = atoms.iter().rev().fold(rest, |max, t| Univ::max(add(t.0, t.1 - least), max));
        add(max, least)
    }
}

/// `max a b` in a normal form up to associativity, commutativity, idempotence
/// and offsets. Constants applied at levels that differ in these only (as
/// `max u (max v w)` and `max v (max w u)`) then are the same value, which
/// congruence relies on: if not, their definitions would be unfolded.
fn max(a: Univ, b: Univ) -> Univ {
    if a.is_zero() || a == b {
        return b;
    }
    if b.is_zero() {
        return a;
    }
    // The same few pairs come back under many substitutions.
    crate::arena::level::made_max(a, b, || normal_max(a, b))
}

#[inline(never)]
fn normal_max(a: Univ, b: Univ) -> Univ {
    let mut terms = MaxTerms {
        atoms: [(Univ::ZERO, 0); MaxTerms::ATOMS],
        len: 0,
        literal: 0,
        visits: 0,
    };
    if terms.add(a, 0) && terms.add(b, 0) {
        return terms.level();
    }
    if a.raw() < b.raw() { Univ::max(a, b) } else { Univ::max(b, a) }
}

/// `imax a b`, which is `max a b` when `b` is never zero, and `b` when `a` is
/// at most `b` or 1.
fn imax(a: Univ, b: Univ) -> Univ {
    if a.is_zero() || b.is_zero() || a == b || a == Univ::ONE {
        return b;
    }
    let max = max(a, b);
    if max == b || univ_nonzero(b) {
        return max;
    }
    Univ::imax(a, b)
}

#[cfg(test)]
mod free_cache_tests {
    use super::FreeCache;

    #[test]
    fn growing_keeps_the_wide_masks() {
        let mut cache = FreeCache::new(9, FreeCache::WIDE_BITS);
        let mask = |raw: u32| (1u128 << 100) | u128::from(raw);
        let n = 3 * FreeCache::WIDE_LOST_MAX;
        let mut raw = 0;
        while cache.wide_lost < FreeCache::WIDE_LOST_MAX {
            raw += 1;
            assert!(raw < n);
            cache.put(raw, mask(raw));
        }
        let kept: Vec<u32> = (1..=raw).filter(|&r| cache.get(r).is_some()).collect();
        assert_eq!(kept.len(), 2 << FreeCache::WIDE_BITS);
        assert_eq!(cache.wide_keys.len(), 1 << FreeCache::WIDE_BITS);
        cache.put(raw, mask(raw));
        assert_eq!(cache.wide_keys.len(), 1 << FreeCache::WIDE_BITS_GROWN);
        assert!(kept.iter().all(|&r| cache.get(r) == Some(mask(r))));
    }
}

#[cfg(test)]
mod level_tests {
    use super::{LevelNode, Name, Univ, imax, max};

    fn value(u: Univ, params: &[(Name, u32)]) -> u32 {
        match u.node() {
            LevelNode::Zero => 0,
            LevelNode::Succ(a) => value(a, params) + 1,
            LevelNode::Max(a, b) => value(a, params).max(value(b, params)),
            LevelNode::Imax(a, b) => match value(b, params) {
                0 => 0,
                b => b.max(value(a, params)),
            },
            LevelNode::Param(n) => params.iter().find(|p| p.0 == n).expect("a parameter").1,
        }
    }

    #[test]
    fn normal_forms_keep_the_value() {
        let names = ["u", "v", "w"].map(Name::new);
        let mut levels: Vec<Univ> = names.iter().map(|&n| Univ::param(n)).collect();
        levels.extend([Univ::ZERO, Univ::ONE]);
        let mut state = 1usize;
        let mut next = |bound: usize| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (state >> 33) % bound
        };
        let check = |made: Univ, plain: Univ| {
            for i in 0..64u32 {
                let params = [(names[0], i & 3), (names[1], i >> 2 & 3), (names[2], i >> 4)];
                assert_eq!(value(made, &params), value(plain, &params));
            }
        };
        for _ in 0..3000 {
            let n = levels.len();
            let (a, b) = (levels[next(n)], levels[next(n)]);
            let (m, i) = (max(a, b), imax(a, b));
            check(m, Univ::max(a, b));
            check(i, Univ::imax(a, b));
            if n < 60 {
                levels.extend([Univ::succ(a), m, i]);
            }
        }
    }

    #[test]
    fn equal_maxima_are_one_level() {
        let [u, v, w] = ["u", "v", "w"].map(|n| Univ::param(Name::new(n)));
        let s = Univ::succ;
        assert_eq!(max(u, max(v, w)), max(max(w, u), v));
        assert_eq!(max(s(u), max(u, v)), max(v, s(u)));
        assert_eq!(max(s(u), s(v)), s(max(u, v)));
        assert_eq!(max(Univ::ONE, s(u)), s(u));
        assert_eq!(imax(Univ::ONE, u), u);
        assert_eq!(imax(u, max(u, v)), max(v, u));
    }
}
