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
    FLAG_HAS_VALUE, FLAG_INDUCTIVE, FLAG_PARTIAL, FLAG_QUOTIENT, FLAG_RECURSOR, FLAG_UNSAFE, Kernel,
};
use crate::arena::{
    expr::{ExprId, Node},
    level::{LevelNode, Levels, Univ},
    lit::{NatLit, StrLit},
    name::{Name, Params},
};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::{Acquire, Relaxed, Release}};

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
mod heap;
use heap::{Heap, HeapSlot};
pub(in crate::kernel) use heap::HeapSlot as SharedHeap;
mod infer;
mod quote;
mod reduce;

/// Giving up: the declaration is rejected.
#[derive(Debug)]
pub(super) struct Stop(pub u32);

type R<T> = Result<T, Stop>;

macro_rules! stop {
    () => {
        return Err(Stop(line!()))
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
/// Recursion depth after which a declaration is rejected.
const DEPTH_LIMIT: u32 = 2_000_000;

/// A binder body: either a source expression with its environment
/// (`Scope(expr, env)`), or a value abstracted over a unique local
/// (`Scope(ABS | local, body)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Scope(u32, u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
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
}
use Val::*;

const VAL_TAG_SHIFT: u32 = 28;
const VAL_ID_MASK: u32 = (1 << VAL_TAG_SHIFT) - 1;

const TAG_SORT: u32 = 0;
const TAG_LOCAL: u32 = 1;
const TAG_CONST: u32 = 2;
const TAG_APP: u32 = 3;
const TAG_PI: u32 = 4;
const TAG_LAM: u32 = 5;
const TAG_LET: u32 = 6;
const TAG_PROJ: u32 = 7;
const TAG_NAT: u32 = 8;
const TAG_STR: u32 = 9;

/// Compact 12-byte representation of [`Val`] stored in `Heap::val`.
/// All-zero bytes decode to `Val::Sort(Univ::ZERO)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PackedVal(u32, u32, u32);

const _: () = assert!(std::mem::size_of::<PackedVal>() == 12);

impl Val {
    #[inline(always)]
    fn pack(self) -> PackedVal {
        match self {
            Sort(u) => PackedVal(TAG_SORT << VAL_TAG_SHIFT, u.raw(), 0),
            Local(i, ty) => {
                debug_assert!(ty <= VAL_ID_MASK);
                PackedVal((TAG_LOCAL << VAL_TAG_SHIFT) | ty, i, 0)
            }
            Const(n, ls) => PackedVal(TAG_CONST << VAL_TAG_SHIFT, n.raw(), ls.raw()),
            App(f, start, len) => {
                debug_assert!(f <= VAL_ID_MASK);
                PackedVal((TAG_APP << VAL_TAG_SHIFT) | f, start, len)
            }
            Pi(d, Scope(a, b)) => {
                debug_assert!(d <= VAL_ID_MASK);
                PackedVal((TAG_PI << VAL_TAG_SHIFT) | d, a, b)
            }
            Lam(d, Scope(a, b)) => {
                debug_assert!(d <= VAL_ID_MASK);
                PackedVal((TAG_LAM << VAL_TAG_SHIFT) | d, a, b)
            }
            Let(d, x, b) => {
                debug_assert!(d <= VAL_ID_MASK);
                PackedVal((TAG_LET << VAL_TAG_SHIFT) | d, x, b)
            }
            Proj(n, i, x) => {
                debug_assert!(x <= VAL_ID_MASK);
                PackedVal((TAG_PROJ << VAL_TAG_SHIFT) | x, n.raw(), i)
            }
            Nat(n) => {
                let raw = n.raw();
                PackedVal(TAG_NAT << VAL_TAG_SHIFT, raw as u32, (raw >> 32) as u32)
            }
            Str(s) => PackedVal(TAG_STR << VAL_TAG_SHIFT, s.raw(), 0),
        }
    }
}

impl PackedVal {
    #[inline(always)]
    fn unpack(self) -> Val {
        let tag = self.0 >> VAL_TAG_SHIFT;
        let v = self.0 & VAL_ID_MASK;
        match tag {
            TAG_SORT => Sort(Univ::from_raw(self.1)),
            TAG_LOCAL => Local(self.1, v),
            TAG_CONST => Const(Name::from_raw(self.1), Levels::from_raw(self.2)),
            TAG_APP => App(v, self.1, self.2),
            TAG_PI => Pi(v, Scope(self.1, self.2)),
            TAG_LAM => Lam(v, Scope(self.1, self.2)),
            TAG_LET => Let(v, self.1, self.2),
            TAG_PROJ => Proj(Name::from_raw(self.1), self.2, v),
            TAG_NAT => Nat(NatLit::from_raw(u64::from(self.1) | (u64::from(self.2) << 32))),
            TAG_STR => Str(StrLit::from_raw(self.1)),
            _ => unreachable!(),
        }
    }
}

/// What the heap remembers of a value. Workers share the heap: each
/// field is written atomically, and any two results for a value agree.
#[derive(Default)]
struct Memo {
    /// The type; with `ABS` set, a type computed for conversion only, which
    /// never stands for a check.
    ty: AtomicU32,
    /// With `SIDE` set, the value also has a weak head normal form in
    /// `Heap::wh`.
    core: AtomicU32,
    /// With `SIDE` set, the value also has an origin in `Heap::origin`.
    delta: AtomicU32,
    /// The free locals (`locals`), written before the value is published.
    top: AtomicU32,
}

const _: () = assert!(std::mem::size_of::<Memo>() == 16);

/// The bit of `Memo::core` and `Memo::delta` that marks an entry in a side
/// table: values are below `ABS`, so it is free.
const SIDE: u32 = ABS;

#[derive(Clone, Copy)]
struct Binding {
    slot: V,
    sub: u32,
    /// `anc[0]` is the immediate parent; `anc[1]` is the `ANC_STRIDE`-th ancestor.
    /// A root links to itself at both distances.
    anc: [Env; ANC],
    top: u32,
    /// The highest value number in the row and its ancestors.
    vmax: V,
}

/// Ancestors an environment row keeps (`[parent, stride-th ancestor]`).
const ANC: usize = 2;
/// Jump distance of `anc[1]`.
const ANC_STRIDE: u32 = 4;
const _: () = assert!(std::mem::size_of::<Binding>() == 24);

/// Arguments kept on the stack when there are few.
struct Args {
    inline: [V; 12],
    len: usize,
    heap: Vec<V>,
}

impl Args {
    fn new() -> Self {
        Self {
            inline: [0; 12],
            len: 0,
            heap: Vec::new(),
        }
    }
    fn from_slice(xs: &[V]) -> Self {
        let mut a = Self::new();
        if xs.len() <= 12 {
            a.inline[..xs.len()].copy_from_slice(xs);
        } else {
            a.heap.extend_from_slice(xs);
        }
        a.len = xs.len();
        a
    }
    fn push(&mut self, x: V) {
        if self.len < 12 {
            self.inline[self.len] = x;
        } else {
            if self.len == 12 {
                self.heap.extend_from_slice(&self.inline);
            }
            self.heap.push(x);
        }
        self.len += 1;
    }
    fn as_slice(&self) -> &[V] {
        if self.len <= 12 {
            &self.inline[..self.len]
        } else {
            &self.heap
        }
    }
    fn as_mut_slice(&mut self) -> &mut [V] {
        if self.len <= 12 {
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
        Sort(u) => (4, u.raw()),
    };
    mix(x, y)
}

#[inline(always)]
fn row_hash(slot: V, parent: Env) -> u32 {
    let key = u64::from(slot) | (u64::from(parent) << 32);
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

/// A direct-mapped cache of evaluations by expression and environment.
struct ValueCache {
    #[cfg(feature = "attribution")]
    used: usize,
    /// Key, value and the epoch the entry was written in: clearing the
    /// cache starts a new epoch instead of writing every slot.
    slots: Box<[(u64, V, u32)]>,
    epoch: u32,
    /// `64 - log2(slots.len())`.
    shift: u32,
    writes: usize,
}

impl ValueCache {
    /// Slots: between `1 << MIN_BITS` and `1 << MAX_BITS`, scaled to the input
    /// so small/medium exports stay lean in per-worker RSS.
    const MIN_BITS: u32 = 10;
    const MAX_BITS: u32 = 17;

    fn new() -> Self {
        Self {
            #[cfg(feature = "attribution")]
            used: 0,
            slots: Box::new([]),
            epoch: 1,
            shift: 64,
            writes: 0,
        }
    }

    #[inline(always)]
    fn pos(&self, a: u32, b: u32) -> usize {
        ((u64::from(a) << 32 | u64::from(b)).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift)
            as usize
    }

    /// Allocate the table for an input of `exprs` expressions: `hc_check`
    /// does it before any lookup.
    fn ready(&mut self, exprs: usize) {
        if self.slots.is_empty() {
            let bits = (exprs / 4)
                .max(1)
                .next_power_of_two()
                .trailing_zeros()
                .clamp(Self::MIN_BITS, Self::MAX_BITS);
            self.slots = zeroed_table(1 << bits).into_boxed_slice();
            self.shift = 64 - bits;
        }
    }

    #[inline(always)]
    fn get(&self, a: u32, b: u32) -> V {
        debug_assert_eq!(self.slots.len() as u64, 1u64 << (64 - self.shift));
        // SAFETY: `pos` is below `slots.len()`, by the shift `ready` set.
        let &(k, v, e) = unsafe { self.slots.get_unchecked(self.pos(a, b)) };
        if u64::from(a) << 32 | u64::from(b) == k && e == self.epoch { v } else { 0 }
    }

    #[inline(always)]
    fn put(&mut self, a: u32, b: u32, v: V) {
        debug_assert_eq!(self.slots.len() as u64, 1u64 << (64 - self.shift));
        self.writes += 1;
        let p = self.pos(a, b);
        observe!(self.used += usize::from(self.slots[p].2 != self.epoch););
        // SAFETY: as in `get`.
        *unsafe { self.slots.get_unchecked_mut(p) } = (u64::from(a) << 32 | u64::from(b), v, self.epoch);
    }

    fn clear(&mut self) {
        observe!(self.used = 0;);
        if self.writes != 0 {
            self.writes = 0;
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.slots.fill((0, 0, 0));
                self.epoch = 1;
            }
        }
    }
}

/// 2-way set-associative epoch-cleared lossy cache for `(V, V) -> bool`
/// definitional equality memos. Bounded memory (192 KiB max per worker),
/// O(1) clear, and zero hashbrown/rehash overhead.
#[derive(Clone, Copy, Default)]
struct EqSet {
    k0: u64,
    k1: u64,
    t0: u32,
    t1: u32,
}

const _: () = assert!(std::mem::size_of::<EqSet>() == 24);

struct EqualCache {
    sets: Box<[EqSet]>,
    epoch: u32,
    used: usize,
}

impl EqualCache {
    const BITS: u32 = 13; // 8,192 sets × 2 ways = 16,384 entries (192 KiB)
    const SHIFT: u32 = 64 - Self::BITS;

    fn new() -> Self {
        Self {
            sets: Box::new([]),
            epoch: 1,
            used: 0,
        }
    }

    #[inline(always)]
    fn idx(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> Self::SHIFT) as usize
    }

    #[inline(always)]
    fn get(&self, a: V, b: V) -> Option<bool> {
        if self.sets.is_empty() {
            return None;
        }
        let key = (u64::from(a) << 32) | u64::from(b);
        // SAFETY: `idx < 1 << BITS == self.sets.len()`.
        let s = unsafe { self.sets.get_unchecked(Self::idx(key)) };
        let ep = self.epoch;
        if s.k0 == key && (s.t0 >> 1) == ep {
            return Some((s.t0 & 1) != 0);
        }
        if s.k1 == key && (s.t1 >> 1) == ep {
            return Some((s.t1 & 1) != 0);
        }
        None
    }

    #[inline(always)]
    fn insert(&mut self, a: V, b: V, val: bool) {
        if self.sets.is_empty() {
            self.sets = vec![EqSet::default(); 1 << Self::BITS].into_boxed_slice();
        }
        let key = (u64::from(a) << 32) | u64::from(b);
        let ep = self.epoch;
        let tag = (ep << 1) | u32::from(val);
        // SAFETY: `idx < 1 << BITS == self.sets.len()`.
        let s = unsafe { self.sets.get_unchecked_mut(Self::idx(key)) };
        if s.k0 == key || (s.t0 >> 1) != ep {
            if (s.t0 >> 1) != ep {
                self.used += 1;
            }
            s.k0 = key;
            s.t0 = tag;
        } else if s.k1 == key || (s.t1 >> 1) != ep {
            if (s.t1 >> 1) != ep {
                self.used += 1;
            }
            s.k1 = key;
            s.t1 = tag;
        } else {
            s.k1 = s.k0;
            s.t1 = s.t0;
            s.k0 = key;
            s.t0 = tag;
        }
    }

    fn clear(&mut self) {
        if self.used != 0 {
            self.used = 0;
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 || self.epoch >= (1 << 31) {
                self.sets.fill(EqSet::default());
                self.epoch = 1;
            }
        }
    }

    fn len(&self) -> usize {
        self.used
    }
}

/// Direct-mapped epoch-cleared lossy cache for `(u32, u32) -> u32` memos
/// (`subs`, `univ_done`, `levels_done`, `univ_eq`).
struct PairCache<const BITS: u32> {
    slots: Box<[(u64, u32, u32)]>,
    epoch: u32,
    used: usize,
}

impl<const BITS: u32> PairCache<BITS> {
    const SHIFT: u32 = 64 - BITS;

    fn new() -> Self {
        Self {
            slots: Box::new([]),
            epoch: 1,
            used: 0,
        }
    }

    #[inline(always)]
    fn idx(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> Self::SHIFT) as usize
    }

    #[inline(always)]
    fn get(&self, a: u32, b: u32) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let key = (u64::from(a) << 32) | u64::from(b);
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let &(k, v, e) = unsafe { self.slots.get_unchecked(Self::idx(key)) };
        if k == key && e == self.epoch { Some(v) } else { None }
    }

    #[inline(always)]
    fn insert(&mut self, a: u32, b: u32, val: u32) {
        if self.slots.is_empty() {
            self.slots = vec![(0, 0, 0); 1 << BITS].into_boxed_slice();
        }
        let key = (u64::from(a) << 32) | u64::from(b);
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let slot = unsafe { self.slots.get_unchecked_mut(Self::idx(key)) };
        if slot.2 != self.epoch {
            self.used += 1;
        }
        *slot = (key, val, self.epoch);
    }

    fn clear(&mut self) {
        if self.used != 0 {
            self.used = 0;
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.slots.fill((0, 0, 0));
                self.epoch = 1;
            }
        }
    }

    fn len(&self) -> usize {
        self.used
    }
}

/// Direct-mapped epoch-cleared lossy cache for `V -> V` checked binders
/// (cleared after every declaration in O(1)).
struct BinderCache {
    slots: Box<[(V, V, u32)]>,
    epoch: u32,
    used: usize,
}

impl BinderCache {
    const BITS: u32 = 12; // 4,096 slots × 12 B = 48 KiB
    const SHIFT: u32 = 64 - Self::BITS;

    fn new() -> Self {
        Self {
            slots: Box::new([]),
            epoch: 1,
            used: 0,
        }
    }

    #[inline(always)]
    fn idx(v: V) -> usize {
        (u64::from(v).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> Self::SHIFT) as usize
    }

    #[inline(always)]
    fn get(&self, v: V) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let &(k, t, e) = unsafe { self.slots.get_unchecked(Self::idx(v)) };
        if k == v && e == self.epoch { Some(t) } else { None }
    }

    #[inline(always)]
    fn insert(&mut self, v: V, t: V) {
        if self.slots.is_empty() {
            self.slots = vec![(0, 0, 0); 1 << Self::BITS].into_boxed_slice();
        }
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let slot = unsafe { self.slots.get_unchecked_mut(Self::idx(v)) };
        if slot.2 != self.epoch {
            self.used += 1;
        }
        *slot = (v, t, self.epoch);
    }

    fn clear(&mut self) {
        if self.used != 0 {
            self.used = 0;
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.slots.fill((0, 0, 0));
                self.epoch = 1;
            }
        }
    }

    fn len(&self) -> usize {
        self.used
    }
}

/// Direct-mapped epoch-cleared lossy cache for `(V, V, V) -> V` local replacement.
#[derive(Clone, Copy, Default)]
struct ReplaceSlot {
    v: V,
    local: V,
    arg: V,
    res: V,
    epoch: u32,
}

struct ReplaceCache {
    slots: Box<[ReplaceSlot]>,
    epoch: u32,
    used: usize,
}

impl ReplaceCache {
    const BITS: u32 = 12; // 4,096 slots × 20 B = 80 KiB
    const SHIFT: u32 = 32 - Self::BITS;

    fn new() -> Self {
        Self {
            slots: Box::new([]),
            epoch: 1,
            used: 0,
        }
    }

    #[inline(always)]
    fn idx(v: V, local: V, arg: V) -> usize {
        (mix(fold(v, local), arg) >> Self::SHIFT) as usize
    }

    #[inline(always)]
    fn get(&self, v: V, local: V, arg: V) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let s = unsafe { self.slots.get_unchecked(Self::idx(v, local, arg)) };
        if s.v == v && s.local == local && s.arg == arg && s.epoch == self.epoch {
            Some(s.res)
        } else {
            None
        }
    }

    #[inline(always)]
    fn insert(&mut self, v: V, local: V, arg: V, res: V) {
        if self.slots.is_empty() {
            self.slots = vec![ReplaceSlot::default(); 1 << Self::BITS].into_boxed_slice();
        }
        // SAFETY: `idx < 1 << BITS == self.slots.len()`.
        let s = unsafe { self.slots.get_unchecked_mut(Self::idx(v, local, arg)) };
        if s.epoch != self.epoch {
            self.used += 1;
        }
        *s = ReplaceSlot { v, local, arg, res, epoch: self.epoch };
    }

    fn clear(&mut self) {
        if self.used != 0 {
            self.used = 0;
            self.epoch = self.epoch.wrapping_add(1);
            if self.epoch == 0 {
                self.slots.fill(ReplaceSlot::default());
                self.epoch = 1;
            }
        }
    }

    fn len(&self) -> usize {
        self.used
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
/// Values of a worker's own heap.
const OWN_HEAP_SIZE: u32 = 1 << 16;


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

/// A table of `n` zeros, written rather than allocated zeroed. Reading
/// zeroed (untouched) memory maps the shared zero page, and the first write
/// after it then copies the page and flushes every worker's TLB; writing
/// the zeros first faults each page in once, without either.
fn zeroed_table<T: Copy + Default>(n: usize) -> Vec<T> {
    let mut v = vec![T::default(); n];
    // One volatile write per page: the allocator may hand out untouched
    // zeroed pages, and the compiler may not drop writes it cannot see read.
    let stride = (4096 / std::mem::size_of::<T>().max(1)).max(1);
    let p = v.as_mut_ptr();
    for i in (0..n).step_by(stride) {
        // SAFETY: `i < n`, inside the allocation.
        unsafe { std::ptr::write_volatile(p.add(i), T::default()) };
    }
    v
}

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

/// Values after which the heap is cleared between declarations
/// (`AITP_HC_HEAP`). A larger heap serves more later declarations for more
/// memory.
pub(super) fn heap_limit() -> usize {
    heap_limit_override().unwrap_or(1_000_000)
}

/// Scale the shared heap's soft value limit with the input's expression count
/// unless `AITP_HC_HEAP` overrides it, so medium inputs (`init`, `cedar`) do
/// not allocate a 200+ MB heap for a 144–207 MB RSS budget.
pub(super) fn heap_limit_for(arena_nodes: usize) -> usize {
    heap_limit_override().unwrap_or_else(|| (arena_nodes / 24).clamp(262_144, 1_000_000))
}

/// Report peak RSS growth after each declaration (`AITP_RSS_TRACE`).
fn rss_trace() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("AITP_RSS_TRACE").is_some())
}

fn debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("AITP_HC_DEBUG").is_some())
}

pub(super) struct Hc {
    /// Where the heap comes from: one slot for all workers of a parallel
    /// check, or the kernel's own.
    slot: Arc<HeapSlot>,
    heap: Arc<Heap>,
    // The heap's tables, cached from `heap`, which keeps them alive.
    val: *const PackedVal,
    memo: *const Memo,
    args: *mut V,
    env: *mut Binding,
    pads: *const std::sync::atomic::AtomicU32,
    /// Whether other workers share the heap: then its values must not
    /// refer to this worker's own expressions.
    shared: bool,
    /// Set when the declaration must start over on a fresh heap.
    restart: bool,
    /// Entries of the heap this worker reserved.
    cursor: heap::Cursor,
    /// Free bound-variable masks by expression, direct-mapped.
    free: Vec<(u32, u128)>,
    free_budget: u32,
    eval: ValueCache,
    replaced: ReplaceCache,
    equal: EqualCache,
    checked_binders: BinderCache,
    /// The heap's substitutions this worker has looked up.
    subs: PairCache<10>,
    univ_done: PairCache<11>,
    levels_done: PairCache<11>,
    univ_eq: PairCache<11>,
    /// Canonical universe parameters for a declaration's own.
    canon: Vec<Univ>,
    ctors: HashMap<Name, Option<Ctor>>,
    names: Option<Names>,
    steps: u64,
    /// Steps after which the current computation stops: the declaration's
    /// limit, or a speculation's.
    budget: u64,
    speculating: bool,
    /// Closed numbers the fast evaluator may still compute in this
    /// declaration: it does not share work between calls, so many calls on
    /// related numbers redo what the heap would share.
    computations: u32,
    depth: u32,
    /// The visibility limit the evaluation cache's entries were checked
    /// under.
    eval_limit: u32,
}

// SAFETY: the raw pointers point into `heap`, which the `Hc` owns a share
// of; the heap's tables are safe to use from any thread (see `heap`).
unsafe impl Send for Hc {}

/// Constants the checker treats specially.
#[derive(Clone, Copy)]
struct Names {
    nat: Name,
    zero: Name,
    succ: Name,
    string: Name,
    yes: Name,
    no: Name,
    quot_mk: Name,
    quot_lift: Name,
    quot_ind: Name,
}

impl Default for Hc {
    fn default() -> Self {
        Self::new()
    }
}

impl Hc {
    pub(super) fn new() -> Self {
        Self::on(Arc::new(HeapSlot::new(heap_limit() as u32)))
    }

    /// Whether workers share one heap (`AITP_HC_SHARED=1`) or keep compact
    /// per-worker heaps reset in place (`AITP_HC_SHARED=0`).
    pub(in crate::kernel) fn use_shared_heap() -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| std::env::var("AITP_HC_SHARED").map_or(true, |v| v != "0"))
    }

    /// A worker's state on a private heap that resets in place (no 2nd gen).
    pub(super) fn on_private(max: u32) -> Self {
        Self::on(Arc::new(HeapSlot::private(max)))
    }

    /// A worker's state over the heaps of `slot`, which other workers share.
    pub(super) fn on_shared(slot: Arc<HeapSlot>) -> Self {
        let mut h = Self::on(slot);
        h.shared = true;
        h
    }

    /// A worker's state over the heaps of `slot`.
    pub(super) fn on(slot: Arc<HeapSlot>) -> Self {
        let heap = slot.current();
        let mut h = Self {
            val: heap.val.ptr(),
            memo: heap.memo.ptr(),
            args: heap.args.ptr(),
            env: heap.env.ptr(),
            pads: heap.pads.ptr(),
            slot,
            heap,
            shared: false,
            restart: false,
            cursor: heap::Cursor::default(),
            free: Vec::new(),
            free_budget: 0,
            eval: ValueCache::new(),
            replaced: ReplaceCache::new(),
            equal: EqualCache::new(),
            checked_binders: BinderCache::new(),
            subs: PairCache::new(),
            univ_done: PairCache::new(),
            levels_done: PairCache::new(),
            univ_eq: PairCache::new(),
            canon: Vec::new(),
            ctors: HashMap::default(),
            names: None,
            steps: 0,
            budget: STEP_LIMIT,
            speculating: false,
            computations: 0,
            depth: 0,
            eval_limit: 0,
        };
        h.forget();
        h
    }

    /// The same heap for a worker's next kernel, with its caches of the
    /// heap kept: they hold of the heap's values whatever kernel asks.
    pub(super) fn reuse(old: Hc) -> Hc {
        old
    }

    /// Share the heaps of `slot` with other workers from now on.
    pub(super) fn join(&mut self, slot: Arc<HeapSlot>) {
        self.shared = true;
        if !Arc::ptr_eq(&self.slot, &slot) {
            let heap = slot.current();
            self.slot = slot;
            self.adopt(heap);
        }
    }

    /// Move to `heap`, forgetting what this worker remembered of the old one.
    fn adopt(&mut self, heap: Arc<Heap>) {
        self.val = heap.val.ptr();
        self.memo = heap.memo.ptr();
        self.args = heap.args.ptr();
        self.env = heap.env.ptr();
        self.pads = heap.pads.ptr();
        self.heap = heap;
        self.cursor = heap::Cursor::default();
        self.forget();
    }

    /// Forget the caches of the heap's values.
    fn forget(&mut self) {
        observe!(attr::update(|s| {
            s.clears.push(serde_json::json!({"reason":"heap", "scope":"heap", "before":self.tables()}));
        }););
        #[cfg(feature = "profile")]
        crate::profiler::count(crate::profiler::Counter::HcClear, 1);
        if std::env::var_os("AITP_HC_MEMO").is_some() {
            self.report();
        }
        if !self.free.is_empty() {
            self.free.fill((0, 0));
        }
        self.eval.clear();
        self.replaced.clear();
        self.equal.clear();
        self.checked_binders.clear();
        self.subs.clear();
        self.univ_done.clear();
        self.levels_done.clear();
        self.restart = false;
    }

    fn report(&self) {
        let h = &*self.heap;
        let n = h.values() as usize;
        // SAFETY: the first `n` entries were written (or are zero).
        let memo = unsafe { std::slice::from_raw_parts(self.memo, n) };
        let c = |f: fn(&Memo) -> u32| memo.iter().filter(|m| f(m) != 0).count();
        eprintln!(
            "MEMO gen {} n {} ty {} core {} delta {} top {} | args {} env {} subs {} | equal {} replaced {} binders {} univ {} levels {}",
            h.generation, n, c(|m| m.ty.load(Relaxed)), c(|m| m.core.load(Relaxed) & !SIDE),
            c(|m| m.delta.load(Relaxed) & !SIDE), c(|m| m.top.load(Relaxed)),
            h.args_count(), h.row_count(), h.subs(), self.equal.len(), self.replaced.len(),
            self.checked_binders.len(), self.univ_done.len(), self.levels_done.len()
        );
    }

    /// Start over on a fresh heap. Needed whenever the arena is truncated
    /// under values of this heap, and to bound the heap.
    pub(super) fn clear(&mut self, _reason: &str) {
        if self.heap.values() <= 2 && self.heap.row_count() <= 1 {
            return;
        }
        CLEARS.fetch_add(1, Relaxed);
        if !self.shared
            && self.heap.soft >= self.slot.max()
            && let Some(heap) = Arc::get_mut(&mut self.heap)
        {
            heap.reset_in_place();
            self.cursor = heap::Cursor::default();
            self.forget();
            return;
        }
        let next = self.slot.retire(&self.heap);
        self.adopt(next);
    }

    /// Move to the slot's current heap if the heap retired or should;
    /// whether it moved.
    fn renew(&mut self) -> bool {
        if self.shared && self.heap.generation != self.slot.generation() {
            let next = self.slot.current();
            self.adopt(next);
            return true;
        }
        if self.heap.retiring() {
            CLEARS.fetch_add(1, Relaxed);
            if !self.shared
                && self.heap.soft >= self.slot.max()
                && let Some(heap) = Arc::get_mut(&mut self.heap)
            {
                heap.reset_in_place();
                self.cursor = heap::Cursor::default();
                self.forget();
                return true;
            }
            let next = self.slot.retire(&self.heap);
            self.adopt(next);
            return true;
        }
        false
    }

    pub(super) fn is_shared(&self) -> bool {
        self.shared
    }

    fn too_large(&self) -> bool {
        self.eval.writes > 2 * self.heap.soft as usize
    }
}

impl Kernel {
    /// Check a definition, theorem, axiom, or untrusted declaration on
    /// hash-consed values.
    pub(super) fn hc_check(
        &mut self,
        name: Name,
        params: &[Name],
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
            return self.with_own_heap(|k| {
                k.hc.clear("untrusted");
                let ok = k.hc_check_here(name, params, ty, value, theorem);
                k.hc.clear("untrusted");
                ok
            });
        }
        let inputs = [Some(ty), value];
        if self.hc.is_shared() && self.h_overlay(inputs.iter().flatten().copied()) {
            return self.with_own_heap(|k| k.hc_check_here(name, params, ty, value, theorem));
        }
        self.hc_check_here(name, params, ty, value, theorem)
    }

    fn hc_check_here(
        &mut self,
        name: Name,
        params: &[Name],
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        self.hc_begin();
        let mut result = self.hc_declaration(params, ty, value, theorem);
        // A declaration that filled the heap's room starts over on a heap of
        // its own, larger each time.
        let mut size = self.hc.heap.soft.saturating_mul(4);
        while result.is_err() && self.hc.restart && size < ABS / 8 {
            RESTARTS.fetch_add(1, Relaxed);
            self.h_reset_after_stop();
            let own = Hc::on(Arc::new(HeapSlot::fixed(size)));
            let shared = std::mem::replace(&mut self.hc, own);
            self.hc_begin();
            result = self.hc_declaration(params, ty, value, theorem);
            let own = std::mem::replace(&mut self.hc, shared);
            self.hc.steps += own.steps;
            self.hc.restart = own.restart;
            size = size.saturating_mul(4);
        }
        self.hc_end(name, result)
    }

    /// Whether any of `inputs` is this worker's own expression.
    fn h_overlay(&self, mut inputs: impl Iterator<Item = ExprId>) -> bool {
        let base = self.arena.base_len();
        inputs.any(|e| e.raw() as usize >= base)
    }

    /// Run `f` on this worker's own heap: values of its own expressions
    /// cannot go on the shared heap, where other workers would read them as
    /// theirs.
    #[inline(never)]
    fn with_own_heap<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        OWN_HEAP.fetch_add(1, Relaxed);
        let own = self.hc_own.take().unwrap_or_else(|| Hc::on(Arc::new(HeapSlot::new(OWN_HEAP_SIZE))));
        let shared = std::mem::replace(&mut self.hc, own);
        let high = std::mem::replace(&mut self.hc_high, self.own_high);
        let r = f(self);
        self.own_high = std::mem::replace(&mut self.hc_high, high);
        let own = std::mem::replace(&mut self.hc, shared);
        self.hc_own = Some(own);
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
            || (limit < self.hc.heap.limit.load(Relaxed)
                && self.mentions_constant_from(parameters.iter().chain(fields).copied(), limit))
        {
            FIELD_SORTS_SKIPPED.fetch_add(1, Relaxed);
            return None;
        }
        if self.hc.is_shared() && self.h_overlay(parameters.iter().chain(fields).copied()) {
            return self.with_own_heap(|k| k.hc_field_sorts_here(params, parameters, fields, limit));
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
        self.hc_begin_under(limit.max(self.hc.heap.limit.load(Relaxed)));
        let result: R<Vec<Univ>> = (|| {
            let own: Vec<Univ> = params.iter().map(|&n| Univ::param(n)).collect();
            let mut env = self.h_root(Params::from_names(params), Levels::from_univs(&own))?;
            for &p in parameters {
                let d = self.h_eval(p, env)?;
                let x = self.h_local(d)?;
                env = self.h_push(env, x)?;
            }
            let mut sorts = Vec::with_capacity(fields.len());
            for &f in fields {
                let d = self.h_eval(f, env)?;
                sorts.push(self.h_sort(d)?);
                let x = self.h_local(d)?;
                env = self.h_push(env, x)?;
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
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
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
        self.hc.depth = 0;
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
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
        self.hc.restart = false;
        if self.hc.renew() {
            CLEAR_SIZE.fetch_add(1, Relaxed);
        } else if self.hc.too_large() {
            CLEAR_SIZE.fetch_add(1, Relaxed);
            self.hc.clear("size");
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
            self.hc.checked_binders.clear();
        }
        self.hc.heap.limit.fetch_max(limit, Relaxed);
        self.hc.eval_limit = seen;
        self.hc.eval.ready(self.arena.checkpoint());
        if self.hc.names.is_none() {
            self.hc.names = Some(Names {
                nat: Name::new(super::literal::NAT),
                zero: Name::new(super::literal::NAT_ZERO),
                succ: Name::new(super::literal::NAT_SUCC),
                string: Name::new(super::literal::STRING),
                yes: Name::new("s4:Bools4:true"),
                no: Name::new("s4:Bools5:false"),
                quot_mk: Name::new("s4:Quots2:mk"),
                quot_lift: Name::new("s4:Quots4:lift"),
                quot_ind: Name::new("s4:Quots3:ind"),
            });
        }
        self.hc.steps = 0;
        self.hc.depth = 0;
        self.hc.budget = STEP_LIMIT;
        self.hc.speculating = false;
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
        if rss_trace() {
            static LAST: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let hwm = std::fs::read_to_string("/proc/self/status").ok().and_then(|s| {
                s.lines().find(|l| l.starts_with("VmHWM:")).and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
            }).unwrap_or(0);
            if hwm > LAST.swap(hwm, Relaxed) {
                eprintln!("HWM {hwm} KB after {name} steps {steps} vals {}", self.hc.heap.values());
            }
        }
        if crate::diag::level() >= crate::diag::BASIC {
            STEPS.fetch_add(steps, Relaxed);
        }
        if steps >= step_report() {
            eprintln!("ST {steps} {} {name} @{}", self.hc.heap.values(), self.line);
        }
        match result {
            Ok(()) => {
                ACCEPTED.fetch_add(1, Relaxed);
                true
            }
            Err(Stop(line)) => {
                STOPPED.fetch_add(1, Relaxed);
                if debug() {
                    eprintln!("HC STOP line {} at {line} after {steps} steps", self.line);
                }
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
        debug_assert!(v < self.hc.heap.values());
        // SAFETY: values are only made by `h_v` and `h_reg`, which publish
        // them written.
        unsafe { (*self.hc.val.add(v as usize)).unpack() }
    }

    /// What the heap remembers of `v`.
    #[inline(always)]
    fn m(&self, v: V) -> &Memo {
        // SAFETY: as in `h_node`.
        unsafe { &*self.hc.memo.add(v as usize) }
    }

    /// The heap is full: the declaration starts over on a fresh one.
    #[cold]
    fn h_full(&mut self, _: heap::Full) -> Stop {
        self.hc.restart = true;
        Stop(line!())
    }

    #[inline]
    fn h_v(&mut self, t: Val) -> R<V> {
        let hash = fingerprint(t);
        let pv = t.pack();
        let val = self.hc.val;
        // SAFETY: indices from the index are published values.
        let found = self.hc.heap.find(hash, |j| unsafe { *val.add(j as usize) } == pv);
        if found != 0 {
            return Ok(found);
        }
        self.h_v_new(t, pv, hash)
    }

    #[inline(never)]
    fn h_v_new(&mut self, t: Val, pv: PackedVal, hash: u32) -> R<V> {
        let heap = &*self.hc.heap;
        let (val, memo) = (self.hc.val, self.hc.memo);
        let top = |v: V| {
            // SAFETY: a published value.
            unsafe { (*memo.add(v as usize)).top.load(Relaxed) }
        };
        let env = self.hc.env;
        let row_max = |s: Scope| {
            if s.0 & ABS != 0 {
                (s.0 & !ABS).max(s.1)
            } else {
                // SAFETY: a published row.
                unsafe { (*env.add(s.1 as usize)).vmax }
            }
        };
        let need = || match t {
            Local(_, ty) => ty,
            Proj(_, _, x) => x,
            Pi(d, s) | Lam(d, s) => d.max(row_max(s)),
            Let(d, x, b) => d.max(x).max(b),
            _ => 0,
        };
        let result = heap.intern(
            &mut self.hc.cursor,
            need,
            hash,
            // SAFETY: indices from the index are published values.
            |j| unsafe { *val.add(j as usize) } == pv,
            |id, _| {
                let top = match t {
                    Local(i, ty) => merge(top(ty), mark(i)),
                    App(..) => unreachable!(),
                    Proj(_, _, x) => top(x),
                    Pi(d, s) | Lam(d, s) => merge(top(d), if s.0 & ABS != 0 {
                        merge(top(s.1), top(s.0 & !ABS))
                    } else {
                        // SAFETY: a published row.
                        unsafe { (*env.add(s.1 as usize)).top }
                    }),
                    Let(d, x, b) => merge(merge(top(d), top(x)), top(b)),
                    _ => 0,
                };
                // SAFETY: a reserved, unpublished slot.
                unsafe {
                    (*memo.add(id as usize)).top.store(top, Relaxed);
                    (val as *mut PackedVal).add(id as usize).write(pv);
                }
                Ok(())
            },
        );
        match result {
            Ok(v) => {
                observe!(observe::created(t););
                Ok(v)
            }
            Err(full) => Err(self.h_full(full)),
        }
    }

    #[inline]
    fn h_app(&mut self, f: V, x: V) -> R<V> {
        self.h_apps(f, &[x])
    }

    fn h_apps(&mut self, f: V, xs: &[V]) -> R<V> {
        if xs.is_empty() {
            return Ok(f);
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

    /// Intern an application of a non-application head.
    #[inline]
    fn h_reg(&mut self, f: V, xs: &[V]) -> R<V> {
        let mut hash = f;
        for &x in xs {
            hash = fold(hash, x);
        }
        let n = xs.len() as u32;
        let hash = mix(hash, n);
        let head_w0 = (TAG_APP << VAL_TAG_SHIFT) | f;
        let (val, args) = (self.hc.val, self.hc.args);
        // SAFETY: indices from the index are published values, whose
        // arguments were written before them.
        let found = self.hc.heap.find(hash, |j| {
            let pv = unsafe { *val.add(j as usize) };
            pv.0 == head_w0
                && pv.2 == n
                && same_args(xs, unsafe {
                    std::slice::from_raw_parts(args.add(pv.1 as usize), n as usize)
                })
        });
        if found != 0 {
            return Ok(found);
        }
        self.h_reg_new(f, xs, hash)
    }

    #[inline(never)]
    fn h_reg_new(&mut self, f: V, xs: &[V], hash: u32) -> R<V> {
        let n = u32::try_from(xs.len()).expect("application arity");
        let head_w0 = (TAG_APP << VAL_TAG_SHIFT) | f;
        let heap = &*self.hc.heap;
        let (val, memo, args) = (self.hc.val, self.hc.memo, self.hc.args);
        let result = heap.intern(
            &mut self.hc.cursor,
            || {
                let mut need = f;
                for &x in xs {
                    need = need.max(x);
                }
                need
            },
            hash,
            // SAFETY: indices from the index are published values, whose
            // arguments were written before them.
            |j| {
                let pv = unsafe { *val.add(j as usize) };
                pv.0 == head_w0
                    && pv.2 == n
                    && same_args(xs, unsafe {
                        std::slice::from_raw_parts(args.add(pv.1 as usize), n as usize)
                    })
            },
            |id, cur| {
                let top = |v: V| unsafe { (*memo.add(v as usize)).top.load(Relaxed) };
                let mut t = top(f);
                for &x in xs {
                    t = merge(t, top(x));
                }
                let start = heap.reserve_args(cur, n)?;
                // SAFETY: reserved, unpublished slots.
                unsafe {
                    std::ptr::copy_nonoverlapping(xs.as_ptr(), args.add(start as usize), xs.len());
                    (*memo.add(id as usize)).top.store(t, Relaxed);
                    (val as *mut PackedVal)
                        .add(id as usize)
                        .write(PackedVal(head_w0, start, n));
                }
                Ok(())
            },
        );
        match result {
            Ok(v) => {
                observe!(observe::created(self.h_node(v)); attr::size("args", xs.len()););
                Ok(v)
            }
            Err(full) => Err(self.h_full(full)),
        }
    }

    /// A local that occurs nowhere else in the heap.
    fn h_local(&mut self, ty: V) -> R<V> {
        let unique = self.hc.heap.unique();
        if unique >= ABS {
            return Err(self.h_full(heap::Full));
        }
        self.h_v(Local(ABS | unique, ty))
    }

    #[inline(always)]
    fn h_top(&self, v: V) -> u32 {
        // Top is eager. A zero mask is a valid hit, never a cache miss.
        hc_count!(Counter::TopHit);
        self.m(v).top.load(Relaxed)
    }

    /// The memoized type of `v` (0 if none; with `ABS`, for conversion
    /// only).
    #[inline(always)]
    pub(super) fn h_memo_ty(&self, v: V) -> V {
        self.m(v).ty.load(Acquire)
    }

    /// Record `t` as the checked type of `v`.
    #[inline(always)]
    pub(super) fn h_set_ty(&self, v: V, t: V) {
        self.m(v).ty.store(t, Release);
    }

    /// Record `t` as a type of `v` for conversion only, unless one is known.
    #[inline(always)]
    pub(super) fn h_set_ty_for_conversion(&self, v: V, t: V) {
        let _ = self.m(v).ty.compare_exchange(0, t | ABS, Release, Relaxed);
    }

    /// The memoized weak head normal form of `v` (0 if none).
    #[inline(always)]
    pub(super) fn h_memo_wh(&self, v: V) -> V {
        let word = if self.m(v).core.load(Acquire) & SIDE != 0 { self.hc.heap.wh.get(v) } else { 0 };
        hc_count!(if word != 0 { Counter::WhHit } else { Counter::WhMiss });
        word
    }

    pub(super) fn h_set_wh(&mut self, v: V, r: V) {
        if self.hc.heap.wh.insert(v, r) {
            self.m(v).core.fetch_or(SIDE, Release);
        }
    }

    /// The memoized origin of `v` (0 if none).
    #[inline(always)]
    pub(super) fn h_memo_origin(&self, v: V) -> u32 {
        let word = if self.m(v).delta.load(Acquire) & SIDE != 0 { self.hc.heap.origin.get(v) } else { 0 };
        hc_count!(if word != 0 { Counter::OriginHit } else { Counter::OriginMiss });
        word
    }

    fn h_set_origin(&mut self, v: V, e: u32) {
        if self.hc.heap.origin.insert(v, e) {
            self.m(v).delta.fetch_or(SIDE, Release);
        }
    }

    #[inline(always)]
    pub(super) fn h_memo_core(&self, v: V) -> V {
        let word = self.m(v).core.load(Acquire) & !SIDE;
        hc_count!(if word != 0 { Counter::CoreHit } else { Counter::CoreMiss });
        word
    }

    pub(super) fn h_set_core(&mut self, v: V, c: V) {
        set_once(&self.m(v).core, c);
    }

    #[inline(always)]
    pub(super) fn h_memo_delta(&self, v: V) -> V {
        let word = self.m(v).delta.load(Acquire) & !SIDE;
        hc_count!(if word != 0 { Counter::DeltaHit } else { Counter::DeltaMiss });
        word
    }

    pub(super) fn h_set_delta(&mut self, v: V, d: V) {
        set_once(&self.m(v).delta, d);
    }

    #[inline(always)]
    fn h_scope_top(&self, s: Scope) -> u32 {
        if s.0 & ABS != 0 {
            merge(self.h_top(s.1), self.h_top(s.0 & !ABS))
        } else {
            self.h_row(s.1).top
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
        debug_assert!(env < self.hc.heap.row_count());
        // SAFETY: rows are only made by `h_push` and `h_root_of`, which
        // publish them written.
        unsafe { &*self.hc.env.add(env as usize) }
    }

    /// A local of type `domain` that does not occur in `top`: the same one
    /// every time, so that opening the same binder gives the same body.
    #[inline]
    fn h_eigen(&mut self, domain: V, top: u32) -> R<V> {
        let used = merge(top, self.h_top(domain));
        self.h_v(Local(fresh(used, domain), domain))
    }

    fn h_abstract_pi(&mut self, x: V, b: V) -> R<V> {
        let Local(_, ty) = self.h_node(x) else {
            unreachable!()
        };
        self.h_v(Pi(ty, Scope(ABS | x, b)))
    }

    #[inline(always)]
    fn h_head(&self, v: V) -> V {
        debug_assert!(v < self.hc.heap.values());
        // SAFETY: `v` is a published value in `heap`.
        let w0 = unsafe { (*self.hc.val.add(v as usize)).0 };
        if (w0 >> VAL_TAG_SHIFT) == TAG_APP {
            w0 & VAL_ID_MASK
        } else {
            v
        }
    }

    #[inline(always)]
    fn h_slice(&self, v: V) -> &[V] {
        debug_assert!(v < self.hc.heap.values());
        // SAFETY: `v` is a published value in `heap`, whose arguments were
        // written before it.
        let pv = unsafe { *self.hc.val.add(v as usize) };
        if (pv.0 >> VAL_TAG_SHIFT) == TAG_APP {
            unsafe { std::slice::from_raw_parts(self.hc.args.add(pv.1 as usize), pv.2 as usize) }
        } else {
            &[]
        }
    }

    #[inline(always)]
    fn h_raw(&self, v: V) -> PackedVal {
        debug_assert!(v < self.hc.heap.values());
        // SAFETY: `v` is a published value in `heap`.
        unsafe { *self.hc.val.add(v as usize) }
    }

    #[inline]
    fn h_args_of(&self, v: V) -> Args {
        Args::from_slice(self.h_slice(v))
    }

    #[inline(always)]
    fn h_start(&mut self) -> R<()> {
        self.hc.steps += 1;
        if self.hc.steps >= self.hc.budget || self.hc.depth >= DEPTH_LIMIT {
            observe!(attr::trace(|| serde_json::json!({
                "event":"stop", "step":self.hc.steps, "budget":self.hc.budget,
                "depth":self.hc.depth, "result":"stop",
                "reason":if self.hc.steps >= self.hc.budget { "budget" } else { "depth" }
            })););
            stop!();
        }
        self.hc.depth += 1;
        Ok(())
    }

    #[inline(always)]
    fn h_finish(&mut self) {
        self.hc.depth -= 1;
    }

    // -----------------------------------------------------------------------
    // Universes

    /// The substitution of `levels` for `params`.
    fn h_bind(&mut self, params: Params, levels: Levels) -> R<u32> {
        if params.is_empty() && levels.is_empty() {
            return Ok(0);
        }
        let hit = self.hc.subs.get(params.raw(), levels.raw());
        hc_count!(if hit.is_some() { Counter::SubsMapHit } else { Counter::SubsMapMiss });
        if let Some(s) = hit {
            return Ok(s);
        }
        let s = match self.hc.heap.bind(params, levels) {
            Ok(s) => s,
            Err(full) => return Err(self.h_full(full)),
        };
        self.hc.subs.insert(params.raw(), levels.raw(), s);
        Ok(s)
    }

    fn h_univ(&mut self, u: Univ, sub: u32) -> R<Univ> {
        if !u.has_param() {
            return Ok(u);
        }
        let hit = self.hc.univ_done.get(u.raw(), sub);
        hc_count!(if hit.is_some() { Counter::UnivDoneHit } else { Counter::UnivDoneMiss });
        if let Some(r) = hit {
            return Ok(Univ::from_raw(r));
        }
        let (params, levels) = self.hc.heap.sub(sub);
        let Some(r) = subst_univ(u, params.as_slice(), levels.as_slice()) else {
            stop!();
        };
        self.hc.univ_done.insert(u.raw(), sub, r.raw());
        Ok(r)
    }

    fn h_levels(&mut self, ls: Levels, sub: u32) -> R<Levels> {
        if !ls.has_param() {
            return Ok(ls);
        }
        let hit = self.hc.levels_done.get(ls.raw(), sub);
        hc_count!(if hit.is_some() { Counter::LevelsDoneHit } else { Counter::LevelsDoneMiss });
        if let Some(r) = hit {
            return Ok(Levels::from_raw(r));
        }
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
        self.hc.levels_done.insert(ls.raw(), sub, r.raw());
        Ok(r)
    }

    fn h_univ_eq(&mut self, a: Univ, b: Univ) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let (x, y) = if a.raw() < b.raw() { (a.raw(), b.raw()) } else { (b.raw(), a.raw()) };
        let hit = self.hc.univ_eq.get(x, y);
        hc_count!(if hit.is_some() { Counter::UnivEqHit } else { Counter::UnivEqMiss });
        if let Some(r) = hit {
            return Ok(r != 0);
        }
        let r = self.level_eq(a, b).map_err(|_| Stop(line!()))?;
        self.hc.univ_eq.insert(x, y, u32::from(r));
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
        while self.hc.canon.len() < n {
            let s = format!("_hc{}", self.hc.canon.len());
            let name = Name::new(&format!("s{}:{s}", s.len()));
            self.hc.canon.push(Univ::param(name));
        }
        Levels::from_univs(&self.hc.canon[..n])
    }

    // -----------------------------------------------------------------------
    // Environments

    fn h_root(&mut self, params: Params, levels: Levels) -> R<Env> {
        let sub = self.h_bind(params, levels)?;
        self.h_root_of(sub)
    }

    #[inline(always)]
    fn h_root_of(&mut self, sub: u32) -> R<Env> {
        if sub == 0 {
            return Ok(0);
        }
        match self.hc.heap.root(&mut self.hc.cursor, sub) {
            Ok(env) => Ok(env),
            Err(full) => Err(self.h_full(full)),
        }
    }

    #[inline(always)]
    fn h_push(&mut self, env: Env, x: V) -> R<Env> {
        // Most pushes find their row: look it up without the work of
        // making one.
        let found = if x == PLACEHOLDER {
            // SAFETY: `env` is a published row, below the capacity of `pads`.
            unsafe { &*self.hc.pads.add(env as usize) }.load(Acquire)
        } else {
            self.hc.heap.find_row(x, env)
        };
        if found != 0 {
            return Ok(found);
        }
        self.h_push_new(env, x)
    }

    #[inline(never)]
    fn h_push_new(&mut self, env: Env, x: V) -> R<Env> {
        // SAFETY: `env` is a published row, below the capacity of `pads`.
        let pad = unsafe { &*self.hc.pads.add(env as usize) };
        let rows = self.hc.env;
        let memo = self.hc.memo;
        // Only a new row reads its parent: most pushes find theirs.
        let write = move |id: Env| {
            // SAFETY: `env` is a published row and `x` a published value;
            // `id` is a reserved, unpublished row.
            unsafe {
                let parent = &*rows.add(env as usize);
                // `anc[1]` is the `ANC_STRIDE`-th (4th) ancestor: parent -> p2 -> p3 -> p4.
                let p2 = parent.anc[0];
                let p3 = (*rows.add(p2 as usize)).anc[0];
                let p4 = (*rows.add(p3 as usize)).anc[0];
                let b = Binding {
                    slot: x,
                    sub: parent.sub,
                    anc: [env, p4],
                    top: merge(parent.top, (*memo.add(x as usize)).top.load(Relaxed)),
                    vmax: parent.vmax.max(x),
                };
                rows.add(id as usize).write(b);
            }
            Ok(())
        };
        let made = if x == PLACEHOLDER {
            self.hc.heap.reserve_row(&mut self.hc.cursor).and_then(|id| write(id).map(|()| id)).map(|id| {
                match pad.compare_exchange(0, id, Release, Acquire) {
                    Ok(_) => id,
                    Err(now) => now,
                }
            })
        } else {
            self.hc.heap.intern_row(&mut self.hc.cursor, x, env, write)
        };
        match made {
            Ok(id) => {
                observe!(attr::binding_depth(|| {
                    let mut depth = 0;
                    let mut row = *self.h_row(id);
                    while row.slot != 0 {
                        depth += 1;
                        row = *self.h_row(row.anc[0]);
                    }
                    depth
                }););
                Ok(id)
            }
            Err(full) => Err(self.h_full(full)),
        }
    }

    /// The environment of `body` under a binder bound to `x`.
    #[inline(always)]
    fn h_extend(&mut self, env: Env, x: V, body: ExprId) -> R<Env> {
        match self.arena.bvar_mask(body) {
            0 => {
                let sub = self.h_row(env).sub;
                self.h_root_of(sub)
            }
            mask if mask & 1 == 0 => self.h_push(env, PLACEHOLDER),
            _ => self.h_push(env, x),
        }
    }

    fn h_inst(&mut self, s: Scope, arg: V) -> R<V> {
        if s.0 & ABS != 0 {
            return self.h_replace(s.1, s.0 & !ABS, arg);
        }
        let body = expr(s.0);
        let env = self.h_extend(s.1, arg, body)?;
        self.h_eval(body, env)
    }

    #[inline(always)]
    fn h_outer(&self, mut env: Env, i: u32) -> Env {
        let mut n = i;
        while n >= ANC_STRIDE {
            env = (*self.h_row(env)).anc[1];
            n -= ANC_STRIDE;
        }
        while n != 0 {
            env = (*self.h_row(env)).anc[0];
            n -= 1;
        }
        env
    }

    #[inline(always)]
    fn h_slot(&self, mut env: Env, i: u32) -> R<V> {
        // Row numbers say nothing of depth: workers number rows from blocks
        // of their own, so a row may be numbered below its parent. A walk
        // past the outermost binder reaches a root (slot 0), which links to
        // itself; stopping there bounds the walk by the depth.
        let mut n = i;
        while n >= ANC_STRIDE {
            let row = self.h_row(env);
            if row.slot == 0 {
                stop!();
            }
            env = row.anc[1];
            n -= ANC_STRIDE;
        }
        while n != 0 {
            env = (*self.h_row(env)).anc[0];
            n -= 1;
        }
        let v = (*self.h_row(env)).slot;
        if v == 0 {
            stop!();
        }
        Ok(v)
    }

    /// The exact free bound variables of `e` below 127 (all of them, if
    /// any is above or the search gives up).
    fn h_free_mask(&mut self, e: ExprId, depth: u16) -> u128 {
        let small = self.arena.bvar_mask(e);
        if small & crate::arena::interner::BVAR_MASK_OVERFLOW == 0 {
            return u128::from(small);
        }
        if depth == 0 || self.hc.free_budget == 0 {
            return u128::MAX;
        }
        self.hc.free_budget -= 1;
        if self.hc.free.is_empty() {
            self.hc.free = zeroed_table(1 << 11);
        }
        let bucket = (e.raw() & 2047) as usize;
        let (prior, m) = self.hc.free[bucket];
        hc_count!(if prior == e.raw() { Counter::FreeHit } else { Counter::FreeMiss });
        if prior == e.raw() {
            return m;
        }
        let outer = |m: u128| if m == u128::MAX { m } else { m >> 1 };
        let mask = match self.arena.get(e) {
            Node::Bvar(b) => {
                if b < 127 {
                    1 << b
                } else {
                    u128::MAX
                }
            }
            Node::App(f, a) => self.h_free_mask(f, depth - 1) | self.h_free_mask(a, depth - 1),
            Node::Pi(d, b) | Node::Lam(d, b) => {
                self.h_free_mask(d, depth - 1) | outer(self.h_free_mask(b, depth - 1))
            }
            Node::Proj(_, _, x) => self.h_free_mask(x, depth - 1),
            Node::Let(t, x, b) => {
                self.h_free_mask(t, depth - 1)
                    | self.h_free_mask(x, depth - 1)
                    | outer(self.h_free_mask(b, depth - 1))
            }
            _ => 0,
        };
        self.hc.free[bucket] = (e.raw(), mask);
        mask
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
        let needs = self.arena.bvar_mask(b);
        let open = self.arena.has_univ_param(b);
        let top = *self.h_row(env);
        let sub = if open { top.sub } else { 0 };
        let scope = self.h_root_of(sub)?;
        if top.slot == 0 || needs < 2 {
            return Ok(Scope(b.raw(), scope));
        }
        let mask = if needs & crate::arena::interner::BVAR_MASK_OVERFLOW != 0 {
            self.hc.free_budget = 4096;
            self.h_free_mask(b, 192)
        } else {
            u128::from(needs)
        };
        if mask == u128::MAX {
            return Ok(Scope(b.raw(), env));
        }
        self.h_capture_mask(b, env, scope, mask >> 1)
    }

    fn h_capture_mask(&mut self, e: ExprId, env: Env, root: Env, mut fields: u128) -> R<Scope> {
        let mut scope = root;
        let mut old = env;
        // Written below `len` before being read: not zeroed first.
        let mut xs = [std::mem::MaybeUninit::<u32>::uninit(); 128];
        let mut len = 0;
        let mut last = 0;
        while fields != 0 {
            let row = *self.h_row(old);
            if row.slot == 0 {
                stop!();
            }
            let slot = if fields & 1 == 0 { PLACEHOLDER } else { row.slot };
            xs[len].write(slot);
            len += 1;
            if slot != row.slot {
                last = len;
                scope = row.anc[0];
            }
            old = row.anc[0];
            fields >>= 1;
        }
        if old != root {
            last = len;
            scope = root;
        } else if last == 0 {
            return Ok(Scope(e.raw(), env));
        }
        for x in xs[..last].iter().rev() {
            // SAFETY: the first `len` (>= `last`) entries were written.
            scope = self.h_push(scope, unsafe { x.assume_init() })?;
        }
        Ok(Scope(e.raw(), scope))
    }

    // -----------------------------------------------------------------------
    // Evaluation

    #[inline(always)]
    fn h_eval(&mut self, e: ExprId, env: Env) -> R<V> {
        let (word, meta) = self.arena.word_meta(e);
        if let Some(i) = crate::arena::packed::as_bvar(word) {
            return self.h_slot(env, u32::try_from(i).map_err(|_| Stop(line!()))?);
        }
        let mask = meta & crate::arena::interner::BVAR_MASK_ALL_BITS;
        let key = if mask != 0 {
            if mask & crate::arena::interner::META_OVERFLOW_BIT != 0 {
                let min_bv = u32::from(mask & crate::arena::interner::META_OVERFLOW_MIN_MASK);
                if min_bv == 0 {
                    env
                } else {
                    self.h_outer(env, min_bv)
                }
            } else if mask & 1 != 0 {
                env
            } else {
                self.h_outer(env, mask.trailing_zeros())
            }
        } else if meta & crate::arena::interner::UNIV_PARAM_BIT == 0 {
            0
        } else {
            (*self.h_row(env)).sub
        };
        let cached = self.hc.eval.get(e.raw(), key);
        hc_count!(if cached != 0 { Counter::EvalHit } else { Counter::EvalMiss });
        observe!(attr::size("eval.probes", 1););
        if cached != 0 {
            return Ok(cached);
        }
        if let Some((f, a)) = crate::arena::packed::as_app(word) {
            return self.h_eval_app(e, f, a, env, key);
        }
        self.h_evaluate(e, self.arena.get(e), env, key)
    }

    /// An application, kept apart from the larger evaluator frame: it is
    /// the most frequent cache miss.
    #[inline(never)]
    fn h_eval_app(&mut self, e: ExprId, f: ExprId, a: ExprId, env: Env, key: Env) -> R<V> {
        self.h_start()?;
        let v = self.h_eval_call(f, a, env)?;
        self.h_finish();
        self.hc.eval.put(e.raw(), key, v);
        if key == 0 {
            self.h_note_origin(e, v);
        }
        Ok(v)
    }

    /// Remember that `v` is the value of `e` when `e` is a closed,
    /// universe-free base expression: its check is then a fact about `e`.
    #[inline(never)]
    fn h_note_origin(&mut self, e: ExprId, v: V) {
        if self.m(v).delta.load(Acquire) & SIDE != 0 || e.raw() as usize > self.arena.base_len() {
            return;
        }
        if self.arena.bvar_mask(e) == 0 && !self.arena.has_univ_param(e) {
            self.h_set_origin(v, e.raw());
        }
    }

    /// `f` applied to its arguments, from the last one back to the head,
    /// without collecting the spine first.
    #[inline(always)]
    fn h_eval_call(&mut self, f: ExprId, a: ExprId, env: Env) -> R<V> {
        let last = self.h_eval(a, env)?;
        let Some((f, a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return self.h_fixed(head, &[last]);
        };
        let b = self.h_eval(a, env)?;
        let Some((f, a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return self.h_fixed(head, &[b, last]);
        };
        let c = self.h_eval(a, env)?;
        let Some((f, a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return self.h_fixed(head, &[c, b, last]);
        };
        let d = self.h_eval(a, env)?;
        let Some((mut f, mut a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return self.h_fixed(head, &[d, c, b, last]);
        };
        let mut stack = [0u32; 16];
        stack[15] = last;
        stack[14] = b;
        stack[13] = c;
        stack[12] = d;
        for at in (0..12).rev() {
            stack[at] = self.h_eval(a, env)?;
            match self.arena.app(f) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let head = self.h_eval(f, env)?;
                    return Ok(self.h_apps(head, &stack[at..])?);
                }
            }
        }
        let mut tail: Vec<V> = stack.iter().rev().copied().collect();
        loop {
            tail.push(self.h_eval(a, env)?);
            match self.arena.app(f) {
                Some((g, x)) => (f, a) = (g, x),
                None => {
                    let head = self.h_eval(f, env)?;
                    tail.reverse();
                    return Ok(self.h_apps(head, &tail)?);
                }
            }
        }
    }

    #[inline(always)]
    fn h_fixed<const N: usize>(&mut self, f: V, xs: &[V; N]) -> R<V> {
        if let App(..) = self.h_node(f) {
            return self.h_apps(f, xs);
        }
        self.h_reg(f, xs)
    }

    #[inline(never)]
    fn h_evaluate(&mut self, e: ExprId, node: Node, env: Env, key: Env) -> R<V> {
        self.h_start()?;
        let v = match node {
            Node::App(f, a) => self.h_eval_call(f, a, env)?,
            Node::Const(n, ls) => {
                // Only constants the declaration may see become its values:
                // memos made for later declarations then vouch only for
                // what it may see too.
                if self.fast_const(n).is_none() {
                    stop!();
                }
                let sub = (*self.h_row(env)).sub;
                let ls = self.h_levels(ls, sub)?;
                self.h_v(Const(n, ls))?
            }
            Node::Sort(u) => {
                let sub = (*self.h_row(env)).sub;
                let u = self.h_univ(u, sub)?;
                self.h_v(Sort(u))?
            }
            Node::Lam(d, b) => {
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                self.h_v(Lam(d, s))?
            }
            Node::Pi(d, b) => {
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                self.h_v(Pi(d, s))?
            }
            Node::Let(t, x, b) => {
                let t = self.h_eval(t, env)?;
                let x = self.h_eval(x, env)?;
                let env2 = self.h_push(env, x)?;
                let b = self.h_eval(b, env2)?;
                self.h_v(Let(t, x, b))?
            }
            Node::Nat(n) => {
                if self.fast_const(self.hc_names().nat).is_none() {
                    stop!();
                }
                self.h_v(Nat(n))?
            }
            Node::String(s) => {
                if self.fast_const(self.hc_names().string).is_none() {
                    stop!();
                }
                self.h_v(Str(s))?
            }
            Node::Proj(n, i, x) => {
                if self.fast_const(n).is_none() {
                    stop!();
                }
                let x = self.h_eval(x, env)?;
                self.h_v(Proj(n, i, x))?
            }
            Node::Bvar(_) | Node::Local(_) | Node::ErasedProof => stop!(),
        };
        self.h_finish();
        self.hc.eval.put(e.raw(), key, v);
        if key == 0 && matches!(node, Node::Lam(..) | Node::Pi(..) | Node::Let(..) | Node::Proj(..)) {
            self.h_note_origin(e, v);
        }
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
        let hit = self.hc.replaced.get(v, local, arg);
        hc_count!(if hit.is_some() { Counter::ReplacedHit } else { Counter::ReplacedMiss });
        if let Some(r) = hit {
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
                let r = self.h_apps(g, xs.as_slice())?;
                self.h_finish();
                self.hc.replaced.insert(v, local, arg, r);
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
        let r = self.h_v(t)?;
        self.hc.replaced.insert(v, local, arg, r);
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
                        while (*self.h_row(env)).slot != 0 {
                            let e = *self.h_row(env);
                            todo.push(e.slot);
                            env = e.anc[0];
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
            let z = self.h_local(d)?;
            let t = self.h_replace(s.1, y, z)?;
            return Ok(Scope(ABS | z, self.h_replace(t, x, a)?));
        }
        let mut env = s.1;
        let mut args = Args::new();
        while (*self.h_row(env)).slot != 0 {
            let e = *self.h_row(env);
            args.push(self.h_replace(e.slot, x, a)?);
            env = e.anc[0];
        }
        for &k in args.as_slice().iter().rev() {
            env = self.h_push(env, k)?;
        }
        Ok(Scope(s.0, env))
    }

    // -----------------------------------------------------------------------
    // Declarations

    fn h_ctor(&mut self, n: Name) -> Option<Ctor> {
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
        }
    }
}

/// Set the value bits of a memo word, keeping its `SIDE` bit, unless a
/// value is there: workers that race computed the same one.
#[inline]
fn set_once(cell: &AtomicU32, v: V) {
    let mut cur = cell.load(Relaxed);
    while cur & !SIDE == 0 {
        match cell.compare_exchange_weak(cur, cur | v, Release, Relaxed) {
            Ok(_) => return,
            Err(now) => cur = now,
        }
    }
}

/// Element-wise comparison: the C library's `memcmp` is a call (and, in
/// musl, a byte loop) for what is usually a handful of words.
#[inline(always)]
fn same_args(a: &[V], b: &[V]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x == y)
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
fn nonzero(u: Univ) -> bool {
    match u.node() {
        LevelNode::Succ(_) => true,
        LevelNode::Max(a, b) => nonzero(a) || nonzero(b),
        LevelNode::Imax(_, b) => nonzero(b),
        LevelNode::Zero | LevelNode::Param(_) => false,
    }
}

/// `max a b` with its operands in a fixed order, so that `max u v` and
/// `max v u` are the same level, and with the simplifications that need
/// no search. Constants applied at either level then are the same value,
/// which congruence relies on.
fn max(a: Univ, b: Univ) -> Univ {
    if a.is_zero() || a == b {
        return b;
    }
    if b.is_zero() {
        return a;
    }
    if let LevelNode::Succ(x) = a.node()
        && x == b
    {
        return a;
    }
    if let LevelNode::Succ(x) = b.node()
        && x == a
    {
        return b;
    }
    if a.raw() < b.raw() { Univ::max(a, b) } else { Univ::max(b, a) }
}

/// `imax a b`, which is `max a b` when `b` is never zero.
fn imax(a: Univ, b: Univ) -> Univ {
    if a.is_zero() || b.is_zero() || a == b {
        return b;
    }
    if nonzero(b) {
        return max(a, b);
    }
    Univ::imax(a, b)
}
