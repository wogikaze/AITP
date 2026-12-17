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

#[derive(Clone, Copy, Default)]
struct Memo {
    /// The type; with `ABS` set, a type computed for conversion only, which
    /// never stands for a check.
    ty: V,
    /// With `SIDE` set, the value also has a weak head normal form in
    /// `Hc::wh`.
    core: V,
    /// With `SIDE` set, the value also has an origin in `Hc::origin`.
    delta: V,
    /// The free locals (`locals`).
    top: u32,
}

const _: () = assert!(std::mem::size_of::<Memo>() == 16);

/// The bit of `Memo::core` and `Memo::delta` that marks an entry in a side
/// table: values are below `ABS`, so it is free.
const SIDE: u32 = ABS;

/// Open addressing from values to 32-bit words, for memo fields few values
/// have. An entry is `key << 32 | word`; key 0 marks an empty slot.
#[derive(Default)]
struct SideMap {
    entries: Vec<u64>,
    len: usize,
}

impl SideMap {
    #[inline(always)]
    fn slot(&self, key: u32) -> usize {
        (u64::from(key).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40) as usize & (self.entries.len() - 1)
    }

    #[inline]
    fn get(&self, key: u32, _label: &'static str) -> u32 {
        let mask = self.entries.len().wrapping_sub(1);
        if self.entries.is_empty() {
            return 0;
        }
        let mut at = self.slot(key);
        #[cfg(feature = "attribution")]
        let mut probes = 0;
        loop {
            observe!(probes += 1;);
            let e = self.entries[at];
            if e >> 32 == u64::from(key) {
                observe!(attr::size(_label, probes););
                return e as u32;
            }
            if e == 0 {
                observe!(attr::size(_label, probes););
                return 0;
            }
            at = (at + 1) & mask;
        }
    }

    fn insert(&mut self, key: u32, word: u32) {
        debug_assert!(key != 0);
        if (self.len + 1) * 4 > self.entries.len() * 3 {
            let size = (self.entries.len() * 2).max(1024);
            let old = std::mem::replace(&mut self.entries, vec![0; size]);
            self.len = 0;
            for e in old {
                if e != 0 {
                    self.insert((e >> 32) as u32, e as u32);
                }
            }
        }
        let mask = self.entries.len() - 1;
        let mut at = self.slot(key);
        loop {
            let e = self.entries[at];
            if e == 0 {
                self.len += 1;
                break;
            }
            if e >> 32 == u64::from(key) {
                break;
            }
            at = (at + 1) & mask;
        }
        self.entries[at] = u64::from(key) << 32 | u64::from(word);
    }

    fn clear(&mut self) {
        if self.len != 0 {
            self.entries.fill(0);
            self.len = 0;
        }
    }
}

#[derive(Clone, Copy)]
struct Binding {
    slot: V,
    sub: u32,
    /// `anc[k]` is the row's `k + 1`th ancestor. A root links to itself at
    /// every distance.
    anc: [Env; ANC],
    /// The child of this row whose slot is the placeholder.
    pad: Env,
    top: u32,
}

/// Ancestors an environment row keeps.
const ANC: usize = 4;
const _: () = assert!(std::mem::size_of::<Binding>() == 16 + 4 * ANC);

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

/// Open addressing over indices into a backing vector. A hash is only a
/// hint: a hit always compares the whole key.
#[derive(Default)]
struct Index {
    entries: Vec<u64>,
    shift: u32,
}

impl Index {
    #[cold]
    fn grow(&mut self) {
        let n = (self.entries.len() * 2).max(16384);
        let mut dest: Vec<u64> = zeroed_table(n);
        let shift = n.leading_zeros() + 1 - (usize::BITS - 32);
        for &slot in &self.entries {
            if slot == 0 {
                continue;
            }
            let mut j = ((slot as u32) >> shift) as usize;
            while dest[j] != 0 {
                j = (j + 1) & (n - 1);
            }
            dest[j] = slot;
        }
        self.entries = dest;
        self.shift = shift;
    }

    fn clear(&mut self) {
        self.entries.fill(0);
    }

    /// The index of an existing key, or `None` after recording `len` as
    /// the index of a new one.
    #[inline]
    fn register(&mut self, len: usize, hash: u32, same: impl Fn(usize) -> bool) -> Option<u32> {
        if self.entries.is_empty() {
            self.grow();
        }
        let mask = self.entries.len() - 1;
        let mut pos = (hash >> self.shift) as usize;
        #[cfg(feature = "attribution")]
        let mut probes = 0;
        loop {
            observe!(probes += 1;);
            // SAFETY: `pos` is masked to the table's power-of-two length.
            let slot = unsafe { *self.entries.get_unchecked(pos) };
            if slot == 0 {
                break;
            }
            if slot as u32 == hash && same((slot >> 32) as usize) {
                hc_count!(Counter::IdsHit);
                observe!(attr::size("ids.probes", probes););
                return Some((slot >> 32) as u32);
            }
            pos = (pos + 1) & mask;
        }
        hc_count!(Counter::IdsMiss);
        observe!(attr::size("ids.probes", probes););
        if len * 4 >= self.entries.len() * 3 {
            self.grow();
            pos = (hash >> self.shift) as usize;
            while self.entries[pos] != 0 {
                pos = (pos + 1) & (self.entries.len() - 1);
            }
        }
        self.entries[pos] = u64::from(hash) | ((len as u64) << 32);
        None
    }
}

/// Open addressing over environment rows by slot and parent. An entry is
/// only a row number (0 is empty): its hash is computed again from the row,
/// which a hit reads anyway.
#[derive(Default)]
struct RowIndex {
    #[cfg(feature = "attribution")]
    used: usize,
    entries: Vec<u32>,
    shift: u32,
}

#[inline(always)]
fn row_hash(slot: V, parent: Env) -> u32 {
    let key = u64::from(slot) | (u64::from(parent) << 32);
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

impl RowIndex {
    #[cold]
    fn grow(&mut self, rows: &[Binding]) {
        let n = (self.entries.len() * 2).max(16384);
        let mut dest: Vec<u32> = zeroed_table(n);
        let shift = n.leading_zeros() + 1 - (usize::BITS - 32);
        for &row in &self.entries {
            if row == 0 {
                continue;
            }
            let b = &rows[row as usize];
            let mut j = (row_hash(b.slot, b.anc[0]) >> shift) as usize;
            while dest[j] != 0 {
                j = (j + 1) & (n - 1);
            }
            dest[j] = row;
        }
        self.entries = dest;
        self.shift = shift;
    }

    fn clear(&mut self) {
        observe!(self.used = 0;);
        self.entries.fill(0);
    }

    /// The row binding `slot` under `parent`, or `None` after recording
    /// row `len` (which must not be 0) as the one to be added.
    #[inline]
    fn register(&mut self, rows: &[Binding], len: usize, slot: V, parent: Env) -> Option<u32> {
        if self.entries.is_empty() {
            self.grow(rows);
        }
        let hash = row_hash(slot, parent);
        let mask = self.entries.len() - 1;
        let mut pos = (hash >> self.shift) as usize;
        #[cfg(feature = "attribution")]
        let mut probes = 0;
        loop {
            observe!(probes += 1;);
            // SAFETY: `pos` is masked to the table's power-of-two length.
            let row = unsafe { *self.entries.get_unchecked(pos) };
            if row == 0 {
                break;
            }
            let b = &rows[row as usize];
            if b.slot == slot && b.anc[0] == parent {
                hc_count!(Counter::EidsHit);
                observe!(attr::size("eids.probes", probes););
                return Some(row);
            }
            pos = (pos + 1) & mask;
        }
        hc_count!(Counter::EidsMiss);
        observe!(attr::size("eids.probes", probes););
        if len * 4 >= self.entries.len() * 3 {
            self.grow(rows);
            pos = (hash >> self.shift) as usize;
            while self.entries[pos] != 0 {
                pos = (pos + 1) & (self.entries.len() - 1);
            }
        }
        debug_assert!(len != 0);
        observe!(self.used += 1;);
        self.entries[pos] = len as u32;
        None
    }
}

/// A direct-mapped cache of evaluations by expression and environment.
struct ValueCache {
    #[cfg(feature = "attribution")]
    used: usize,
    slots: Box<[(u64, V)]>,
    /// `64 - log2(slots.len())`.
    shift: u32,
    writes: usize,
}

impl ValueCache {
    /// Slots: between `1 << MIN_BITS` and `1 << MAX_BITS`, about one per
    /// four expressions of the input, so that small inputs stay small.
    const MIN_BITS: u32 = 10;
    const MAX_BITS: u32 = 18;

    fn new() -> Self {
        Self {
            #[cfg(feature = "attribution")]
            used: 0,
            slots: Box::new([]),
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
        let &(k, v) = unsafe { self.slots.get_unchecked(self.pos(a, b)) };
        if u64::from(a) << 32 | u64::from(b) == k { v } else { 0 }
    }

    #[inline(always)]
    fn put(&mut self, a: u32, b: u32, v: V) {
        debug_assert_eq!(self.slots.len() as u64, 1u64 << (64 - self.shift));
        self.writes += 1;
        let p = self.pos(a, b);
        observe!(self.used += usize::from(self.slots[p].1 == 0););
        // SAFETY: as in `get`.
        *unsafe { self.slots.get_unchecked_mut(p) } = (u64::from(a) << 32 | u64::from(b), v);
    }

    fn clear(&mut self) {
        observe!(self.used = 0;);
        if self.writes != 0 {
            self.slots.fill((0, 0));
            self.writes = 0;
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

/// Values after which the heap is cleared between declarations
/// (`AITP_HC_HEAP`). A larger heap serves more later declarations (a
/// million values save 6 to 14% of the instructions of 350 thousand on
/// init, navier-stokes-euler and mathlib) for more memory.
fn heap_limit() -> usize {
    static N: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("AITP_HC_HEAP")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1_000_000)
    })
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

/// A heap table indexed by the IDs it hands out. Every ID the checker holds
/// was returned by a push to the table it indexes, and tables only shrink
/// when the whole heap is cleared, between declarations, so lookups skip the
/// bounds check outside debug builds.
struct Table<T>(Vec<T>);

impl<T> Default for Table<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> std::ops::Deref for Table<T> {
    type Target = Vec<T>;
    #[inline(always)]
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Table<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0
    }
}

impl<T> std::ops::Index<usize> for Table<T> {
    type Output = T;
    #[inline(always)]
    fn index(&self, i: usize) -> &T {
        debug_assert!(i < self.0.len());
        // SAFETY: see the type's documentation.
        unsafe { self.0.get_unchecked(i) }
    }
}

impl<T> std::ops::IndexMut<usize> for Table<T> {
    #[inline(always)]
    fn index_mut(&mut self, i: usize) -> &mut T {
        debug_assert!(i < self.0.len());
        // SAFETY: see the type's documentation.
        unsafe { self.0.get_unchecked_mut(i) }
    }
}

/// The per-worker heap of the hash-consed checker.
pub(super) struct Hc {
    val: Table<Val>,
    args: Vec<V>,
    memo: Table<Memo>,
    ids: Index,
    env: Table<Binding>,
    /// The root environment of each universe substitution (0 if none yet).
    roots: Vec<Env>,
    /// Free bound-variable masks by expression, direct-mapped.
    free: Vec<(u32, u128)>,
    free_budget: u32,
    eids: RowIndex,
    eval: ValueCache,
    /// Weak head normal forms (`Memo::core` has `SIDE`).
    wh: SideMap,
    /// Closed base expressions values are the values of (`Memo::delta` has
    /// `SIDE`), whose checks other kernels may share.
    origin: SideMap,
    replaced: HashMap<(V, V, V), V>,
    equal: HashMap<(V, V), bool>,
    checked_binders: HashMap<V, V>,
    unique: u32,
    /// Universe substitutions: parameters and their values.
    subs: Vec<(Params, Levels)>,
    subs_map: HashMap<(Params, Levels), u32>,
    univ_done: HashMap<(Univ, u32), Univ>,
    levels_done: HashMap<(Levels, u32), Levels>,
    univ_eq: HashMap<(Univ, Univ), bool>,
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
    /// The highest visibility limit of the declarations the heap has
    /// served.
    limit: u32,
    /// The visibility limit the evaluation cache's entries were checked
    /// under.
    eval_limit: u32,
}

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
        let mut h = Self {
            val: Table::default(),
            args: Vec::new(),
            memo: Table::default(),
            ids: Index::default(),
            env: Table::default(),
            roots: Vec::new(),
            free: Vec::new(),
            free_budget: 0,
            eids: RowIndex::default(),
            eval: ValueCache::new(),
            wh: SideMap::default(),
            origin: SideMap::default(),
            replaced: HashMap::default(),
            equal: HashMap::default(),
            checked_binders: HashMap::default(),
            unique: 0,
            subs: Vec::new(),
            subs_map: HashMap::default(),
            univ_done: HashMap::default(),
            levels_done: HashMap::default(),
            univ_eq: HashMap::default(),
            canon: Vec::new(),
            ctors: HashMap::default(),
            names: None,
            steps: 0,
            budget: STEP_LIMIT,
            speculating: false,
            computations: 0,
            depth: 0,
            limit: 0,
            eval_limit: 0,
        };
        h.init();
        h
    }

    /// A fresh heap that reuses the allocations of `old`, none of its
    /// contents. A worker that starts over with a new kernel (whose
    /// universe tables start over too) keeps its memory instead of
    /// faulting in new pages.
    pub(super) fn reuse(mut old: Hc) -> Hc {
        old.val.clear();
        old.args.clear();
        old.memo.clear();
        old.env.clear();
        old.roots.clear();
        old.ids.clear();
        old.eids.clear();
        old.eval.clear();
        old.wh.clear();
        old.origin.clear();
        if !old.free.is_empty() {
            old.free.fill((0, 0));
        }
        old.replaced.clear();
        old.equal.clear();
        old.checked_binders.clear();
        let mut h = Hc {
            val: old.val,
            args: old.args,
            memo: old.memo,
            ids: old.ids,
            env: old.env,
            roots: old.roots,
            free: old.free,
            eids: old.eids,
            eval: old.eval,
            wh: old.wh,
            origin: old.origin,
            replaced: old.replaced,
            equal: old.equal,
            checked_binders: old.checked_binders,
            ..Hc::new()
        };
        h.val.clear();
        h.memo.clear();
        h.env.clear();
        h.roots.clear();
        h.init();
        h
    }

    fn init(&mut self) {
        // Value 0 marks an absent memo; value 1 is the interned `Sort 0`,
        // also the placeholder of unread environment slots.
        self.val.push(Sort(Univ::ZERO));
        self.memo.push(Memo::default());
        self.ids.register(1, fingerprint(Sort(Univ::ZERO)), |_| false);
        self.val.push(Sort(Univ::ZERO));
        self.memo.push(Memo::default());
        self.env.push(Binding {
            slot: 0,
            sub: 0,
            anc: [0; ANC],
            pad: 0,
            top: 0,
        });
        self.roots.push(0);
        if self.subs.is_empty() {
            self.subs.push((Params::EMPTY, Levels::EMPTY));
            self.subs_map.insert((Params::EMPTY, Levels::EMPTY), 0);
        }
    }

    /// Forget every value. Needed whenever the arena is truncated (values
    /// refer to expressions), and to bound the heap.
    pub(super) fn clear(&mut self, _reason: &str) {
        if self.val.len() <= 2 && self.env.len() <= 1 {
            return;
        }
        observe!(attr::update(|s| {
            s.clears.push(serde_json::json!({"reason":_reason, "scope":"heap", "before":self.tables()}));
        }););
        #[cfg(feature = "profile")]
        crate::profiler::count(crate::profiler::Counter::HcClear, 1);
        CLEARS.fetch_add(1, Relaxed);
        if std::env::var_os("AITP_HC_MEMO").is_some() {
            let n = self.memo.len();
            let c = |f: fn(&Memo) -> u32| self.memo.iter().filter(|m| f(m) != 0).count();
            let apps = self.val.iter().filter(|v| matches!(v, App(..))).count();
            eprintln!(
                "MEMO n {} ty {} core {} wh {} delta {} top {} origin {} | apps {} args {} env {} | univ {} levels {} ueq {} subs {} equal {} replaced {} binders {}",
                n, c(|m| m.ty), c(|m| m.core & !SIDE), self.wh.len, c(|m| m.delta & !SIDE), c(|m| m.top), self.origin.len,
                apps, self.args.len(), self.env.len(), self.univ_done.len(), self.levels_done.len(),
                self.univ_eq.len(), self.subs.len(), self.equal.len(), self.replaced.len(), self.checked_binders.len()
            );
            let mb = |n: usize, sz: usize| (n * sz) >> 20;
            eprintln!(
                "BYTES val {} memo {} args {} env {} ids {} eids {} eval {} wh {} origin {} free {} equal {} replaced {} binders {} univ {} levels {} (MB of capacity)",
                mb(self.val.capacity(), size_of::<Val>()), mb(self.memo.capacity(), size_of::<Memo>()),
                mb(self.args.capacity(), 4), mb(self.env.capacity(), size_of::<Binding>()),
                mb(self.ids.entries.len(), 8), mb(self.eids.entries.len(), 4), mb(self.eval.slots.len(), 16),
                mb(self.wh.entries.len(), 8), mb(self.origin.entries.len(), 8), mb(self.free.len(), 32),
                mb(self.equal.capacity(), 13), mb(self.replaced.capacity(), 17), mb(self.checked_binders.capacity(), 9),
                mb(self.univ_done.capacity(), 25), mb(self.levels_done.capacity(), 25),
            );
        }
        if std::env::var_os("AITP_HC_SIZES").is_some() {
            let h = &*self;
            let hm = |cap: usize, entry: usize| cap * (entry + 1);
            use std::mem::size_of;
            eprintln!(
                "CLR val {} memo {} args {} ids {} env {} free {} eids {} eval {} replaced {} equal {} binders {} univ {} levels {} ueq {} | MB val {:.1} memo {:.1} args {:.1} ids {:.1} env {:.1} free {:.1} eids {:.1} eval {:.1} replaced {:.1} equal {:.1}",
                h.val.capacity(), h.memo.capacity(), h.args.capacity(), h.ids.entries.len(), h.env.capacity(),
                h.free.len(), h.eids.entries.len(), h.eval.slots.len(), h.replaced.capacity(), h.equal.capacity(),
                h.checked_binders.capacity(), h.univ_done.capacity(), h.levels_done.capacity(), h.univ_eq.capacity(),
                (h.val.capacity() * size_of::<Val>()) as f64 / 1e6,
                (h.memo.capacity() * size_of::<Memo>()) as f64 / 1e6,
                (h.args.capacity() * 4) as f64 / 1e6,
                (h.ids.entries.len() * 8) as f64 / 1e6,
                (h.env.capacity() * size_of::<Binding>()) as f64 / 1e6,
                (h.free.len() * size_of::<(u32, u128)>()) as f64 / 1e6,
                (h.eids.entries.len() * 4) as f64 / 1e6,
                (h.eval.slots.len() * 16) as f64 / 1e6,
                hm(h.replaced.capacity(), 16) as f64 / 1e6,
                hm(h.equal.capacity(), 12) as f64 / 1e6,
            );
        }
        if self.val.len() > 4 * heap_limit() || self.env.len() > 8 * heap_limit() {
            let subs = std::mem::take(&mut self.subs);
            let subs_map = std::mem::take(&mut self.subs_map);
            let canon = std::mem::take(&mut self.canon);
            let univ_done = std::mem::take(&mut self.univ_done);
            let levels_done = std::mem::take(&mut self.levels_done);
            let univ_eq = std::mem::take(&mut self.univ_eq);
            let ctors = std::mem::take(&mut self.ctors);
            let names = self.names;
            *self = Self::new();
            self.subs = subs;
            self.subs_map = subs_map;
            self.canon = canon;
            self.univ_done = univ_done;
            self.levels_done = levels_done;
            self.univ_eq = univ_eq;
            self.ctors = ctors;
            self.names = names;
            return;
        }
        self.val.clear();
        self.args.clear();
        self.memo.clear();
        self.ids.clear();
        self.env.clear();
        self.roots.clear();
        if !self.free.is_empty() {
            self.free.fill((0, 0));
        }
        self.eids.clear();
        self.eval.clear();
        self.wh.clear();
        self.origin.clear();
        self.replaced.clear();
        self.equal.clear();
        self.checked_binders.clear();
        self.unique = 0;
        self.limit = 0;
        self.init();
    }

    fn too_large(&self) -> bool {
        let n = heap_limit();
        self.val.len() > n || self.eval.writes > 2 * n || self.env.len() > 2 * n
    }
}

impl Kernel {
    /// Check a definition or theorem on hash-consed values; `false` leaves
    /// it to the NbE checker.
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
        self.hc_begin();
        let result = self.hc_declaration(params, ty, value, theorem);
        self.hc_end(name, result)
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
            || (limit < self.hc.limit
                && self.mentions_constant_from(parameters.iter().chain(fields).copied(), limit))
        {
            FIELD_SORTS_SKIPPED.fetch_add(1, Relaxed);
            return None;
        }
        crate::profile_span!("hc_field_sorts");
        let before = self.arena.checkpoint();
        self.hc_begin_under(limit.max(self.hc.limit));
        let result: R<Vec<Univ>> = (|| {
            let own: Vec<Univ> = params.iter().map(|&n| Univ::param(n)).collect();
            let mut env = self.h_root(Params::from_names(params), Levels::from_univs(&own));
            for &p in parameters {
                let d = self.h_eval(p, env)?;
                let x = self.h_local(d)?;
                env = self.h_push(env, x);
            }
            let mut sorts = Vec::with_capacity(fields.len());
            for &f in fields {
                let d = self.h_eval(f, env)?;
                sorts.push(self.h_sort(d)?);
                let x = self.h_local(d)?;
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
        if self.hc.too_large() {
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
        self.hc.limit = limit.max(self.hc.limit);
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
                eprintln!("HWM {hwm} KB after {name} steps {steps} vals {}", self.hc.val.len());
            }
        }
        if crate::diag::level() >= crate::diag::BASIC {
            STEPS.fetch_add(steps, Relaxed);
        }
        if steps >= step_report() {
            eprintln!("ST {steps} {} {name} @{}", self.hc.val.len(), self.line);
            if std::env::var_os("AITP_HC_SIZES").is_some() {
                let h = &self.hc;
                eprintln!(
                    "SZ val {}/{} args {}/{} memo {}/{} ids {} env {}/{} free {} eids {} eval {} replaced {} equal {} binders {}",
                    h.val.len(), h.val.capacity(), h.args.len(), h.args.capacity(),
                    h.memo.len(), h.memo.capacity(), h.ids.entries.len(), h.env.len(), h.env.capacity(),
                    h.free.len(), h.eids.entries.len(), h.eval.slots.len(), h.replaced.capacity(),
                    h.equal.capacity(), h.checked_binders.capacity()
                );
            }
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
        debug_assert!((v as usize) < self.hc.val.len());
        // SAFETY: values are only made by `h_v` and `h_reg`, which push them.
        unsafe { *self.hc.val.get_unchecked(v as usize) }
    }

    #[inline]
    fn h_v(&mut self, t: Val) -> V {
        let h = &mut self.hc;
        let vals = &h.val;
        let id = vals.len();
        if let Some(v) = h.ids.register(id, fingerprint(t), |j| vals[j] == t) {
            return v;
        }
        assert!(id < ABS as usize, "value ID overlaps abstraction tag");
        let top = match t {
            Local(i, ty) => merge(h.memo[ty as usize].top, mark(i)),
            App(..) => unreachable!(),
            Proj(_, _, x) => h.memo[x as usize].top,
            Pi(d, s) | Lam(d, s) => merge(h.memo[d as usize].top, self.h_scope_top(s)),
            Let(d, x, b) => merge(
                merge(h.memo[d as usize].top, h.memo[x as usize].top),
                h.memo[b as usize].top,
            ),
            _ => 0,
        };
        let h = &mut self.hc;
        h.memo.push(Memo {
            top,
            ..Memo::default()
        });
        observe!(observe::created(t););
        h.val.push(t);
        id as V
    }

    #[inline]
    fn h_app(&mut self, f: V, x: V) -> V {
        self.h_apps(f, &[x])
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

    /// Intern an application of a non-application head.
    fn h_reg(&mut self, f: V, xs: &[V]) -> V {
        let mut hash = f;
        for &x in xs {
            hash = fold(hash, x);
        }
        let n = u32::try_from(xs.len()).expect("application arity");
        let h = &mut self.hc;
        let vals = &h.val;
        let args = &h.args;
        let id = vals.len();
        if let Some(v) = h.ids.register(id, mix(hash, n), |j| {
            matches!(vals[j], App(g, start, k)
                if f == g && n == k && same_args(xs, &args[start as usize..][..k as usize]))
        }) {
            return v;
        }
        let mut top = h.memo[f as usize].top;
        for &x in xs {
            top = merge(top, h.memo[x as usize].top);
        }
        assert!(id < ABS as usize, "value ID overlaps abstraction tag");
        let start = u32::try_from(h.args.len()).expect("argument offset");
        h.args.extend_from_slice(xs);
        observe!(observe::created(App(f, start, n)); attr::size("args", xs.len()););
        h.val.push(App(f, start, n));
        h.memo.push(Memo {
            top,
            ..Memo::default()
        });
        id as V
    }

    /// A local that occurs nowhere else in the heap.
    fn h_local(&mut self, ty: V) -> R<V> {
        self.hc.unique = self.hc.unique.checked_add(1).ok_or(Stop(line!()))?;
        if self.hc.unique >= ABS {
            stop!();
        }
        Ok(self.h_v(Local(ABS | self.hc.unique, ty)))
    }

    #[inline(always)]
    fn h_top(&self, v: V) -> u32 {
        // Top is eager. A zero mask is a valid hit, never a cache miss.
        hc_count!(Counter::TopHit);
        self.hc.memo[v as usize].top
    }

    /// The memoized weak head normal form of `v` (0 if none).
    #[inline(always)]
    pub(super) fn h_memo_wh(&self, v: V) -> V {
        let word = if self.hc.memo[v as usize].core & SIDE != 0 { self.hc.wh.get(v, "wh.probes") } else { 0 };
        hc_count!(if word != 0 { Counter::WhHit } else { Counter::WhMiss });
        word
    }

    pub(super) fn h_set_wh(&mut self, v: V, r: V) {
        self.hc.wh.insert(v, r);
        self.hc.memo[v as usize].core |= SIDE;
    }

    /// The memoized origin of `v` (0 if none).
    #[inline(always)]
    pub(super) fn h_memo_origin(&self, v: V) -> u32 {
        let word = if self.hc.memo[v as usize].delta & SIDE != 0 { self.hc.origin.get(v, "origin.probes") } else { 0 };
        hc_count!(if word != 0 { Counter::OriginHit } else { Counter::OriginMiss });
        word
    }

    fn h_set_origin(&mut self, v: V, e: u32) {
        self.hc.origin.insert(v, e);
        self.hc.memo[v as usize].delta |= SIDE;
    }

    #[inline(always)]
    pub(super) fn h_memo_core(&self, v: V) -> V {
        let word = self.hc.memo[v as usize].core & !SIDE;
        hc_count!(if word != 0 { Counter::CoreHit } else { Counter::CoreMiss });
        word
    }

    pub(super) fn h_set_core(&mut self, v: V, c: V) {
        let m = &mut self.hc.memo[v as usize];
        m.core = (m.core & SIDE) | c;
    }

    #[inline(always)]
    pub(super) fn h_memo_delta(&self, v: V) -> V {
        let word = self.hc.memo[v as usize].delta & !SIDE;
        hc_count!(if word != 0 { Counter::DeltaHit } else { Counter::DeltaMiss });
        word
    }

    pub(super) fn h_set_delta(&mut self, v: V, d: V) {
        let m = &mut self.hc.memo[v as usize];
        m.delta = (m.delta & SIDE) | d;
    }

    #[inline(always)]
    fn h_scope_top(&self, s: Scope) -> u32 {
        if s.0 & ABS != 0 {
            merge(self.h_top(s.1), self.h_top(s.0 & !ABS))
        } else {
            self.hc.env[s.1 as usize].top
        }
    }

    /// A local of type `domain` that does not occur in `top`: the same one
    /// every time, so that opening the same binder gives the same body.
    #[inline]
    fn h_eigen(&mut self, domain: V, top: u32) -> V {
        let used = merge(top, self.h_top(domain));
        self.h_v(Local(fresh(used, domain), domain))
    }

    fn h_abstract_pi(&mut self, x: V, b: V) -> V {
        let Local(_, ty) = self.h_node(x) else {
            unreachable!()
        };
        self.h_v(Pi(ty, Scope(ABS | x, b)))
    }

    #[inline(always)]
    fn h_head(&self, v: V) -> V {
        if let App(f, ..) = self.h_node(v) { f } else { v }
    }

    #[inline(always)]
    fn h_slice(&self, v: V) -> &[V] {
        if let App(_, start, n) = self.h_node(v) {
            &self.hc.args[start as usize..][..n as usize]
        } else {
            &[]
        }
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
    fn h_bind(&mut self, params: Params, levels: Levels) -> u32 {
        if params.is_empty() && levels.is_empty() {
            return 0;
        }
        if let Some(&s) = lookup!("subs_map", SubsMapHit, SubsMapMiss, self.hc.subs_map, &(params, levels)) {
            return s;
        }
        let s = self.hc.subs.len() as u32;
        self.hc.subs.push((params, levels));
        self.hc.subs_map.insert((params, levels), s);
        s
    }

    fn h_univ(&mut self, u: Univ, sub: u32) -> R<Univ> {
        if !u.has_param() {
            return Ok(u);
        }
        if let Some(&r) = lookup!("univ_done", UnivDoneHit, UnivDoneMiss, self.hc.univ_done, &(u, sub)) {
            return Ok(r);
        }
        let (params, levels) = self.hc.subs[sub as usize];
        let Some(r) = subst_univ(u, params.as_slice(), levels.as_slice()) else {
            stop!();
        };
        self.hc.univ_done.insert((u, sub), r);
        Ok(r)
    }

    fn h_levels(&mut self, ls: Levels, sub: u32) -> R<Levels> {
        if !ls.has_param() {
            return Ok(ls);
        }
        if let Some(&r) = lookup!("levels_done", LevelsDoneHit, LevelsDoneMiss, self.hc.levels_done, &(ls, sub)) {
            return Ok(r);
        }
        let mut out = Vec::with_capacity(ls.len());
        for &u in ls.as_slice() {
            out.push(self.h_univ(u, sub)?);
        }
        let r = Levels::from_univs(&out);
        self.hc.levels_done.insert((ls, sub), r);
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
        let r = self.level_eq(a, b).map_err(|_| Stop(line!()))?;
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
        while self.hc.canon.len() < n {
            let s = format!("_hc{}", self.hc.canon.len());
            let name = Name::new(&format!("s{}:{s}", s.len()));
            self.hc.canon.push(Univ::param(name));
        }
        Levels::from_univs(&self.hc.canon[..n])
    }

    // -----------------------------------------------------------------------
    // Environments

    #[inline]
    fn h_binding(&mut self, b: Binding) -> Env {
        let id = Env::try_from(self.hc.env.len()).expect("environment ID");
        observe!(attr::binding_depth(|| {
            let mut depth = 0;
            let mut row = b;
            while row.slot != 0 {
                depth += 1;
                row = self.hc.env[row.anc[0] as usize];
            }
            depth
        }););
        self.hc.env.push(b);
        id
    }

    fn h_root(&mut self, params: Params, levels: Levels) -> Env {
        let sub = self.h_bind(params, levels);
        self.h_root_of(sub)
    }

    #[inline(always)]
    fn h_root_of(&mut self, sub: u32) -> Env {
        if sub == 0 {
            return 0;
        }
        if let Some(&env) = self.hc.roots.get(sub as usize)
            && env != 0
        {
            return env;
        }
        self.h_new_root(sub)
    }

    #[inline(never)]
    fn h_new_root(&mut self, sub: u32) -> Env {
        let id = self.hc.env.len() as Env;
        let env = self.h_binding(Binding {
            slot: 0,
            sub,
            anc: [id; ANC],
            pad: 0,
            top: 0,
        });
        if self.hc.roots.len() <= sub as usize {
            self.hc.roots.resize(sub as usize + 1, 0);
        }
        self.hc.roots[sub as usize] = env;
        env
    }

    #[inline]
    fn h_push(&mut self, env: Env, x: V) -> Env {
        if x == PLACEHOLDER {
            let v = self.hc.env[env as usize].pad;
            if v != 0 {
                return v;
            }
        } else {
            let rows = &self.hc.env;
            if let Some(id) = self.hc.eids.register(rows, rows.len(), x, env) {
                return id;
            }
        }
        let rows = &self.hc.env;
        let parent = rows[env as usize];
        let mut anc = [env; ANC];
        anc[1..].copy_from_slice(&parent.anc[..ANC - 1]);
        let b = Binding {
            slot: x,
            sub: parent.sub,
            anc,
            pad: 0,
            top: merge(parent.top, self.h_top(x)),
        };
        if x == PLACEHOLDER {
            let len = self.hc.env.len() as u32;
            self.hc.env[env as usize].pad = len;
        }
        self.h_binding(b)
    }

    /// The environment of `body` under a binder bound to `x`.
    #[inline(always)]
    fn h_extend(&mut self, env: Env, x: V, body: ExprId) -> Env {
        match self.arena.bvar_mask(body) {
            0 => {
                let sub = self.hc.env[env as usize].sub;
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
        let env = self.h_extend(s.1, arg, body);
        self.h_eval(body, env)
    }

    #[inline(always)]
    fn h_outer(&self, mut env: Env, i: u32) -> Env {
        let mut n = i;
        while n >= ANC as u32 {
            env = self.hc.env[env as usize].anc[ANC - 1];
            n -= ANC as u32;
        }
        if n == 0 {
            env
        } else {
            self.hc.env[env as usize].anc[(n - 1) as usize]
        }
    }

    #[inline(always)]
    fn h_slot(&self, env: Env, i: u32) -> R<V> {
        if i >= env {
            stop!();
        }
        let env = self.h_outer(env, i);
        let v = self.hc.env[env as usize].slot;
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
            self.hc.free = zeroed_table(1 << 15);
        }
        let bucket = (e.raw() & 32767) as usize;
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
        let top = self.hc.env[env as usize];
        let sub = if open { top.sub } else { 0 };
        let scope = self.h_root_of(sub);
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
        let mut xs = [0u32; 128];
        let mut len = 0;
        let mut last = 0;
        while fields != 0 {
            let row = self.hc.env[old as usize];
            if row.slot == 0 {
                stop!();
            }
            let slot = if fields & 1 == 0 { PLACEHOLDER } else { row.slot };
            xs[len] = slot;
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
        for &x in xs[..last].iter().rev() {
            scope = self.h_push(scope, x);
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
            if mask & 1 != 0 {
                env
            } else {
                self.h_outer(env, mask.trailing_zeros())
            }
        } else if meta & crate::arena::interner::UNIV_PARAM_BIT == 0 {
            0
        } else {
            self.hc.env[env as usize].sub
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
        if self.hc.memo[v as usize].delta & SIDE != 0 || e.raw() as usize > self.arena.base_len() {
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
            return Ok(self.h_fixed(head, &[last]));
        };
        let b = self.h_eval(a, env)?;
        let Some((f, a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return Ok(self.h_fixed(head, &[b, last]));
        };
        let c = self.h_eval(a, env)?;
        let Some((f, a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return Ok(self.h_fixed(head, &[c, b, last]));
        };
        let d = self.h_eval(a, env)?;
        let Some((mut f, mut a)) = self.arena.app(f) else {
            let head = self.h_eval(f, env)?;
            return Ok(self.h_fixed(head, &[d, c, b, last]));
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
                    return Ok(self.h_apps(head, &stack[at..]));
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
                    return Ok(self.h_apps(head, &tail));
                }
            }
        }
    }

    #[inline(always)]
    fn h_fixed<const N: usize>(&mut self, f: V, xs: &[V; N]) -> V {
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
                let sub = self.hc.env[env as usize].sub;
                let ls = self.h_levels(ls, sub)?;
                self.h_v(Const(n, ls))
            }
            Node::Sort(u) => {
                let sub = self.hc.env[env as usize].sub;
                let u = self.h_univ(u, sub)?;
                self.h_v(Sort(u))
            }
            Node::Lam(d, b) => {
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                self.h_v(Lam(d, s))
            }
            Node::Pi(d, b) => {
                let d = self.h_eval(d, env)?;
                let s = self.h_capture(b, env)?;
                self.h_v(Pi(d, s))
            }
            Node::Let(t, x, b) => {
                let t = self.h_eval(t, env)?;
                let x = self.h_eval(x, env)?;
                let env2 = self.h_push(env, x);
                let b = self.h_eval(b, env2)?;
                self.h_v(Let(t, x, b))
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
            Node::Proj(n, i, x) => {
                if self.fast_const(n).is_none() {
                    stop!();
                }
                let x = self.h_eval(x, env)?;
                self.h_v(Proj(n, i, x))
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

    /// `v` with `arg` for `local`. Locals are fresh within the heap, so a
    /// value older than `local` cannot contain it.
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
        if let Some(&r) = lookup!("replaced", ReplacedHit, ReplacedMiss, self.hc.replaced, &(v, local, arg)) {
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
                self.hc.replaced.insert((v, local, arg), r);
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
        self.hc.replaced.insert((v, local, arg), r);
        Ok(r)
    }

    /// Whether `y` (a local) may occur in `v`.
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
                        while self.hc.env[env as usize].slot != 0 {
                            let e = self.hc.env[env as usize];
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
        while self.hc.env[env as usize].slot != 0 {
            let e = self.hc.env[env as usize];
            args.push(self.h_replace(e.slot, x, a)?);
            env = e.anc[0];
        }
        for &k in args.as_slice().iter().rev() {
            env = self.h_push(env, k);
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
