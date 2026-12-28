//! Single-owner, non-atomic, in-place-resetting hash-consed heap.
//!
//! Each worker thread owns its `Heap` exclusively: zero atomics, zero locks,
//! zero second-generation copy during reset. Large virtual tables are reserved
//! via `MAP_NORESERVE` so only touched pages become resident, and resetting
//! zeroes active memos in place while releasing any over-limit pages with
//! `MADV_DONTNEED`.

use super::{Binding, Cell, Env, Memo, V, Val};
use super::table::Table;
use crate::arena::level::Levels;
use crate::arena::name::Params;
use crate::hash::HashMap;
use std::alloc::Layout;
#[cfg(not(target_os = "linux"))]
use std::alloc::{alloc_zeroed, dealloc};
use std::sync::atomic::AtomicU64;

/// 25-bit value ID + 7-bit hash fingerprint packed into 4 bytes (`FlatIndex`).
const VAL_ID_BITS: u32 = 25;
const VAL_ID_MASK: u32 = (1 << VAL_ID_BITS) - 1;
const VAL_TAG_SHIFT: u32 = VAL_ID_BITS;

/// 24-bit row ID + 8-bit hash fingerprint packed into 4 bytes (`FlatRowIndex`).
const ROW_ID_BITS: u32 = 24;
const ROW_ID_MASK: u32 = (1 << ROW_ID_BITS) - 1;
const ROW_TAG_SHIFT: u32 = ROW_ID_BITS;

/// Virtual capacities (zero physical RAM until touched) and safety ceilings
/// split into two non-overlapping tiers within the same virtual slabs:
/// - Tier 0 (closed values, `top == 0`, bit 27 = 0): survives Tier 1 resets
/// - Tier 1 (open values, `top != 0`, bit 27 = 1): scratch buffer reset
///   frequently without disturbing Tier 0 memos, types, or equalities.
const MAX_VALS: u32 = 1 << VAL_ID_BITS; // 268,435,456
pub(super) const TIER1_VAL: u32 = 1 << (VAL_ID_BITS - 1); // 134,217,728
pub(super) const HARD_VALS0: u32 = TIER1_VAL - (1 << 19);
pub(super) const HARD_VALS1: u32 = MAX_VALS - (1 << 19);

const MAX_ARGS: u32 = 1 << 29; // 536,870,912 (virtual only via MAP_NORESERVE)
pub(super) const TIER1_ARGS: u32 = 1 << 28; // 268,435,456
pub(super) const HARD_ARGS0: u32 = TIER1_ARGS - (1 << 21);
pub(super) const HARD_ARGS1: u32 = MAX_ARGS - (1 << 21);

const MAX_ROWS: u32 = 1 << ROW_ID_BITS; // 134,217,728
pub(super) const TIER1_ROW: u32 = 1 << (ROW_ID_BITS - 1); // 67,108,864
pub(super) const HARD_ROWS0: u32 = TIER1_ROW - (1 << 19);
pub(super) const HARD_ROWS1: u32 = MAX_ROWS - (1 << 19);

const SUB_CACHE_BITS: u32 = 10; // 1,024 entries × 16 B = 16 KiB

const HUGE_PAGE: usize = 2 << 20;

/// A fixed-capacity virtual table of zero-initialised entries. Memory beyond
/// the entries written is reserved, not resident.
pub(super) struct Slab<T> {
    ptr: *mut T,
    cap: usize,
}

// SAFETY: a `Slab<T>` is uniquely owned by one `Heap` / worker thread (`Hc`),
// and may be moved between threads when a kernel is sent to a worker.
unsafe impl<T: Send> Send for Slab<T> {}

impl<T> Slab<T> {
    fn new(cap: usize) -> Self {
        let cap = cap.max(1);
        let layout = Layout::array::<T>(cap).expect("heap table size");
        #[cfg(target_os = "linux")]
        {
            // SAFETY: a fresh private anonymous mapping.
            let p = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    layout.size().next_multiple_of(4096) + HUGE_PAGE,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                    -1,
                    0,
                )
            };
            assert!(p != libc::MAP_FAILED, "cannot reserve the hc heap");
            // Huge pages need the start aligned: give back what lies around.
            let before = (p as usize).next_multiple_of(HUGE_PAGE) - p as usize;
            let size = layout.size().next_multiple_of(4096);
            // SAFETY: parts of the mapping that nothing uses.
            unsafe {
                let ptr = p.cast::<u8>().add(before);
                if before != 0 {
                    libc::munmap(p, before);
                }
                libc::munmap(ptr.add(size).cast(), HUGE_PAGE - before);
                Self { ptr: ptr.cast(), cap }
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            // SAFETY: the layout is non-zero.
            let ptr = unsafe { alloc_zeroed(layout) }.cast::<T>();
            assert!(!ptr.is_null(), "cannot reserve the hc heap");
            Self { ptr, cap }
        }
    }

    /// Back the huge page that starts at entry `start` by one, if possible.
    #[cfg(target_os = "linux")]
    fn huge_page(&self, start: usize) {
        debug_assert!((start * size_of::<T>()).is_multiple_of(HUGE_PAGE));
        // SAFETY: within the reservation; this is advice only.
        unsafe {
            libc::madvise(self.ptr.add(start).cast(), HUGE_PAGE, libc::MADV_HUGEPAGE);
        }
    }

    /// Release pages for entries `start..start + len` back to the OS.
    /// `start` must be aligned so `start * size_of::<T>()` is a 4 KiB multiple.
    pub(super) fn release_range(&mut self, start: usize, len: usize) {
        #[cfg(target_os = "linux")]
        {
            let elem = std::mem::size_of::<T>();
            let start_bytes = start.min(self.cap) * elem;
            debug_assert_eq!(start_bytes % 4096, 0);
            let end_bytes = (start.saturating_add(len).min(self.cap) * elem)
                .next_multiple_of(4096)
                .min(self.cap * elem);
            if end_bytes > start_bytes {
                // SAFETY: page-aligned subrange of our uniquely owned mapping.
                unsafe {
                    libc::madvise(
                        self.ptr.cast::<u8>().add(start_bytes).cast(),
                        end_bytes - start_bytes,
                        libc::MADV_DONTNEED,
                    );
                }
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (start, len);
        }
    }

    #[inline(always)]
    pub(super) fn ptr(&self) -> *mut T {
        self.ptr
    }
}

impl<T> Drop for Slab<T> {
    fn drop(&mut self) {
        let layout = Layout::array::<T>(self.cap).expect("heap table size");
        #[cfg(target_os = "linux")]
        // SAFETY: allocated in `new` with this layout.
        unsafe {
            libc::munmap(self.ptr.cast(), layout.size());
        }
        #[cfg(not(target_os = "linux"))]
        // SAFETY: allocated in `new` with this layout.
        unsafe {
            dealloc(self.ptr.cast(), layout);
        }
    }
}

/// Open addressing from values to 32-bit words, for memo fields few values
/// have. An entry is `key << 32 | word`; key 0 marks an empty slot.
#[derive(Default)]
pub(super) struct SideMap {
    entries: Table<u64>,
    len: usize,
}

impl SideMap {
    #[inline(always)]
    fn slot(&self, key: u32) -> usize {
        (u64::from(key).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40) as usize
            & (self.entries.len() - 1)
    }

    #[inline(always)]
    pub(super) fn get(&self, key: u32) -> u32 {
        if self.entries.is_empty() {
            return 0;
        }
        let mask = self.entries.len() - 1;
        let mut at = self.slot(key);
        loop {
            // SAFETY: `at` is masked to `self.entries.len()`.
            let e = unsafe { *self.entries.get_unchecked(at) };
            if e >> 32 == u64::from(key) {
                return e as u32;
            }
            if e == 0 {
                return 0;
            }
            at = (at + 1) & mask;
        }
    }

    pub(super) fn insert(&mut self, key: u32, word: u32) -> bool {
        debug_assert!(key != 0);
        if (self.len + 1) * 8 >= self.entries.len() * 5 {
            self.grow();
        }
        let mask = self.entries.len() - 1;
        let mut at = self.slot(key);
        loop {
            // SAFETY: `at` is masked to `self.entries.len()`.
            let e = unsafe { *self.entries.get_unchecked(at) };
            if e == 0 {
                self.len += 1;
                unsafe {
                    *self.entries.get_unchecked_mut(at) = u64::from(key) << 32 | u64::from(word);
                }
                return true;
            }
            if e >> 32 == u64::from(key) {
                unsafe {
                    *self.entries.get_unchecked_mut(at) = u64::from(key) << 32 | u64::from(word);
                }
                return true;
            }
            at = (at + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let size = (self.entries.len() * 2).max(256);
        let old = std::mem::replace(&mut self.entries, Table::zeroed(size));
        let mask = size - 1;
        for &e in old.iter() {
            if e != 0 {
                let mut at = self.slot((e >> 32) as u32);
                while self.entries[at] != 0 {
                    at = (at + 1) & mask;
                }
                self.entries[at] = e;
            }
        }
    }

    #[cfg(feature = "attribution")]
    pub(super) fn entries(&self) -> (usize, &[u64]) {
        (self.len, &self.entries)
    }

    pub(super) fn clear(&mut self, max_slots: usize) {
        if self.entries.len() > max_slots && max_slots >= 1024 {
            self.entries = Table::default();
            self.len = 0;
        } else if self.len != 0 {
            self.entries.fill(0);
            self.len = 0;
        }
    }
}

#[inline(always)]
fn shift_for(slots: usize) -> u32 {
    slots.leading_zeros() + 1 - (usize::BITS - 32)
}

/// Single-array linear-probing open-addressing index over values (`4 B/slot`).
/// Pre-sized lazily to the heap's target capacity so `grow` rarely fires.
pub(super) struct FlatIndex {
    entries: Table<u32>,
    shift: u32,
    init_slots: usize,
}

impl FlatIndex {
    fn new(init_slots: usize) -> Self {
        Self {
            entries: Table::default(),
            shift: 0,
            init_slots: init_slots.next_power_of_two().max(512),
        }
    }

    #[inline(always)]
    pub(super) fn ensure_table(&mut self) {
        if self.entries.is_empty() {
            let n = self.init_slots;
            self.entries = Table::zeroed(n);
            self.shift = shift_for(n);
        }
    }

    #[inline(always)]
    pub(super) fn find_or_slot(&self, hash: u32, same: impl Fn(u32) -> bool) -> Result<u32, usize> {
        let len = self.entries.len();
        debug_assert!(len > 0);
        let mask = len - 1;
        let tag = hash << VAL_TAG_SHIFT;
        let mut pos = (hash >> self.shift) as usize;
        loop {
            // SAFETY: `pos` is masked to `self.entries.len()`.
            let slot = unsafe { *self.entries.get_unchecked(pos) };
            if slot == 0 {
                return Err(pos);
            }
            let diff = slot ^ tag;
            if diff <= VAL_ID_MASK && same(diff) {
                return Ok(diff);
            }
            pos = (pos + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self, rehash: impl Fn(u32) -> u32) {
        let n = if self.entries.is_empty() {
            self.init_slots
        } else {
            self.entries.len() * 2
        };
        let mut dest: Table<u32> = Table::zeroed(n);
        let shift = shift_for(n);
        let mask = n - 1;
        for &slot in self.entries.iter() {
            if slot == 0 {
                continue;
            }
            let id = slot & VAL_ID_MASK;
            let h = rehash(id);
            let mut j = (h >> shift) as usize;
            while unsafe { *dest.get_unchecked(j) } != 0 {
                j = (j + 1) & mask;
            }
            unsafe { *dest.get_unchecked_mut(j) = (h << VAL_TAG_SHIFT) | id };
        }
        self.entries = dest;
        self.shift = shift;
    }

    #[inline]
    pub(super) fn insert_at(
        &mut self,
        pos: usize,
        count: u32,
        id: u32,
        hash: u32,
        rehash: impl Fn(u32) -> u32,
    ) {
        debug_assert!(id != 0 && id <= VAL_ID_MASK);
        if (count as usize) * 8 < self.entries.len() * 5 {
            // SAFETY: `pos` came from `find_or_slot` on the unchanged table.
            unsafe { *self.entries.get_unchecked_mut(pos) = (hash << VAL_TAG_SHIFT) | id };
            return;
        }
        self.grow(rehash);
        let mask = self.entries.len() - 1;
        let mut p = (hash >> self.shift) as usize;
        while unsafe { *self.entries.get_unchecked(p) } != 0 {
            p = (p + 1) & mask;
        }
        unsafe { *self.entries.get_unchecked_mut(p) = (hash << VAL_TAG_SHIFT) | id };
    }

    fn clear(&mut self) {
        if self.entries.len() > self.init_slots {
            self.entries = Table::zeroed(self.init_slots);
            self.shift = shift_for(self.init_slots);
        } else if !self.entries.is_empty() {
            self.entries.fill(0);
        }
    }

    fn reset_to(&mut self, want_slots: usize) {
        let n = want_slots.next_power_of_two().max(self.init_slots);
        if self.entries.len() != n {
            self.entries = Table::zeroed(n);
            self.shift = shift_for(n);
        } else if !self.entries.is_empty() {
            self.entries.fill(0);
        }
    }

    #[inline(always)]
    fn insert_unique(&mut self, id: u32, hash: u32) {
        let mask = self.entries.len() - 1;
        let mut p = (hash >> self.shift) as usize;
        while unsafe { *self.entries.get_unchecked(p) } != 0 {
            p = (p + 1) & mask;
        }
        unsafe { *self.entries.get_unchecked_mut(p) = (hash << VAL_TAG_SHIFT) | id };
    }
}

/// Single-array linear-probing open-addressing index over environment rows
/// (`4 B/slot`, 27-bit row ID + 5-bit hash fingerprint tag). Pre-sized lazily
/// to avoid repeated rehashing.
pub(super) struct FlatRowIndex {
    entries: Table<u32>,
    len: u32,
    shift: u32,
    init_slots: usize,
}

impl FlatRowIndex {
    fn new(init_slots: usize) -> Self {
        Self {
            entries: Table::default(),
            len: 0,
            shift: 0,
            init_slots: init_slots.next_power_of_two().max(512),
        }
    }

    #[inline(always)]
    pub(super) fn ensure_table(&mut self) {
        if self.entries.is_empty() {
            let n = self.init_slots;
            self.entries = Table::zeroed(n);
            self.shift = shift_for(n);
            self.len = 0;
        }
    }

    #[inline(always)]
    pub(super) fn find_or_slot(&self, hash: u32, same: impl Fn(u32) -> bool) -> Result<Env, usize> {
        let len = self.entries.len();
        debug_assert!(len > 0);
        let mask = len - 1;
        let tag = hash << ROW_TAG_SHIFT;
        let mut pos = (hash >> self.shift) as usize;
        loop {
            // SAFETY: `pos` is masked to `self.entries.len()`.
            let slot = unsafe { *self.entries.get_unchecked(pos) };
            if slot == 0 {
                return Err(pos);
            }
            let diff = slot ^ tag;
            if diff <= ROW_ID_MASK && same(diff) {
                return Ok(diff);
            }
            pos = (pos + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self, env: *const Binding) {
        let n = if self.entries.is_empty() {
            self.init_slots
        } else {
            self.entries.len() * 2
        };
        let mut dest: Table<u32> = Table::zeroed(n);
        let shift = shift_for(n);
        let mask = n - 1;
        for &slot in self.entries.iter() {
            if slot == 0 {
                continue;
            }
            let row = slot & ROW_ID_MASK;
            // SAFETY: every published row in the index is initialized in `env`.
            let b = unsafe { *env.add(row as usize) };
            let h = super::row_hash(b.slot(), b.parent());
            let mut j = (h >> shift) as usize;
            while unsafe { *dest.get_unchecked(j) } != 0 {
                j = (j + 1) & mask;
            }
            unsafe { *dest.get_unchecked_mut(j) = (h << ROW_TAG_SHIFT) | row };
        }
        self.entries = dest;
        self.shift = shift;
    }

    #[inline]
    pub(super) fn insert_at(&mut self, pos: usize, row: Env, hash: u32, env: *const Binding) {
        debug_assert!(row != 0 && row <= ROW_ID_MASK);
        self.len += 1;
        let tagged = (hash << ROW_TAG_SHIFT) | row;
        if (self.len as usize) * 4 < self.entries.len() * 3 {
            // SAFETY: `pos` came from `find_or_slot` on the unchanged table.
            unsafe { *self.entries.get_unchecked_mut(pos) = tagged };
            return;
        }
        self.grow(env);
        let mask = self.entries.len() - 1;
        let mut p = (hash >> self.shift) as usize;
        while unsafe { *self.entries.get_unchecked(p) } != 0 {
            p = (p + 1) & mask;
        }
        unsafe { *self.entries.get_unchecked_mut(p) = tagged };
    }

    fn clear(&mut self) {
        self.len = 0;
        if self.entries.len() > self.init_slots {
            self.entries = Table::zeroed(self.init_slots);
            self.shift = shift_for(self.init_slots);
        } else if !self.entries.is_empty() {
            self.entries.fill(0);
        }
    }

    fn reset_to(&mut self, want_slots: usize) {
        self.len = 0;
        let n = want_slots.next_power_of_two().max(self.init_slots);
        if self.entries.len() != n {
            self.entries = Table::zeroed(n);
            self.shift = shift_for(n);
        } else if !self.entries.is_empty() {
            self.entries.fill(0);
        }
    }

    #[inline(always)]
    fn insert_unique(&mut self, row: Env, hash: u32) {
        self.len += 1;
        let mask = self.entries.len() - 1;
        let mut p = (hash >> self.shift) as usize;
        while unsafe { *self.entries.get_unchecked(p) } != 0 {
            p = (p + 1) & mask;
        }
        unsafe { *self.entries.get_unchecked_mut(p) = (hash << ROW_TAG_SHIFT) | row };
    }
}

/// Heaps reset.
pub(in crate::kernel) static HEAPS: AtomicU64 = AtomicU64::new(0);

/// A single-owner, non-atomic, 2-tier in-place-resetting hash-consed heap.
/// Tier 0 holds closed values (`top == 0`); Tier 1 holds open values (`top != 0`)
/// and resets independently in-place without disturbing Tier 0.
pub(super) struct Heap {
    pub(super) generation: u64,
    pub(super) soft0: u32,
    pub(super) soft1: u32,
    /// Unified 32-byte value cells (`Val` 16 B + `Memo` 12 B + `uf` 4 B).
    pub(super) cells: Slab<Cell>,
    pub(super) top1: Slab<u32>,
    pub(super) args: Slab<V>,
    pub(super) env: Slab<Binding>,
    pub(super) env_top1: Slab<u32>,
    pub(super) ids0: FlatIndex,
    pub(super) ids1: FlatIndex,
    pub(super) eids0: FlatRowIndex,
    pub(super) eids1: FlatRowIndex,
    pub(super) wh0: SideMap,
    pub(super) wh1: SideMap,
    sub_list: Vec<(Params, Levels)>,
    sub_map: HashMap<(Params, Levels), u32>,
    sub_cache: Box<[(u64, Env)]>,
    sub_cache_shift: u32,
    roots: Vec<Env>,
    /// The substitutions of the root rows whose number a row cannot hold.
    wide_subs: HashMap<Env, u32>,
    pub(super) vals0: u32,
    pub(super) vals1: u32,
    pub(super) args0_len: u32,
    pub(super) args1_len: u32,
    pub(super) rows0: u32,
    pub(super) rows1: u32,
    unique: u32,
    /// The highest visibility limit of the declarations this heap has served.
    pub(super) limit: u32,
}

impl Heap {
    /// A heap that keeps `soft` closed and `soft1` open values.
    pub(super) fn new(soft: u32, soft1: u32) -> Self {
        let soft0 = soft.max(1024);
        let (init_val0, init_row0, init_val1, init_row1, sub_cache_bits) = if soft0 <= 32_768 {
            (512, 512, 512, 512, 7u32)
        } else {
            // Small inputs may stay below the limits: let their environment
            // indexes grow.
            let rows = if soft0 <= 64_000 { 2 } else { 1 };
            (
                ((soft0 as usize) * 8 / 5 + 1).next_power_of_two().max(16384),
                ((soft0 as usize) / rows + 1).next_power_of_two().max(16384),
                ((soft1 as usize) * 8 / 5 + 1).next_power_of_two().max(16384),
                ((soft1 as usize) * 4 / 3 / rows + 1).next_power_of_two().max(16384),
                SUB_CACHE_BITS,
            )
        };
        Self {
            generation: 0,
            soft0,
            soft1,
            cells: Slab::new(MAX_VALS as usize),
            top1: Slab::new(TIER1_VAL as usize + 1),
            args: Slab::new(MAX_ARGS as usize),
            env: Slab::new(MAX_ROWS as usize),
            env_top1: Slab::new(TIER1_ROW as usize + 1),
            ids0: FlatIndex::new(init_val0),
            ids1: FlatIndex::new(init_val1),
            eids0: FlatRowIndex::new(init_row0),
            eids1: FlatRowIndex::new(init_row1),
            wh0: SideMap::default(),
            wh1: SideMap::default(),
            sub_list: Vec::new(),
            sub_map: HashMap::default(),
            sub_cache: Box::new([]),
            sub_cache_shift: 64 - sub_cache_bits,
            roots: Vec::new(),
            wide_subs: HashMap::default(),
            vals0: 0,
            vals1: TIER1_VAL,
            args0_len: 0,
            args1_len: TIER1_ARGS,
            rows0: 0,
            rows1: TIER1_ROW,
            unique: 0,
            limit: 0,
        }
    }

    /// Initialize base entries (`PLACEHOLDER`, root env 0, empty sub 0) on
    /// first use so idle kernels allocate zero index memory.
    #[inline]
    pub(super) fn ensure_ready(&mut self) {
        if self.vals0 == 0 {
            self.init_base();
        }
    }

    fn init_base(&mut self) {
        // The start of the closed values and rows is read at random all the
        // time: a huge page each saves most of its TLB misses.
        #[cfg(target_os = "linux")]
        if self.generation == 0 && self.soft0 > 64_000 {
            self.cells.huge_page(0);
            self.env.huge_page(0);
            self.cells.huge_page(TIER1_VAL as usize);
        }
        // Value 0 marks an absent memo; value 1 is the interned `Sort 0`,
        // also the placeholder of unread environment slots. Row 0 is the
        // empty environment, substitution 0 the empty one.
        let sort = Val::Sort(crate::arena::level::Univ::ZERO);
        let hash = super::fingerprint(sort);
        // SAFETY: indices 0 and 1 are below `MAX_VALS` / `MAX_ROWS`.
        let base_cell = Cell { val: sort, memo: Memo::default(), uf: 0 };
        unsafe {
            self.cells.ptr().write(base_cell);
            self.cells.ptr().add(1).write(base_cell);
            self.env.ptr().write(Binding::new(0, 0, 0, 0, 0));
        }
        self.vals0 = 2;
        self.vals1 = TIER1_VAL;
        self.args0_len = 0;
        self.args1_len = TIER1_ARGS;
        self.rows0 = 1;
        self.rows1 = TIER1_ROW;
        self.unique = 0;
        self.ids0.ensure_table();
        self.ids1.ensure_table();
        self.eids0.ensure_table();
        self.eids1.ensure_table();
        let pos = self.ids0.find_or_slot(hash, |_| false).unwrap_err();
        self.ids0.insert_at(pos, 1, super::PLACEHOLDER, hash, |_| hash);
        self.sub_list.push((Params::EMPTY, Levels::EMPTY));
        self.sub_map.insert((Params::EMPTY, Levels::EMPTY), 0);
        self.roots.push(0);
    }

    #[inline(always)]
    pub(super) fn values(&self) -> u32 {
        self.vals0 + (self.vals1 - TIER1_VAL)
    }

    #[inline(always)]
    pub(super) fn valid_value(&self, v: V) -> bool {
        if (v & TIER1_VAL) != 0 {
            v < self.vals1
        } else {
            v < self.vals0
        }
    }

    /// Canonical representative of `v`'s equivalence class (Tarjan path
    /// halving). `0` is a root link, so value 0 is never a valid value.
    #[inline(always)]
    pub(super) fn uf_find(&mut self, v: V) -> V {
        // SAFETY: `v` is a live value index.
        let p = unsafe { (*self.cells.ptr().add(v as usize)).uf };
        if p == 0 {
            return v;
        }
        self.uf_find_slow(v, p)
    }

    #[inline(never)]
    fn uf_find_slow(&mut self, mut v: V, mut p: V) -> V {
        let cells = self.cells.ptr();
        loop {
            // SAFETY: `p` is a live value index.
            let gp = unsafe { (*cells.add(p as usize)).uf };
            if gp == 0 {
                return p;
            }
            // SAFETY: `v` is a live value index.
            unsafe { (*cells.add(v as usize)).uf = gp };
            v = gp;
            // SAFETY: `v` is a live value index.
            p = unsafe { (*cells.add(v as usize)).uf };
            if p == 0 {
                return v;
            }
        }
    }

    /// Union two live values. A Tier 0 representative always stays the root,
    /// so Tier 1 resets cannot invalidate a Tier 0 class.
    #[inline(always)]
    pub(super) fn uf_union(&mut self, a: V, b: V) {
        let ra = self.uf_find(a);
        let rb = self.uf_find(b);
        if ra == rb {
            return;
        }
        let (root, child) = if (ra & TIER1_VAL) == 0 && (rb & TIER1_VAL) != 0 {
            (ra, rb)
        } else if (ra & TIER1_VAL) != 0 && (rb & TIER1_VAL) == 0 {
            (rb, ra)
        } else if ra < rb {
            (ra, rb)
        } else {
            (rb, ra)
        };
        // SAFETY: `child` is a live value index.
        unsafe { (*self.cells.ptr().add(child as usize)).uf = root };
    }

    #[inline(always)]
    pub(super) fn valid_row(&self, env: Env) -> bool {
        if (env & TIER1_ROW) != 0 {
            env < self.rows1
        } else {
            env < self.rows0
        }
    }

    #[cfg(feature = "attribution")]
    #[inline(always)]
    pub(super) fn args_count(&self) -> u32 {
        self.args0_len + (self.args1_len - TIER1_ARGS)
    }

    #[inline(always)]
    pub(super) fn over_soft0(&self) -> bool {
        self.vals0 > self.soft0
            || self.rows0 > self.soft0 + (self.soft0 >> 2)
            || self.sub_list.len() > (super::Binding::WIDE_SUB as usize / 2)
    }

    #[inline(always)]
    pub(super) fn over_soft1(&self) -> bool {
        (self.vals1 - TIER1_VAL) > self.soft1
            || (self.rows1 - TIER1_ROW) > self.soft1 + (self.soft1 >> 2)
    }

    /// Open values, rows and arguments whose pages stay mapped across resets.
    /// Many declarations pass `soft1`, and faulting the pages in again costs
    /// more than the few hundred KiB.
    fn warm1(&self) -> (usize, usize, usize) {
        let vals = self.soft1 as usize * 3;
        (
            vals.next_multiple_of(1024),
            (vals * 7 / 5).next_multiple_of(1024),
            (vals * 7).next_multiple_of(4096),
        )
    }

    /// Reset only Tier 1 (open values & open env rows) in place, keeping 100%
    /// of Tier 0 closed values, memos, types, WHNFs, and substitutions intact.
    pub(super) fn reset_tier1(&mut self) {
        let old_vals1 = (self.vals1 - TIER1_VAL) as usize;
        let old_rows1 = (self.rows1 - TIER1_ROW) as usize;
        let old_args1 = (self.args1_len - TIER1_ARGS) as usize;
        let (keep_vals1, keep_rows1, keep_args1) = self.warm1();
        #[cfg(target_os = "linux")]
        {
            if old_vals1 > keep_vals1 {
                self.cells.release_range(TIER1_VAL as usize + keep_vals1, old_vals1 - keep_vals1);
                self.top1.release_range(keep_vals1, old_vals1 + 1 - keep_vals1);
            }
            if old_rows1 > keep_rows1 {
                self.env.release_range(TIER1_ROW as usize + keep_rows1, old_rows1 - keep_rows1);
                self.env_top1.release_range(keep_rows1, old_rows1 + 1 - keep_rows1);
            }
            if old_args1 > keep_args1 {
                self.args.release_range(TIER1_ARGS as usize + keep_args1, old_args1 - keep_args1);
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (keep_vals1, keep_rows1, keep_args1, old_vals1, old_rows1, old_args1);
        }
        let target1 = self.ids1.init_slots;
        self.ids1.clear();
        self.eids1.clear();
        self.wh1.clear(target1.max(65536));
        self.vals1 = TIER1_VAL;
        self.args1_len = TIER1_ARGS;
        self.rows1 = TIER1_ROW;
        self.unique = 0;
    }

    /// Rewind Tier 1 back to an earlier watermark `(v1_mark, a1_mark, r1_mark)`,
    /// sanitizing surviving Tier 1 memos/pads, shrinking `ids1`/`eids1`, and
    /// releasing freed slab pages back to the OS via `MADV_DONTNEED`.
    ///
    /// SAFETY contract for caller: no live value `>= v1_mark` or row `>= r1_mark`
    /// may be held on the Rust call stack or in external caches.
    #[cold]
    #[inline(never)]
    pub(super) fn rollback_tier1(&mut self, v1_mark: V, a1_mark: u32, r1_mark: Env) {
        debug_assert!(v1_mark >= TIER1_VAL && v1_mark <= self.vals1);
        debug_assert!(a1_mark >= TIER1_ARGS && a1_mark <= self.args1_len);
        debug_assert!(r1_mark >= TIER1_ROW && r1_mark <= self.rows1);
        if v1_mark == TIER1_VAL && a1_mark == TIER1_ARGS && r1_mark == TIER1_ROW {
            self.reset_tier1();
            return;
        }

        // 1. Sanitize surviving Tier 1 memos (`TIER1_VAL .. v1_mark`) so none
        //    reference rolled-back values `>= v1_mark`, and clear `SIDE` bits
        //    since `wh1` is cleared below.
        let cells_ptr = self.cells.ptr();
        for id in TIER1_VAL..v1_mark {
            // SAFETY: `id` is within the live Tier 1 cell range.
            let m = unsafe { &mut (*cells_ptr.add(id as usize)).memo };
            if (m.ty & !super::ABS) >= v1_mark {
                m.ty = 0;
            }
            let core_v = m.core & !super::SIDE;
            m.core = if core_v >= v1_mark { 0 } else { core_v };
            let delta_v = m.delta & !super::SIDE;
            if delta_v >= v1_mark {
                m.delta = 0;
            }
        }
        // Keep surviving Tier 1 union-find links inside the surviving range:
        // a root in the discarded tail would otherwise be reused as a parent.
        for id in TIER1_VAL..v1_mark {
            let root = self.uf_find(id);
            let parent = if root >= v1_mark || root == id { 0 } else { root };
            // SAFETY: `id` is within the live Tier 1 value range.
            unsafe { (*cells_ptr.add(id as usize)).uf = parent };
        }

        // 2. Release full pages above the watermark back to the OS.
        let old_v1 = self.vals1 as usize;
        let old_a1 = self.args1_len as usize;
        let old_r1 = self.rows1 as usize;
        let old_v1_cnt = (self.vals1 - TIER1_VAL) as usize;
        let old_r1_cnt = (self.rows1 - TIER1_ROW) as usize;
        let keep_v1_cnt = (v1_mark - TIER1_VAL) as usize;
        let keep_r1_cnt = (r1_mark - TIER1_ROW) as usize;
        #[cfg(target_os = "linux")]
        {
            // Keep `warm1` to avoid unnecessary page-fault churn, while
            // immediately releasing giant transient spikes above `max(mark, warm1)`.
            let (warm_vals1, warm_rows1, warm_args1) = self.warm1();
            let warm_v1 = (TIER1_VAL as usize) + warm_vals1;
            let warm_r1 = (TIER1_ROW as usize) + warm_rows1;
            let warm_a1 = (TIER1_ARGS as usize) + warm_args1;

            // `Cell` is 32 B -> 128 entries = 4 KiB.
            let rel_c = (v1_mark as usize).next_multiple_of(128).max(warm_v1);
            if old_v1 > rel_c {
                self.cells.release_range(rel_c, old_v1 - rel_c);
            }
            // `top1` is 4 B (0-based) -> 1024 entries = 4 KiB.
            let rel_t1 = keep_v1_cnt.next_multiple_of(1024).max(warm_vals1);
            if old_v1_cnt + 1 > rel_t1 {
                self.top1.release_range(rel_t1, old_v1_cnt + 1 - rel_t1);
            }
            // `Binding` is 20 B -> 1024 entries = 20 KiB (page-aligned).
            let rel_r = (r1_mark as usize).next_multiple_of(1024).max(warm_r1);
            if old_r1 > rel_r {
                self.env.release_range(rel_r, old_r1 - rel_r);
            }
            // `env_top1` is 4 B (0-based) -> 1024 entries = 4 KiB.
            let rel_rt1 = keep_r1_cnt.next_multiple_of(1024).max(warm_rows1);
            if old_r1_cnt + 1 > rel_rt1 {
                self.env_top1.release_range(rel_rt1, old_r1_cnt + 1 - rel_rt1);
            }
            // `args` is 4 B -> 1024 entries = 4 KiB.
            let rel_a = (a1_mark as usize).next_multiple_of(1024).max(warm_a1);
            if old_a1 > rel_a {
                self.args.release_range(rel_a, old_a1 - rel_a);
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (old_v1, old_a1, old_r1, old_v1_cnt, old_r1_cnt);
        }

        // 3. Rebuild `ids1` and `eids1` with only the surviving Tier 1 entries
        //    (simultaneously shrinking oversized hash tables) and sanitize `pad`.
        let target1 = self.ids1.init_slots;
        self.wh1.clear(target1.max(65536));

        let want_ids1 = (keep_v1_cnt * 8 / 5) + 1;
        self.ids1.reset_to(want_ids1);
        let args_ptr = self.args.ptr();
        for id in TIER1_VAL..v1_mark {
            let h = Self::value_hash(cells_ptr, args_ptr, id);
            self.ids1.insert_unique(id, h);
        }

        let want_eids1 = (keep_r1_cnt * 4 / 3) + 1;
        self.eids1.reset_to(want_eids1);
        let env_ptr = self.env.ptr();
        for row in TIER1_ROW..r1_mark {
            // SAFETY: `row` is within the live Tier 1 env range.
            let b = unsafe { &mut *env_ptr.add(row as usize) };
            if b.pad >= r1_mark {
                b.pad = 0;
            }
            let slot = b.slot();
            if slot != super::PLACEHOLDER {
                self.eids1.insert_unique(row, super::row_hash(slot, b.parent()));
            }
        }

        self.vals1 = v1_mark;
        self.args1_len = a1_mark;
        self.rows1 = r1_mark;
    }

    /// Reset both Tier 0 and Tier 1 in place, zeroing active memos and
    /// releasing any over-limit slab pages back to the OS.
    pub(super) fn reset_in_place(&mut self) {
        HEAPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        self.reset_tier1();
        let old_vals0 = self.vals0 as usize;
        let old_rows0 = self.rows0 as usize;
        let old_args0 = self.args0_len as usize;
        // What a declaration adds after the limit was last looked at.
        let k = self.soft0 as usize * 131 / 100;
        let keep_vals0 = k.next_multiple_of(1024);
        let keep_rows0 = k.next_multiple_of(1024);
        let keep_args0 = (k * 4).next_multiple_of(4096);
        #[cfg(target_os = "linux")]
        {
            if old_vals0 > keep_vals0 {
                self.cells.release_range(keep_vals0, old_vals0 - keep_vals0);
            }
            if old_rows0 > keep_rows0 {
                self.env.release_range(keep_rows0, old_rows0 - keep_rows0);
            }
            if old_args0 > keep_args0 {
                self.args.release_range(keep_args0, old_args0 - keep_args0);
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (keep_vals0, keep_rows0, keep_args0, old_vals0, old_rows0, old_args0);
        }
        let target0 = self.ids0.init_slots;
        self.ids0.clear();
        self.eids0.clear();
        self.wh0.clear(target0 / 2);
        self.sub_list.clear();
        self.sub_map.clear();
        if !self.sub_cache.is_empty() {
            self.sub_cache.fill((0, 0));
        }
        self.roots.clear();
        self.wide_subs.clear();
        self.limit = 0;
        self.generation += 1;
        self.init_base();
    }

    #[inline(always)]
    pub(super) fn alloc_value0(&mut self) -> V {
        let id = self.vals0;
        if id < TIER1_VAL - 1 {
            self.vals0 = id + 1;
            id
        } else {
            TIER1_VAL - 1
        }
    }

    #[inline(always)]
    pub(super) fn alloc_value1(&mut self) -> V {
        let id = self.vals1;
        if id < MAX_VALS - 1 {
            self.vals1 = id + 1;
            id
        } else {
            MAX_VALS - 1
        }
    }

    #[inline(always)]
    pub(super) fn alloc_args0(&mut self, n: u32) -> u32 {
        let start = self.args0_len;
        if let Some(end) = start.checked_add(n)
            && end <= TIER1_ARGS
        {
            self.args0_len = end;
            start
        } else {
            0
        }
    }

    #[inline(always)]
    pub(super) fn alloc_args1(&mut self, n: u32) -> u32 {
        let start = self.args1_len;
        if let Some(end) = start.checked_add(n)
            && end <= MAX_ARGS
        {
            self.args1_len = end;
            start
        } else {
            TIER1_ARGS
        }
    }

    #[inline(always)]
    pub(super) fn alloc_row0(&mut self) -> Env {
        let id = self.rows0;
        if id < TIER1_ROW - 1 {
            self.rows0 = id + 1;
            id
        } else {
            TIER1_ROW - 1
        }
    }

    #[inline(always)]
    pub(super) fn alloc_row1(&mut self) -> Env {
        let id = self.rows1;
        if id < MAX_ROWS - 1 {
            self.rows1 = id + 1;
            id
        } else {
            MAX_ROWS - 1
        }
    }

    /// Recompute the hash of an already-stored value (used only on cold
    /// `FlatIndex::grow`).
    #[inline]
    pub(super) fn value_hash(cells: *const Cell, args: *const V, id: u32) -> u32 {
        // SAFETY: `id` is an initialized entry in `cells` (and `args` for App).
        match unsafe { (*cells.add(id as usize)).val } {
            Val::App(f, start, n) => {
                let xs = unsafe { std::slice::from_raw_parts(args.add(start as usize), n as usize) };
                super::app_hash_t1(f, xs).0
            }
            t => super::fingerprint(t),
        }
    }

    #[inline(always)]
    pub(super) fn find_row_or_slot(
        &self,
        slot: V,
        parent: Env,
        hash: u32,
        is_t1: bool,
    ) -> Result<Env, usize> {
        let env = self.env.ptr();
        let eids = if is_t1 { &self.eids1 } else { &self.eids0 };
        eids.find_or_slot(hash, |row| {
            // SAFETY: a published row.
            unsafe { *env.add(row as usize) }.matches(slot, parent)
        })
    }

    /// The root row of substitution `sub` (always Tier 0, `top == 0`).
    #[inline]
    pub(super) fn root(&mut self, sub: u32) -> Env {
        let env = self.roots[sub as usize];
        if env != 0 {
            return env;
        }
        let id = self.alloc_row0();
        let tag = sub.min(Binding::WIDE_SUB);
        if tag == Binding::WIDE_SUB {
            self.wide_subs.insert(id, sub);
        }
        // SAFETY: `id < TIER1_ROW`.
        unsafe {
            self.env.ptr().add(id as usize).write(Binding::new(0, id, id, id, tag));
        }
        self.roots[sub as usize] = id;
        id
    }

    /// Fast direct-mapped lookup of the root row for `(params, levels)`.
    #[inline(always)]
    pub(super) fn root_for(&mut self, params: Params, levels: Levels) -> Env {
        let key = u64::from(params.raw()) | (u64::from(levels.raw()) << 32);
        if key == 0 {
            return 0;
        }
        let slot = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.sub_cache_shift) as usize;
        if !self.sub_cache.is_empty() {
            // SAFETY: `sub_cache` is allocated with length `1 << (64 - sub_cache_shift)`.
            let &(k, env) = unsafe { self.sub_cache.get_unchecked(slot) };
            if k == key {
                return env;
            }
        }
        self.root_for_slow(params, levels, key, slot)
    }

    #[inline(never)]
    fn root_for_slow(&mut self, params: Params, levels: Levels, key: u64, slot: usize) -> Env {
        if self.sub_cache.is_empty() {
            let len = 1usize << (64 - self.sub_cache_shift);
            self.sub_cache = vec![(0u64, 0u32); len].into_boxed_slice();
        }
        let sub = self.bind(params, levels);
        let env = if sub == 0 { 0 } else { self.root(sub) };
        unsafe {
            *self.sub_cache.get_unchecked_mut(slot) = (key, env);
        }
        env
    }

    /// The number of the substitution of `levels` for `params`.
    #[inline]
    pub(super) fn bind(&mut self, params: Params, levels: Levels) -> u32 {
        if let Some(&s) = self.sub_map.get(&(params, levels)) {
            return s;
        }
        let s = self.sub_list.len() as u32;
        self.sub_list.push((params, levels));
        self.roots.push(0);
        self.sub_map.insert((params, levels), s);
        s
    }

    /// The root row of `env`, whose tag is `tag`: a row with a substitution
    /// descends from the root row of it.
    #[inline(always)]
    pub(super) fn root_row(&self, env: Env, tag: u32) -> Env {
        if tag == Binding::WIDE_SUB { self.wide_root(env) } else { self.roots[tag as usize] }
    }

    #[cold]
    #[inline(never)]
    fn wide_root(&self, mut env: Env) -> Env {
        loop {
            // SAFETY: a published row; ancestors are published before it.
            let next = unsafe { *self.env.ptr().add(env as usize) }.anc3();
            if next == env {
                return env;
            }
            env = next;
        }
    }

    /// The substitution of a row tagged `WIDE_SUB`.
    #[cold]
    #[inline(never)]
    pub(super) fn wide_sub(&self, env: Env) -> u32 {
        self.wide_subs[&self.wide_root(env)]
    }

    #[inline(always)]
    pub(super) fn sub(&self, sub: u32) -> (Params, Levels) {
        self.sub_list[sub as usize]
    }

    /// A fresh unique local number.
    #[inline(always)]
    pub(super) fn unique(&mut self) -> u32 {
        self.unique += 1;
        self.unique
    }
}
