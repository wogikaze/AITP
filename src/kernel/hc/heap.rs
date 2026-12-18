//! The hash-consed heap: values, their memos, argument lists and
//! environment rows, shared by every worker of a parallel check.
//!
//! Tables are reserved address space many times the heap's size, mapped
//! as they are written, so entries never move: a value, once published, is
//! read without a lock. A new entry is written in full, then published by
//! a compare-and-swap onto the hash chain that hash-conses it; a thread
//! that loses the race checks the entries that won, and its own stays
//! unreachable if one is equal. Memos are atomic words: any results two
//! threads compute for a value are equally valid.
//!
//! A heap that has grown past its size is retired: declarations that
//! start later move to a fresh one (`HeapSlot`), and the old one is freed
//! when the last declaration using it ends. A declaration that fills even
//! the reserved space stops and starts over on a heap of its own.

use super::{ANC, Binding, Env, Memo, PackedVal, V, Val};
use crate::arena::level::Levels;
use crate::arena::name::Params;
use crate::hash::HashMap;
use std::alloc::Layout;
#[cfg(not(target_os = "linux"))]
use std::alloc::{alloc_zeroed, dealloc};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::*};
use std::sync::{Arc, Mutex};

/// A fixed-capacity table of zero-initialised entries. Memory beyond the
/// entries written is reserved, not resident.
pub(super) struct Slab<T> {
    ptr: *mut T,
    cap: usize,
}

// SAFETY: entries are written once before their index is published with
// release ordering, and read only after an acquiring load of that index.
unsafe impl<T: Send> Send for Slab<T> {}
unsafe impl<T: Sync> Sync for Slab<T> {}

impl<T> Slab<T> {
    /// Room for `cap` entries, all zero: all-zero bytes are a valid `T` for
    /// every table here (plain integers, atomics and `Val`'s first variant).
    /// Pages stay unmapped until written, and go back to the system when the
    /// slab is dropped.
    fn new(cap: usize) -> Self {
        let cap = cap.max(1);
        let layout = Layout::array::<T>(cap).expect("heap table size");
        #[cfg(target_os = "linux")]
        {
            // SAFETY: a fresh private anonymous mapping.
            let p = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    layout.size(),
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                    -1,
                    0,
                )
            };
            assert!(p != libc::MAP_FAILED, "cannot reserve the hc heap");
            Self { ptr: p.cast(), cap }
        }
        #[cfg(not(target_os = "linux"))]
        {
            // SAFETY: the layout is non-zero.
            let ptr = unsafe { alloc_zeroed(layout) }.cast::<T>();
            assert!(!ptr.is_null(), "cannot reserve the hc heap");
            Self { ptr, cap }
        }
    }

    #[inline(always)]
    fn slice(&self) -> &[T] {
        // SAFETY: `cap` zero-initialised entries.
        unsafe { std::slice::from_raw_parts(self.ptr, self.cap) }
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.cap
    }

    /// Zero the first `n` entries (at most all).
    fn zero(&mut self, n: usize) {
        // SAFETY: within the slab.
        unsafe { std::ptr::write_bytes(self.ptr, 0, n.min(self.cap)) };
    }

    /// Move the pages of the first `n` entries to `dst`, as its entries
    /// from `at` on: they keep their contents, written or not, and this
    /// slab keeps its range, with no pages (reading zeros again). `n` and
    /// `at` must end on page boundaries and fit `dst`; whatever `dst` had
    /// there is gone. Pages that cannot move (before Linux 5.7, say)
    /// leave `dst` as it was there; true if any moved.
    #[cfg(target_os = "linux")]
    fn give(&mut self, n: usize, dst: &Slab<T>, at: usize) -> bool {
        let size = std::mem::size_of::<T>();
        let bytes = n * size;
        if bytes == 0 || n > self.cap || at + n > dst.cap || bytes % 4096 != 0 || at * size % 4096 != 0 {
            return false;
        }
        // SAFETY: both ranges lie in our own mappings; nothing reads or
        // writes either while it moves (the caller's promise).
        unsafe { move_pages(self.ptr.cast(), dst.ptr.add(at).cast(), bytes) }
    }

    #[cfg(not(target_os = "linux"))]
    fn give(&mut self, _n: usize, _dst: &Slab<T>, _at: usize) -> bool {
        false
    }

    /// Give the slab's pages back to the system: its entries read zero.
    fn release(&mut self) {
        #[cfg(target_os = "linux")]
        // SAFETY: our own mapping, which nothing else uses now.
        unsafe {
            libc::madvise(self.ptr.cast(), self.cap * std::mem::size_of::<T>(), libc::MADV_DONTNEED);
        }
        #[cfg(not(target_os = "linux"))]
        self.zero(self.cap);
    }

    /// Zero entries `at..at + n` of a slab others may be writing elsewhere.
    fn zero_range(&self, at: usize, n: usize) {
        debug_assert!(at + n <= self.cap);
        // SAFETY: within the slab, in entries no one else writes now.
        unsafe { std::ptr::write_bytes(self.ptr.add(at), 0, n) };
    }

    #[inline(always)]
    pub(super) fn ptr(&self) -> *mut T {
        self.ptr
    }
}

impl<T> Drop for Slab<T> {
    fn drop(&mut self) {
        let layout = Layout::array::<T>(self.cap).expect("heap table size");
        // SAFETY: allocated in `new` with this layout.
        #[cfg(target_os = "linux")]
        unsafe {
            libc::munmap(self.ptr.cast(), layout.size());
        }
        #[cfg(not(target_os = "linux"))]
        unsafe {
            dealloc(self.ptr.cast(), layout)
        };
    }
}

/// The heap's tables are full: the declaration starts over on a fresh heap.
pub(super) struct Full;

/// Move the pages of `bytes` at `src` to `dst`, leaving `src` mapped with
/// no pages. Before Linux 6.17 a move cannot span mappings, and a failed
/// move onto a fixed address unmaps it first: so each piece moves first to
/// an address of the system's choice, where it is one mapping, and from
/// there onto `dst`. Pieces that cannot move leave `dst` as it was, or
/// mapped afresh. True if any piece moved.
///
/// # Safety
/// Both ranges are page-aligned private anonymous memory of ours that
/// nothing touches meanwhile.
#[cfg(target_os = "linux")]
unsafe fn move_pages(src: *mut u8, dst: *mut u8, bytes: usize) -> bool {
    const PAGE: usize = 4096;
    let q = unsafe { libc::mremap(src.cast(), bytes, bytes, libc::MREMAP_MAYMOVE | libc::MREMAP_DONTUNMAP) };
    if q == libc::MAP_FAILED {
        if bytes <= PAGE {
            return false;
        }
        let half = (bytes / 2).next_multiple_of(PAGE);
        // SAFETY: the two halves of the same ranges.
        let a = unsafe { move_pages(src, dst, half) };
        let b = unsafe { move_pages(src.add(half), dst.add(half), bytes - half) };
        return a || b;
    }
    let r = unsafe { libc::mremap(q, bytes, bytes, libc::MREMAP_MAYMOVE | libc::MREMAP_FIXED, dst.cast::<libc::c_void>()) };
    if r != libc::MAP_FAILED {
        return true;
    }
    // `dst` may be unmapped by now: map it afresh.
    unsafe {
        libc::munmap(q, bytes);
        let m = libc::mmap(
            dst.cast(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE | libc::MAP_FIXED,
            -1,
            0,
        );
        assert!(m != libc::MAP_FAILED, "cannot map the hc heap again");
    }
    false
}

/// A table whose pages can go back to the system.
trait Release {
    fn release(&mut self);
}

impl<T> Release for Slab<T> {
    fn release(&mut self) {
        Slab::release(self);
    }
}

/// Open addressing from values or keys to 32-bit words, for memos few
/// values have. An entry is `key << 32 | word`; key 0 marks an empty slot.
/// A full table keeps what it has and refuses more.
pub(super) struct SideMap {
    entries: Slab<AtomicU64>,
}

impl SideMap {
    const PROBES: usize = 32;

    fn reset(&mut self) {
        let n = self.entries.len();
        self.entries.zero(n);
    }

    fn new(slots: usize) -> Self {
        let slots = slots.next_power_of_two().max(1024);
        Self { entries: Slab::new(slots) }
    }

    #[inline(always)]
    fn slot(&self, key: u32) -> usize {
        (u64::from(key).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40) as usize & (self.entries.len() - 1)
    }

    #[inline]
    pub(super) fn get(&self, key: u32) -> u32 {
        let mask = self.entries.len() - 1;
        let mut at = self.slot(key);
        for _ in 0..Self::PROBES {
            let e = self.entries.slice()[at].load(Acquire);
            if e >> 32 == u64::from(key) {
                return e as u32;
            }
            if e == 0 {
                return 0;
            }
            at = (at + 1) & mask;
        }
        0
    }

    /// Whether the entry is now in the table.
    pub(super) fn insert(&self, key: u32, word: u32) -> bool {
        debug_assert!(key != 0);
        let mask = self.entries.len() - 1;
        let mut at = self.slot(key);
        let entry = u64::from(key) << 32 | u64::from(word);
        for _ in 0..Self::PROBES {
            let e = self.entries.slice()[at].load(Acquire);
            if e >> 32 == u64::from(key) {
                self.entries.slice()[at].store(entry, Release);
                return true;
            }
            if e == 0 {
                match self.entries.slice()[at].compare_exchange(0, entry, Release, Acquire) {
                    Ok(_) => return true,
                    Err(now) if now >> 32 == u64::from(key) => {
                        self.entries.slice()[at].store(entry, Release);
                        return true;
                    }
                    Err(_) => {}
                }
            }
            at = (at + 1) & mask;
        }
        false
    }
}

/// 24-bit entry ID + 8-bit hash fingerprint packed into 4 bytes (half the
/// memory and cache footprint of 8-byte chains; supports up to 16.7M entries).
const CHAIN_ID_BITS: u32 = 24;
const CHAIN_ID_MASK: u32 = (1 << CHAIN_ID_BITS) - 1;
const CHAIN_TAG_SHIFT: u32 = CHAIN_ID_BITS;

/// Hash chains over the entries of a table: each bucket holds the first
/// entry with its hash, each entry the next with its hash, so a walk reads
/// an entry only when its 8-bit tag matches.
struct Chains {
    buckets: Slab<AtomicU32>,
    /// By entry: `(hash << 24) | next` of the entry after it.
    links: Slab<u32>,
    shift: u32,
}

impl Chains {
    fn reset(&mut self) {
        let n = self.buckets.len();
        self.buckets.zero(n);
    }

    fn new(buckets: usize, entries: usize) -> Self {
        let buckets = buckets.next_power_of_two().max(1024);
        Self { buckets: Slab::new(buckets), links: Slab::new(entries), shift: shift_for(buckets) }
    }

    /// The entry `same` recognises among those hashed `hash` (0 if none).
    #[inline(always)]
    fn find(&self, hash: u32, same: impl Fn(u32) -> bool) -> u32 {
        // SAFETY: as in `find_or_add`.
        let bucket = unsafe { self.buckets.slice().get_unchecked((hash >> self.shift) as usize) };
        let links = self.links.ptr();
        let tag = hash << CHAIN_TAG_SHIFT;
        let mut at = bucket.load(Acquire);
        while at != 0 {
            let id = at & CHAIN_ID_MASK;
            if (at & !CHAIN_ID_MASK) == tag && same(id) {
                return id;
            }
            // SAFETY: a published entry's link, written before it was.
            at = unsafe { *links.add(id as usize) };
        }
        0
    }

    /// The entry `same` recognises among those hashed `hash`, or the one
    /// `make` adds (given nothing equal is there).
    #[inline]
    fn find_or_add(
        &self,
        hash: u32,
        same: impl Fn(u32) -> bool,
        make: impl FnOnce() -> Result<u32, Full>,
    ) -> Result<u32, Full> {
        // SAFETY: the shift leaves fewer bits than the bucket count's.
        let bucket = unsafe { self.buckets.slice().get_unchecked((hash >> self.shift) as usize) };
        let links = self.links.ptr();
        let tag = hash << CHAIN_TAG_SHIFT;
        let mut head = bucket.load(Acquire);
        let mut seen = 0u32;
        let mut make = Some(make);
        let mut mine = 0u32;
        loop {
            // Entries pushed since `seen`, the head last checked.
            let mut at = head;
            while at != seen && at != 0 {
                let id = at & CHAIN_ID_MASK;
                if (at & !CHAIN_ID_MASK) == tag && same(id) {
                    return Ok(id);
                }
                // SAFETY: a published entry's link, written before it was.
                at = unsafe { *links.add(id as usize) };
            }
            if mine == 0 {
                mine = (make.take().expect("made once"))()?;
            }
            debug_assert!(mine <= CHAIN_ID_MASK);
            // SAFETY: an unpublished entry's link.
            unsafe { *links.add(mine as usize) = head };
            let entry = tag | mine;
            match bucket.compare_exchange(head, entry, Release, Acquire) {
                Ok(_) => return Ok(mine),
                Err(now) => {
                    seen = head;
                    head = now;
                }
            }
        }
    }
}

/// Universe substitutions: parameters and their values, numbered.
struct Subs {
    map: HashMap<(Params, Levels), u32>,
    len: u32,
}

/// A heap's tables, kept for the next heap of the same size when the heap
/// is freed: writing them again is cheaper than faulting fresh pages in.
pub(super) struct Tables {
    soft: u32,
    pub(super) val: Slab<PackedVal>,
    pub(super) memo: Slab<Memo>,
    pub(super) args: Slab<V>,
    pub(super) env: Slab<Binding>,
    /// The child of each row whose slot is the placeholder (0 if none yet).
    pub(super) pads: Slab<AtomicU32>,
    /// Values by fingerprint.
    ids: Chains,
    /// Rows by slot and parent.
    eids: Chains,
    /// Weak head normal forms (`Memo::core` has `SIDE`).
    pub(super) wh: SideMap,
    /// Closed base expressions values are the values of (`Memo::delta`
    /// has `SIDE`).
    pub(super) origin: SideMap,
    sub_list: Slab<(Params, Levels)>,
    /// The root row of each substitution (0 if none yet).
    roots: Slab<AtomicU32>,
    /// Entries used, to clear on reuse: values, rows, substitutions.
    used: (u32, u32, u32),
    /// Arguments used.
    args_used: u32,
}

impl Tables {
    /// Tables for a heap of `soft` values whose indexes have `buckets`
    /// buckets.
    fn new(soft: u32, buckets: usize) -> Self {
        let val_cap = soft.saturating_mul(ROOM).min(CHAIN_ID_MASK) as usize;
        let row_cap = val_cap.saturating_mul(2).min(CHAIN_ID_MASK as usize);
        let args_cap = val_cap.saturating_mul(4).min(u32::MAX as usize / 2);
        let sub_cap = (soft as usize / 8).max(4096);
        Self {
            soft,
            val: Slab::new(val_cap),
            memo: Slab::new(val_cap),
            args: Slab::new(args_cap),
            env: Slab::new(row_cap),
            pads: Slab::new(row_cap),
            ids: Chains::new(buckets, val_cap),
            eids: Chains::new(buckets, row_cap),
            wh: SideMap::new(soft as usize / 2),
            origin: SideMap::new(soft as usize / 8),
            sub_list: Slab::new(sub_cap),
            roots: Slab::new(sub_cap),
            used: (0, 0, 0),
            args_used: 0,
        }
    }

    /// Back to all zeros where a heap reads before it writes.
    fn reset(&mut self) {
        let (vals, rows, subs) = self.used;
        self.memo.zero(vals as usize);
        self.pads.zero(rows as usize);
        self.roots.zero(subs as usize);
        self.ids.reset();
        self.eids.reset();
        self.wh.reset();
        self.origin.reset();
        self.used = (0, 0, 0);
        self.args_used = 0;
    }
}

/// Tables of freed heaps, and where their pages go.
#[derive(Default)]
pub(super) struct Pool {
    /// A freed heap's tables, for the next heap of the same size. Its
    /// tables filled in order have given their pages to `current`.
    spare: Mutex<Vec<Tables>>,
    /// The slot's current heap.
    current: Mutex<std::sync::Weak<Heap>>,
}

/// Entries a worker reserves at a time, so that workers do not contend
/// for the heap's counters.
const BLOCK: u32 = 256;

/// A worker's reserved entries: next and end of values, rows, arguments.
#[derive(Default)]
pub(super) struct Cursor {
    val: (u32, u32),
    row: (u32, u32),
    args: (u32, u32),
}

/// A heap.
pub(super) struct Heap {
    /// Which heap of its slot this is.
    pub(super) generation: u64,
    /// Values past which the heap retires.
    pub(super) soft: u32,
    t: std::mem::ManuallyDrop<Tables>,
    pool: Arc<Pool>,
    // Counters, each on its own cache line.
    vals: Padded,
    args_len: Padded,
    rows: Padded,
    val_cap: u32,
    args_cap: u32,
    row_cap: u32,
    subs: Mutex<Subs>,
    sub_cap: u32,
    /// Held to hand out entries, and to give a freed heap's pages to the
    /// entries no one has yet.
    fill: Mutex<()>,
    /// Locals unique in the heap.
    unique: AtomicU32,
    /// The highest visibility limit of the declarations the heap served.
    pub(super) limit: AtomicU32,
}

#[repr(align(128))]
#[derive(Default)]
struct Padded(AtomicU32);

impl std::ops::Deref for Heap {
    type Target = Tables;
    #[inline(always)]
    fn deref(&self) -> &Tables {
        &self.t
    }
}

impl Drop for Heap {
    fn drop(&mut self) {
        // SAFETY: taken once, here.
        let mut t = unsafe { std::mem::ManuallyDrop::take(&mut self.t) };
        t.used = (
            self.values().min(self.val_cap),
            self.row_count().min(self.row_cap),
            self.subs().min(self.sub_cap),
        );
        t.args_used = self.args_count().min(self.args_cap);
        let current = self.pool.current.lock().unwrap_or_else(|e| e.into_inner()).upgrade();
        if let Some(current) = current {
            current.take_pages(&mut t);
        }
        let mut spare = self.pool.spare.lock().unwrap_or_else(|e| e.into_inner());
        if spare.is_empty() {
            spare.push(t);
        }
    }
}

#[inline(always)]
fn shift_for(slots: usize) -> u32 {
    slots.leading_zeros() + 1 - (usize::BITS - 32)
}

/// Values a heap has room for, as a multiple of its size: declarations
/// under way when it retires keep adding to it. Its indexes have a bucket
/// per value of its size, so chains stay this short; a declaration that
/// needs more starts over on a heap of its own.
const ROOM: u32 = 4;

impl Heap {
    /// A heap that retires past `soft` values, on tables from `pool` if it
    /// has some of that size.
    pub(super) fn new(generation: u64, soft: u32, buckets: usize, pool: Arc<Pool>) -> Self {
        let soft = soft.max(1024);
        let buckets = buckets.next_power_of_two().max(1024);
        let reused = {
            let mut p = pool.spare.lock().unwrap_or_else(|e| e.into_inner());
            p.retain(|t| t.soft == soft && t.ids.buckets.len() == buckets);
            p.pop()
        };
        let t = match reused {
            Some(mut t) => {
                t.reset();
                t
            }
            None => Tables::new(soft, buckets),
        };
        let h = Self {
            generation,
            soft,
            val_cap: t.val.len() as u32,
            row_cap: t.env.len() as u32,
            args_cap: t.args.len() as u32,
            sub_cap: t.roots.len() as u32,
            t: std::mem::ManuallyDrop::new(t),
            pool,
            vals: Padded::default(),
            args_len: Padded::default(),
            rows: Padded::default(),
            subs: Mutex::new(Subs { map: HashMap::default(), len: 0 }),
            fill: Mutex::new(()),
            unique: AtomicU32::new(0),
            limit: AtomicU32::new(0),
        };
        h.init();
        h
    }

    /// Reset a uniquely owned heap in place without allocating a second
    /// generation (used by private per-worker heaps).
    pub(super) fn reset_in_place(&mut self) {
        self.t.used = (
            self.values().min(self.val_cap),
            self.row_count().min(self.row_cap),
            self.subs().min(self.sub_cap),
        );
        self.t.args_used = self.args_count().min(self.args_cap);
        self.t.reset();
        self.vals.0.store(0, Relaxed);
        self.rows.0.store(0, Relaxed);
        self.args_len.0.store(0, Relaxed);
        self.unique.store(0, Relaxed);
        self.limit.store(0, Relaxed);
        {
            let subs = self.subs.get_mut().unwrap_or_else(|e| e.into_inner());
            subs.map.clear();
            subs.len = 0;
        }
        self.init();
    }

    fn init(&self) {
        // Value 0 marks an absent memo; value 1 is the interned `Sort 0`,
        // also the placeholder of unread environment slots. Row 0 is the
        // empty environment, substitution 0 the empty one.
        let sort = Val::Sort(crate::arena::level::Univ::ZERO);
        let psort = sort.pack();
        // SAFETY: not yet published.
        unsafe { self.val.ptr().write(psort) };
        self.vals.0.store(2, Relaxed);
        let mut cur = Cursor { val: (1, 2), ..Cursor::default() };
        let one = self
            .intern(&mut cur, || 0, super::fingerprint(sort), |_| false, |id, _| {
                // SAFETY: a reserved, unpublished slot.
                unsafe { self.val.ptr().add(id as usize).write(psort) };
                Ok(())
            })
            .ok();
        debug_assert_eq!(one, Some(super::PLACEHOLDER));
        // SAFETY: not yet published; reused tables hold an old heap's row.
        unsafe { self.env.ptr().write(Binding { slot: 0, sub: 0, anc: [0; ANC], top: 0, vmax: 0 }) };
        self.rows.0.store(1, Relaxed);
        let mut subs = self.subs.lock().unwrap();
        subs.map.insert((Params::EMPTY, Levels::EMPTY), 0);
        subs.len = 1;
    }

    #[inline(always)]
    pub(super) fn values(&self) -> u32 {
        self.vals.0.load(Relaxed)
    }

    #[inline(always)]
    pub(super) fn row_count(&self) -> u32 {
        self.rows.0.load(Relaxed)
    }

    #[inline(always)]
    pub(super) fn args_count(&self) -> u32 {
        self.args_len.0.load(Relaxed)
    }

    /// Whether declarations that start now should move to a fresh heap.
    pub(super) fn retiring(&self) -> bool {
        self.values() > self.soft || self.row_count() > 2 * self.soft
    }

    /// Take `n` entries (at least `BLOCK`) of `counter` below `cap` into
    /// a worker's range.
    #[cold]
    fn refill(&self, counter: &Padded, cap: u32, range: &mut (u32, u32), n: u32) -> Result<(), Full> {
        let _fill = self.fill.lock().unwrap_or_else(|e| e.into_inner());
        let take = n.max(BLOCK);
        let start = counter.0.fetch_add(take, Relaxed);
        if u64::from(start) + u64::from(take) > u64::from(cap) {
            *range = (0, 0);
            return Err(Full);
        }
        *range = (start, start + take);
        Ok(())
    }

    /// Reserve a value slot numbered above `need`.
    #[inline]
    fn reserve_value(&self, cur: &mut Cursor, need: u32) -> Result<u32, Full> {
        if cur.val.0 == cur.val.1 || cur.val.0 <= need {
            // The counter is past every number given out, `need` included.
            self.refill(&self.vals, self.val_cap, &mut cur.val, BLOCK)?;
        }
        cur.val.0 += 1;
        Ok(cur.val.0 - 1)
    }

    /// The value equal to the one `write` makes, which `same` recognises
    /// by its index, hashed `hash`: an existing one, or a new one `write`
    /// fills in, given its index. A new value is numbered above `need()`,
    /// the highest number it contains, so that a value never contains one
    /// numbered above it: then a value numbered below a fresh local cannot
    /// contain it. `need` runs only for a new value.
    #[inline]
    pub(super) fn intern(
        &self,
        cur: &mut Cursor,
        need: impl FnOnce() -> u32,
        hash: u32,
        same: impl Fn(u32) -> bool,
        write: impl FnOnce(u32, &mut Cursor) -> Result<(), Full>,
    ) -> Result<V, Full> {
        self.ids.find_or_add(hash, same, || {
            let id = self.reserve_value(cur, need())?;
            write(id, cur)?;
            Ok(id)
        })
    }

    /// The value `same` recognises among those hashed `hash` (0 if none).
    #[inline(always)]
    pub(super) fn find(&self, hash: u32, same: impl Fn(u32) -> bool) -> V {
        self.ids.find(hash, same)
    }

    /// Room for `n` arguments: the index of the first.
    #[inline]
    pub(super) fn reserve_args(&self, cur: &mut Cursor, n: u32) -> Result<u32, Full> {
        if cur.args.1 - cur.args.0 < n {
            self.refill(&self.args_len, self.args_cap, &mut cur.args, n.max(4 * BLOCK))?;
        }
        cur.args.0 += n;
        Ok(cur.args.0 - n)
    }

    /// Reserve a row.
    #[inline]
    pub(super) fn reserve_row(&self, cur: &mut Cursor) -> Result<Env, Full> {
        if cur.row.0 == cur.row.1 {
            self.refill(&self.rows, self.row_cap, &mut cur.row, BLOCK)?;
        }
        cur.row.0 += 1;
        Ok(cur.row.0 - 1)
    }

    /// The row binding `slot` under `parent`: an existing one, or row
    /// `make` writes.
    #[inline]
    pub(super) fn intern_row(
        &self,
        cur: &mut Cursor,
        slot: V,
        parent: Env,
        make: impl FnOnce(Env) -> Result<(), Full>,
    ) -> Result<Env, Full> {
        let env = self.env.ptr();
        self.eids.find_or_add(
            super::row_hash(slot, parent),
            |row| {
                // SAFETY: a published row.
                let b = unsafe { &*env.add(row as usize) };
                b.slot == slot && b.anc[0] == parent
            },
            || {
                let id = self.reserve_row(cur)?;
                make(id)?;
                Ok(id)
            },
        )
    }

    /// The row binding `slot` under `parent`, if there is one (0 if not).
    #[inline(always)]
    pub(super) fn find_row(&self, slot: V, parent: Env) -> Env {
        let env = self.env.ptr();
        self.eids.find(super::row_hash(slot, parent), |row| {
            // SAFETY: a published row.
            let b = unsafe { &*env.add(row as usize) };
            b.slot == slot && b.anc[0] == parent
        })
    }

    /// The root row of substitution `sub`.
    pub(super) fn root(&self, cur: &mut Cursor, sub: u32) -> Result<Env, Full> {
        // SAFETY: `sub` was given out by `bind`, below its capacity.
        let cell = unsafe { &*self.roots.ptr().add(sub as usize) };
        let env = cell.load(Acquire);
        if env != 0 {
            return Ok(env);
        }
        let id = self.reserve_row(cur)?;
        // SAFETY: a fresh row.
        unsafe {
            self.env.ptr().add(id as usize).write(Binding { slot: 0, sub, anc: [id; ANC], top: 0, vmax: 0 });
        }
        match cell.compare_exchange(0, id, Release, Acquire) {
            Ok(_) => Ok(id),
            Err(now) => Ok(now),
        }
    }

    /// The number of the substitution of `levels` for `params`.
    pub(super) fn bind(&self, params: Params, levels: Levels) -> Result<u32, Full> {
        let mut subs = self.subs.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&s) = subs.map.get(&(params, levels)) {
            return Ok(s);
        }
        let s = subs.len;
        if s >= self.sub_cap {
            drop(subs);
            return Err(Full);
        }
        // SAFETY: below capacity; published under the lock and through rows.
        unsafe { self.sub_list.ptr().add(s as usize).write((params, levels)) };
        subs.len += 1;
        subs.map.insert((params, levels), s);
        Ok(s)
    }

    #[inline]
    pub(super) fn sub(&self, sub: u32) -> (Params, Levels) {
        // SAFETY: `sub` was given out by `bind`.
        unsafe { *self.sub_list.ptr().add(sub as usize) }
    }

    pub(super) fn subs(&self) -> u32 {
        self.subs.lock().unwrap_or_else(|e| e.into_inner()).len
    }

    /// Take the pages of a freed heap's tables that fill in order, as
    /// entries past those handed out: faulting fresh pages in costs more
    /// than moving written ones, and a freed heap's pages kept for reuse
    /// would count twice in the resident set. Entries that must read zero
    /// before they are written are zeroed.
    fn take_pages(&self, t: &mut Tables) {
        // Entries per page boundary common to every table moved.
        const UNIT: usize = 1024;
        let up = |n: u32| (n as usize).next_multiple_of(UNIT);
        let _fill = self.fill.lock().unwrap_or_else(|e| e.into_inner());
        // Only as many entries as the heap is likely to fill before it
        // retires: pages past those would stay resident unused.
        let want = |used: u32, cap: u32, per_value: f64| {
            let end = (f64::from(self.soft) * per_value * 1.1) as usize;
            (up(used), end.min(cap as usize))
        };
        let (vals, rows, _) = t.used;
        let (at, end) = want(self.vals.0.load(Relaxed), self.val_cap, 1.0);
        let n = up(vals).min(end.saturating_sub(at) / UNIT * UNIT);
        if n > 0 {
            t.val.give(n, &self.val, at);
            t.ids.links.give(n, &self.ids.links, at);
            if t.memo.give(n, &self.memo, at) {
                self.memo.zero_range(at, n);
            }
        }
        let (at, end) = want(self.rows.0.load(Relaxed), self.row_cap, 1.0);
        let n = up(rows).min(end.saturating_sub(at) / UNIT * UNIT);
        if n > 0 {
            t.env.give(n, &self.env, at);
            t.eids.links.give(n, &self.eids.links, at);
            if t.pads.give(n, &self.pads, at) {
                self.pads.zero_range(at, n);
            }
        }
        let (at, end) = want(self.args_len.0.load(Relaxed), self.args_cap, 3.0);
        let n = up(t.args_used).min(end.saturating_sub(at) / UNIT * UNIT);
        if n > 0 {
            t.args.give(n, &self.args, at);
        }
        // What was not given goes back to the system: the next heap that
        // takes these tables gets pages from the heap freed before it.
        for slab in [&mut t.val as &mut dyn Release, &mut t.memo, &mut t.args, &mut t.env, &mut t.pads, &mut t.ids.links, &mut t.eids.links] {
            slab.release();
        }
        t.used.0 = 0;
        t.used.1 = 0;
    }

    /// A fresh unique local number.
    pub(super) fn unique(&self) -> u32 {
        self.unique.fetch_add(1, Relaxed) + 1
    }
}

/// Heaps retired.
pub(in crate::kernel) static HEAPS: AtomicU64 = AtomicU64::new(0);

/// Where the workers of a parallel check find the current heap.
pub(in crate::kernel) struct HeapSlot {
    current: Mutex<Option<Arc<Heap>>>,
    generation: AtomicU64,
    max: u32,
    /// The size of the first heap.
    start: u32,
    pool: Arc<Pool>,
    /// Whether the heaps' indexes have a bucket for every value they can
    /// hold.
    dense: bool,
    /// True when a single worker exclusively owns the heap (so `current` does
    /// not hold a second `Arc` reference and `reset_in_place` always succeeds).
    private: bool,
}

impl HeapSlot {
    pub(in crate::kernel) fn new(max: u32) -> Self {
        Self::make(max, 1 << 16, false, false)
    }

    /// A private slot owned by one worker; its heaps reset in place once they
    /// reach `max`, avoiding a second resident generation.
    pub(in crate::kernel) fn private(max: u32) -> Self {
        Self::make(max, 1 << 16, false, true)
    }

    /// A slot whose heaps all have `size` values.
    pub(super) fn fixed(size: u32) -> Self {
        Self::make(size, size, true, false)
    }

    fn make(max: u32, start: u32, dense: bool, private: bool) -> Self {
        let pool = Arc::new(Pool::default());
        let size = start.min(max);
        let first = Arc::new(Heap::new(0, size, Self::buckets(size, dense), pool.clone()));
        *pool.current.lock().unwrap() = Arc::downgrade(&first);
        Self {
            current: Mutex::new(Some(first)),
            generation: AtomicU64::new(0),
            max,
            start,
            pool,
            dense,
            private,
        }
    }

    #[inline(always)]
    pub(in crate::kernel) fn max(&self) -> u32 {
        self.max
    }

    /// The index buckets of a heap of `size` values: one per value it can
    /// hold if it never retires (a declaration's own heap, which fills up
    /// in one go), else one per value of its size.
    fn buckets(size: u32, dense: bool) -> usize {
        if dense { size as usize * ROOM as usize } else { size as usize }
    }

    /// The size of the heap of a generation: small first, so that small
    /// inputs stay small, doubling up to `max`.
    fn size(generation: u64, max: u32) -> u32 {
        let start = 1u64 << 16;
        (start << generation.min(32)).min(u64::from(max)) as u32
    }

    #[inline(always)]
    pub(super) fn generation(&self) -> u64 {
        self.generation.load(Acquire)
    }

    pub(super) fn current(&self) -> Arc<Heap> {
        let mut guard = self.current.lock().unwrap_or_else(|e| e.into_inner());
        if self.private {
            guard.take().expect("private heap already taken")
        } else {
            guard.as_ref().expect("shared heap").clone()
        }
    }

    /// Retire `old` if it is still the current heap; the current heap.
    pub(super) fn retire(&self, old: &Heap) -> Arc<Heap> {
        let start = self.start;
        self.replace(old, |next| Self::size(next, self.max).max(start))
    }

    fn replace(&self, old: &Heap, size: impl FnOnce(u64) -> u32) -> Arc<Heap> {
        let mut current = self.current.lock().unwrap_or_else(|e| e.into_inner());
        if self.private {
            HEAPS.fetch_add(1, Relaxed);
            let next = old.generation + 1;
            let size = size(next);
            let fresh = Arc::new(Heap::new(next, size, Self::buckets(size, self.dense), self.pool.clone()));
            *self.pool.current.lock().unwrap_or_else(|e| e.into_inner()) = Arc::downgrade(&fresh);
            self.generation.store(next, Release);
            return fresh;
        }
        let cur = current.as_mut().expect("shared heap");
        if cur.generation == old.generation {
            HEAPS.fetch_add(1, Relaxed);
            if std::env::var_os("AITP_HC_HEAPS").is_some() {
                eprintln!("HEAP gen {} values {} rows {} args {} subs {}", old.generation, old.values(), old.row_count(), old.args_count(), old.subs());
            }
            let next = old.generation + 1;
            let size = size(next);
            *cur = Arc::new(Heap::new(next, size, Self::buckets(size, self.dense), self.pool.clone()));
            *self.pool.current.lock().unwrap_or_else(|e| e.into_inner()) = Arc::downgrade(cur);
            self.generation.store(next, Release);
        }
        cur.clone()
    }
}
