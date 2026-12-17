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

use super::{ANC, Binding, Env, Memo, V, Val};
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

/// Open addressing from values or keys to 32-bit words, for memos few
/// values have. An entry is `key << 32 | word`; key 0 marks an empty slot.
/// A full table keeps what it has and refuses more.
pub(super) struct SideMap {
    entries: Slab<AtomicU64>,
}

impl SideMap {
    const PROBES: usize = 32;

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

/// Hash chains over the entries of a table: each bucket holds the first
/// entry with its hash, each entry the next with its hash, so a walk reads
/// an entry only when its hash matches.
struct Chains {
    buckets: Slab<AtomicU64>,
    /// By entry: `hash << 32 | next` of the entry after it.
    links: Slab<u64>,
    shift: u32,
}

impl Chains {
    fn new(buckets: usize, entries: usize) -> Self {
        let buckets = buckets.next_power_of_two().max(1024);
        Self { buckets: Slab::new(buckets), links: Slab::new(entries), shift: shift_for(buckets) }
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
        let mut head = bucket.load(Acquire);
        let mut seen = 0u64;
        let mut make = Some(make);
        let mut mine = 0u32;
        loop {
            // Entries pushed since `seen`, the head last checked.
            let mut at = head;
            while at != seen && at as u32 != 0 {
                let id = at as u32;
                if (at >> 32) as u32 == hash && same(id) {
                    return Ok(id);
                }
                // SAFETY: a published entry's link, written before it was.
                at = unsafe { *links.add(id as usize) };
            }
            if mine == 0 {
                mine = (make.take().expect("made once"))()?;
            }
            // SAFETY: an unpublished entry's link.
            unsafe { *links.add(mine as usize) = head };
            let entry = u64::from(hash) << 32 | u64::from(mine);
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

/// A heap.
pub(super) struct Heap {
    /// Which heap of its slot this is.
    pub(super) generation: u64,
    /// Values past which the heap retires.
    pub(super) soft: u32,
    pub(super) val: Slab<Val>,
    pub(super) memo: Slab<Memo>,
    pub(super) args: Slab<V>,
    pub(super) env: Slab<Binding>,
    /// The child of each row whose slot is the placeholder (0 if none yet).
    pub(super) pads: Slab<AtomicU32>,
    vals: AtomicU32,
    val_cap: u32,
    args_len: AtomicU32,
    args_cap: u32,
    rows: AtomicU32,
    row_cap: u32,
    /// Values by fingerprint.
    ids: Chains,
    /// Rows by slot and parent.
    eids: Chains,
    /// Weak head normal forms (`Memo::core` has `SIDE`).
    pub(super) wh: SideMap,
    /// Closed base expressions values are the values of (`Memo::delta`
    /// has `SIDE`).
    pub(super) origin: SideMap,
    subs: Mutex<Subs>,
    sub_list: Slab<(Params, Levels)>,
    sub_cap: u32,
    /// The root row of each substitution (0 if none yet).
    roots: Slab<AtomicU32>,
    /// Locals unique in the heap.
    unique: AtomicU32,
    /// The highest visibility limit of the declarations the heap served.
    pub(super) limit: AtomicU32,
}

#[inline(always)]
fn shift_for(slots: usize) -> u32 {
    slots.leading_zeros() + 1 - (usize::BITS - 32)
}

/// Values a heap has room for, as a multiple of its size: declarations
/// under way when it retires keep adding to it.
const ROOM: u32 = 16;

impl Heap {
    /// A heap that retires past `soft` values.
    pub(super) fn new(generation: u64, soft: u32) -> Self {
        let soft = soft.max(1024);
        let val_cap = soft.saturating_mul(ROOM).min(super::ABS - 1);
        let row_cap = val_cap.saturating_mul(2).min(u32::MAX / 2);
        let args_cap = val_cap.saturating_mul(4).min(u32::MAX / 2);
        let sub_cap = (soft / 8).max(4096);
        let h = Self {
            generation,
            soft,
            val: Slab::new(val_cap as usize),
            memo: Slab::new(val_cap as usize),
            args: Slab::new(args_cap as usize),
            env: Slab::new(row_cap as usize),
            pads: Slab::new(row_cap as usize),
            vals: AtomicU32::new(0),
            val_cap,
            args_len: AtomicU32::new(0),
            args_cap,
            rows: AtomicU32::new(0),
            row_cap,
            ids: Chains::new(soft as usize, val_cap as usize),
            eids: Chains::new(2 * soft as usize, row_cap as usize),
            wh: SideMap::new(soft as usize / 2),
            origin: SideMap::new(soft as usize / 8),
            subs: Mutex::new(Subs { map: HashMap::default(), len: 0 }),
            sub_list: Slab::new(sub_cap as usize),
            sub_cap,
            roots: Slab::new(sub_cap as usize),
            unique: AtomicU32::new(0),
            limit: AtomicU32::new(0),
        };
        h.init();
        h
    }

    fn init(&self) {
        // Value 0 marks an absent memo; value 1 is the interned `Sort 0`,
        // also the placeholder of unread environment slots. Row 0 is the
        // empty environment, substitution 0 the empty one.
        let sort = Val::Sort(crate::arena::level::Univ::ZERO);
        // SAFETY: not yet published.
        unsafe { self.val.ptr().write(sort) };
        self.vals.store(1, Relaxed);
        let one = self
            .intern(super::fingerprint(sort), |_| false, |id| {
                // SAFETY: a reserved, unpublished slot.
                unsafe { self.val.ptr().add(id as usize).write(sort) };
                Ok(())
            })
            .ok();
        debug_assert_eq!(one, Some(super::PLACEHOLDER));
        self.rows.store(1, Relaxed);
        let mut subs = self.subs.lock().unwrap();
        subs.map.insert((Params::EMPTY, Levels::EMPTY), 0);
        subs.len = 1;
    }

    #[inline(always)]
    pub(super) fn values(&self) -> u32 {
        self.vals.load(Relaxed)
    }

    #[inline(always)]
    pub(super) fn row_count(&self) -> u32 {
        self.rows.load(Relaxed)
    }

    #[inline(always)]
    pub(super) fn args_count(&self) -> u32 {
        self.args_len.load(Relaxed)
    }

    /// Whether declarations that start now should move to a fresh heap.
    pub(super) fn retiring(&self) -> bool {
        self.values() > self.soft || self.row_count() > 2 * self.soft
    }

    /// Reserve a value slot.
    #[inline]
    fn reserve_value(&self) -> Result<u32, Full> {
        let id = self.vals.fetch_add(1, Relaxed);
        if id >= self.val_cap {
            return Err(Full);
        }
        Ok(id)
    }

    /// The value equal to the one `write` makes, which `same` recognises
    /// by its index, hashed `hash`: an existing one, or a new one `write`
    /// fills in, given its index.
    #[inline]
    pub(super) fn intern(
        &self,
        hash: u32,
        same: impl Fn(u32) -> bool,
        write: impl FnOnce(u32) -> Result<(), Full>,
    ) -> Result<V, Full> {
        self.ids.find_or_add(hash, same, || {
            let id = self.reserve_value()?;
            write(id)?;
            Ok(id)
        })
    }

    /// Room for `n` arguments: the index of the first.
    #[inline]
    pub(super) fn reserve_args(&self, n: u32) -> Result<u32, Full> {
        let start = self.args_len.fetch_add(n, Relaxed);
        if u64::from(start) + u64::from(n) > u64::from(self.args_cap) {
            return Err(Full);
        }
        Ok(start)
    }

    /// Reserve a row.
    #[inline]
    pub(super) fn reserve_row(&self) -> Result<Env, Full> {
        let id = self.rows.fetch_add(1, Relaxed);
        if id >= self.row_cap {
            return Err(Full);
        }
        Ok(id)
    }

    /// The row binding `slot` under `parent`: an existing one, or row
    /// `make` writes.
    #[inline]
    pub(super) fn intern_row(
        &self,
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
                let id = self.reserve_row()?;
                make(id)?;
                Ok(id)
            },
        )
    }

    /// The root row of substitution `sub`.
    pub(super) fn root(&self, sub: u32) -> Result<Env, Full> {
        // SAFETY: `sub` was given out by `bind`, below its capacity.
        let cell = unsafe { &*self.roots.ptr().add(sub as usize) };
        let env = cell.load(Acquire);
        if env != 0 {
            return Ok(env);
        }
        let id = self.reserve_row()?;
        // SAFETY: a fresh row.
        unsafe {
            self.env.ptr().add(id as usize).write(Binding { slot: 0, sub, anc: [id; ANC], top: 0 });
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

    /// A fresh unique local number.
    pub(super) fn unique(&self) -> u32 {
        self.unique.fetch_add(1, Relaxed) + 1
    }
}

/// Heaps retired.
pub(in crate::kernel) static HEAPS: AtomicU64 = AtomicU64::new(0);

/// Where the workers of a parallel check find the current heap.
pub(in crate::kernel) struct HeapSlot {
    current: Mutex<Arc<Heap>>,
    generation: AtomicU64,
    max: u32,
    /// The size of the first heap.
    start: u32,
}

impl HeapSlot {
    pub(in crate::kernel) fn new(max: u32) -> Self {
        let first = Arc::new(Heap::new(0, Self::size(0, max)));
        Self { current: Mutex::new(first), generation: AtomicU64::new(0), max, start: 1 << 16 }
    }

    /// A slot whose heaps all have `size` values.
    pub(super) fn fixed(size: u32) -> Self {
        let first = Arc::new(Heap::new(0, size));
        Self { current: Mutex::new(first), generation: AtomicU64::new(0), max: size, start: size }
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
        self.current.lock().unwrap_or_else(|e| e.into_inner()).clone()
    }

    /// Retire `old` if it is still the current heap; the current heap.
    pub(super) fn retire(&self, old: &Heap) -> Arc<Heap> {
        let start = self.start;
        self.replace(old, |next| Self::size(next, self.max).max(start))
    }

    fn replace(&self, old: &Heap, size: impl FnOnce(u64) -> u32) -> Arc<Heap> {
        let mut current = self.current.lock().unwrap_or_else(|e| e.into_inner());
        if current.generation == old.generation {
            HEAPS.fetch_add(1, Relaxed);
            if std::env::var_os("AITP_HC_HEAPS").is_some() {
                eprintln!("HEAP gen {} values {} rows {} args {} subs {}", old.generation, old.values(), old.row_count(), old.args_count(), old.subs());
            }
            let next = old.generation + 1;
            *current = Arc::new(Heap::new(next, size(next)));
            self.generation.store(next, Release);
        }
        current.clone()
    }
}
