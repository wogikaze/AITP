//! A fast first attempt at checking a declaration, by normalization by
//! evaluation (as the fastest Arena checkers do): terms are evaluated into
//! values with closures, so that beta reduction and instantiation push onto
//! an environment instead of rebuilding terms.
//!
//! Values, pointer-linked environments, and neutral argument slices are
//! bump-allocated in a single per-worker arena (`Bump`), with direct pointer
//! references (`VPtr`, `EnvPtr`) and inline memoization cells (`Cell<Option<VPtr>>`)
//! on the value variants that need them.
//!
//! It only ever accepts. Whenever it cannot establish that a declaration is
//! well typed (an unsupported feature, a conversion it cannot show, a budget
//! exhausted, or a real error) it gives up (`Bail`), and the declaration is
//! checked by the substitution-based kernel, which decides it. So this
//! checker must be sound, but need not be complete.

use super::{
    FLAG_HAS_VALUE, FLAG_INDUCTIVE, FLAG_NATIVE, FLAG_PARTIAL, FLAG_QUOTIENT, FLAG_RECURSOR,
    FLAG_UNSAFE, Kernel,
    natural::{NatError, NatId, NatOutcome, NatStore, NatValue, arithmetic},
    nbe_derive::{DOut, DRule, DTree, DeriveSlot, HOT_THRESHOLD, MAX_SLOTS, derive_rule},
};
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{LevelNode, Levels, Univ},
        lit::StrLit,
        name::{Name, Params},
    },
    hash::{HashMap, HashSet},
    profiler::{Counter as PC, count as pcount},
};
use std::{
    alloc::Layout,
    cell::Cell,
    mem::MaybeUninit,
    num::NonZeroU32,
    ptr::NonNull,
};
#[cfg(not(target_os = "linux"))]
use std::alloc::{alloc, dealloc};

/// Giving up: the declaration is left to the kernel.
#[derive(Debug)]
pub(super) struct Bail(u32);

type R<T> = Result<T, Bail>;

// ---------------------------------------------------------------------------
// Bump arena for values, environments, and inline argument slices

/// Address space reserved for one `Bump`: every 8-byte word a 32-bit
/// `NonZeroU32` handle can name (32 GiB), so a handle is an address with one
/// add. Pages are only committed when touched.
const RESERVE_BYTES: usize = 1 << 35;
/// Smallest reservation tried when the system refuses a large one.
const MIN_RESERVE_BYTES: usize = 1 << 30;

/// Bytes kept committed across session resets (4 MiB, a large input's whole
/// session): returning them at every reset made the next session fault the
/// same pages in again (cedar: 0.8M page faults, 4 s system time).
const RETAIN_BYTES: usize = 4 << 20;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn mmap(
        addr: *mut std::ffi::c_void,
        length: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut std::ffi::c_void;
    fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
    fn madvise(addr: *mut std::ffi::c_void, length: usize, advice: i32) -> i32;
}

/// Reserve the bump region: an anonymous `MAP_NORESERVE` mapping on Linux,
/// halving the size while the system refuses it.
fn bump_reserve() -> (NonNull<u8>, usize) {
    let mut bytes = RESERVE_BYTES;
    loop {
        #[cfg(target_os = "linux")]
        {
            const PROT_READ: i32 = 1;
            const PROT_WRITE: i32 = 2;
            const MAP_PRIVATE: i32 = 2;
            const MAP_ANONYMOUS: i32 = 0x20;
            const MAP_NORESERVE: i32 = 0x4000;
            let ptr = unsafe {
                mmap(
                    std::ptr::null_mut(),
                    bytes,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE,
                    -1,
                    0,
                )
            };
            if !ptr.is_null() && ptr as isize != -1 {
                return (NonNull::new(ptr as *mut u8).unwrap(), bytes);
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let layout = Layout::from_size_align(bytes, 8).expect("valid bump layout");
            if let Some(ptr) = NonNull::new(unsafe { alloc(layout) }) {
                return (ptr, bytes);
            }
        }
        if bytes <= MIN_RESERVE_BYTES {
            let layout = Layout::from_size_align(bytes, 8).expect("valid bump layout");
            std::alloc::handle_alloc_error(layout);
        }
        bytes /= 2;
    }
}

fn bump_release(ptr: NonNull<u8>, bytes: usize) {
    #[cfg(target_os = "linux")]
    unsafe {
        let _ = munmap(ptr.as_ptr() as *mut std::ffi::c_void, bytes);
    }
    #[cfg(not(target_os = "linux"))]
    unsafe {
        let layout = Layout::from_size_align(bytes, 8).expect("valid bump layout");
        dealloc(ptr.as_ptr(), layout);
    }
}

/// Give the pages of `[ptr, ptr + bytes)` back to the system; they read as
/// zero when touched again.
fn bump_discard(ptr: *mut u8, bytes: usize) {
    #[cfg(target_os = "linux")]
    unsafe {
        const MADV_DONTNEED: i32 = 4;
        let _ = madvise(ptr as *mut std::ffi::c_void, bytes, MADV_DONTNEED);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (ptr, bytes);
}

/// Monotonic 8-byte-aligned bump allocator for `Copy` / non-`Drop` NbE objects.
///
/// All allocations live in one reserved region that never moves, so
/// pointers derived from [`Bump::ptr`] stay valid until [`Bump::reset`] or
/// drop. Handle `id` names the word at byte `(id - 1) * 8` of the region.
struct Bump {
    /// The region's start minus one word (`None` until the first allocation),
    /// so that `origin + id * 8` is the handle's address.
    region: Option<NonNull<u8>>,
    reserved: usize,
    origin: *mut u8,
    next_id: u64,
    end_id: u64,
    /// One past the highest word touched since the region was last trimmed.
    high_id: u64,
    total_bytes: usize,
}

impl Default for Bump {
    fn default() -> Self {
        Self {
            region: None,
            reserved: 0,
            origin: std::ptr::null_mut(),
            next_id: 1,
            end_id: 1,
            high_id: 1,
            total_bytes: 0,
        }
    }
}

impl Drop for Bump {
    fn drop(&mut self) {
        if let Some(region) = self.region.take() {
            bump_release(region, self.reserved);
        }
    }
}

impl Bump {
    #[inline(always)]
    fn ptr(&self, id: NonZeroU32) -> NonNull<u8> {
        // SAFETY: a live handle names a word inside the region; `origin` is
        // the region's start minus one word, so the sum lands in bounds.
        unsafe { NonNull::new_unchecked(self.origin.wrapping_add((id.get() as usize) << 3)) }
    }

    #[inline]
    fn alloc_raw(&mut self, bytes: usize) -> (NonZeroU32, NonNull<u8>) {
        let aligned = bytes.max(1).checked_add(7).expect("bump size overflow") & !7;
        let id = self.next_id;
        let next = id + (aligned >> 3) as u64;
        if next <= self.end_id {
            self.next_id = next;
            self.total_bytes += aligned;
            pcount(PC::BumpBytes, aligned as u64);
            // SAFETY: allocations occupy at least one word. The exclusive
            // limit guarantees a nonzero u32 and an address inside the region.
            let ptr = self.origin.wrapping_add((id as usize) << 3);
            return unsafe { (NonZeroU32::new_unchecked(id as u32), NonNull::new_unchecked(ptr)) };
        }
        self.alloc_slow(aligned)
    }

    #[cold]
    fn alloc_slow(&mut self, aligned: usize) -> (NonZeroU32, NonNull<u8>) {
        if self.region.is_none() {
            let (region, reserved) = bump_reserve();
            self.region = Some(region);
            self.reserved = reserved;
            self.origin = region.as_ptr().wrapping_sub(8);
            let words = (reserved >> 3) as u64;
            self.end_id = (words + 1).min(u64::from(u32::MAX) + 1);
            return self.alloc_raw(aligned);
        }
        panic!(
            "NbE bump allocation ({aligned} B) exceeds the reserved {} B",
            self.reserved
        );
    }

    #[inline]
    fn alloc_val<T>(&mut self, value: T) -> NonZeroU32 {
        debug_assert!(std::mem::align_of::<T>() <= 8);
        let (id, ptr) = self.alloc_raw(std::mem::size_of::<T>());
        unsafe { ptr.cast::<T>().as_ptr().write(value) };
        id
    }

    /// Reset all allocations in O(1), keeping the first `RETAIN_BYTES`
    /// committed and returning any pages above them.
    fn reset(&mut self) {
        self.high_id = self.high_id.max(self.next_id);
        let keep_id = 1 + (RETAIN_BYTES >> 3) as u64;
        if self.high_id > keep_id {
            let start = self.origin.wrapping_add((keep_id as usize) << 3);
            bump_discard(start, ((self.high_id - keep_id) as usize) << 3);
            self.high_id = keep_id;
        }
        self.next_id = 1;
        self.total_bytes = 0;
        pcount(PC::BumpResets, 1);
    }
}

// ---------------------------------------------------------------------------
// Stack-backed small buffer for temporary argument lists (avoids heap Vecs)

struct SmallBuf<T: Copy, const N: usize> {
    inline: [MaybeUninit<T>; N],
    len: usize,
    heap: Vec<T>,
}

impl<T: Copy, const N: usize> SmallBuf<T, N> {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; N],
            len: 0,
            heap: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, value: T) {
        if self.len < N {
            self.inline[self.len].write(value);
        } else {
            self.push_overflow(value);
        }
        self.len += 1;
    }

    #[cold]
    fn push_overflow(&mut self, value: T) {
        if self.len == N {
            self.heap.reserve(N * 2);
            // SAFETY: the first N pushes initialized every inline element.
            let slice = unsafe { std::slice::from_raw_parts(self.inline.as_ptr().cast::<T>(), N) };
            self.heap.extend_from_slice(slice);
        }
        self.heap.push(value);
    }

    #[inline]
    fn as_slice(&self) -> &[T] {
        if self.len <= N {
            // SAFETY: push initializes the prefix before advancing len.
            unsafe { std::slice::from_raw_parts(self.inline.as_ptr().cast::<T>(), self.len) }
        } else {
            &self.heap
        }
    }
}

// ---------------------------------------------------------------------------
// Environments: cons cells (`mask == 0`) + canonical sparse thinned envs (`mask != 0`)

/// Cells between long skip links in cons environments.
const SKIP: u16 = 16;

#[repr(C)]
struct EnvCons {
    /// Always `0` for cons cells (distinguishes from `EnvSparseHeader`, which has `mask != 0`).
    mask: u64,
    value: VPtr,
    rest: Env,
    jump: Env,
    /// Number of contiguous `EnvCons` cells from this node down to `None` or an `EnvSparse`.
    cons_len: u16,
    /// Strict upper bound on local variable levels reachable from this environment.
    next_lvl: u16,
}

/// Bit 63 of `EnvSparseHeader::mask` distinguishes a wide sparse environment
/// (storing `len` inline `VPtr`s followed by `len` sorted `u16` bvar indices for
/// terms referencing `bvar >= 63`) from a 63-bit bitmask `EnvSparseHeader`.
const ENV_WIDE_BIT: u64 = 1u64 << 63;

#[repr(C)]
struct EnvSparseHeader {
    /// Non-zero bitmask of live de Bruijn indices `0..63` when bit 63 is `0`,
    /// or `ENV_WIDE_BIT | (len as u64)` for a wide sparse environment.
    mask: u64,
    /// Strict upper bound on local variable levels reachable from this environment.
    next_lvl: u16,
    // Followed immediately (after 6 bytes padding, at offset 16) by:
    // - Narrow (`mask & ENV_WIDE_BIT == 0`): `mask.count_ones()` `VPtr`s.
    // - Wide (`mask & ENV_WIDE_BIT != 0`): `len` `VPtr`s, then `len` sorted `u16` indices.
}

const _: () = assert!(std::mem::size_of::<EnvCons>() == 24);
const _: () = assert!(std::mem::align_of::<EnvCons>() == 8);
const _: () = assert!(std::mem::size_of::<EnvSparseHeader>() == 16);
const _: () = assert!(std::mem::align_of::<EnvSparseHeader>() == 8);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
struct EnvPtr(NonZeroU32);

const _: () = assert!(std::mem::size_of::<EnvPtr>() == 4);
const _: () = assert!(std::mem::size_of::<Option<EnvPtr>>() == 4);

impl EnvPtr {
    const DANGLING: Self = Self(NonZeroU32::MIN);

    #[inline(always)]
    fn raw_ptr(self, b: &Bump) -> *const u8 {
        b.ptr(self.0).as_ptr()
    }

    #[inline]
    fn mask(self, b: &Bump) -> u64 {
        // Sound for the lifetime of the current declaration / session.
        unsafe { *(self.raw_ptr(b) as *const u64) }
    }

    #[inline]
    fn as_cons(self, b: &Bump) -> &'static EnvCons {
        debug_assert_eq!(self.mask(b), 0);
        unsafe { &*(self.raw_ptr(b) as *const EnvCons) }
    }

    #[inline]
    fn as_sparse_header(self, b: &Bump) -> &'static EnvSparseHeader {
        debug_assert!(self.mask(b) != 0);
        unsafe { &*(self.raw_ptr(b) as *const EnvSparseHeader) }
    }

    #[inline]
    fn next_lvl(self, b: &Bump) -> u16 {
        if self.mask(b) == 0 {
            self.as_cons(b).next_lvl
        } else {
            self.as_sparse_header(b).next_lvl
        }
    }

    #[inline]
    fn sparse_val(self, b: &Bump, slot: usize) -> VPtr {
        unsafe {
            *(self.raw_ptr(b).add(std::mem::size_of::<EnvSparseHeader>()) as *const VPtr).add(slot)
        }
    }

    #[inline]
    fn wide_len(self, b: &Bump) -> usize {
        (self.mask(b) & !ENV_WIDE_BIT) as usize
    }

    #[inline]
    fn wide_slices(self, b: &Bump) -> (&'static [VPtr], &'static [u16]) {
        let len = self.wide_len(b);
        unsafe {
            let base = self.raw_ptr(b).add(std::mem::size_of::<EnvSparseHeader>());
            let vals = std::slice::from_raw_parts(base as *const VPtr, len);
            let idxs = std::slice::from_raw_parts(
                base.add(len * std::mem::size_of::<VPtr>()) as *const u16,
                len,
            );
            (vals, idxs)
        }
    }

    #[inline]
    fn wide_lookup(self, b: &Bump, index: usize) -> Option<VPtr> {
        let idx_u16 = u16::try_from(index).ok()?;
        let (vals, idxs) = self.wide_slices(b);
        idxs.binary_search(&idx_u16).ok().map(|pos| vals[pos])
    }
}

type Env = Option<EnvPtr>;

#[inline]
fn env_next_lvl(b: &Bump, env: Env) -> u16 {
    env.map_or(0, |ep| ep.next_lvl(b))
}

/// Zero-allocation epoch-cleared hash-consing table for canonical sparse
/// environments: 8-byte slots (`tag = (epoch << 24) | hash24`, `ep: EnvPtr`)
/// so empty checks, hash matching, and single-probe insert stay in one cache
/// line and `Nbe::reset()` clears in O(1).
#[repr(C)]
#[derive(Clone, Copy)]
struct SparseEnvSlot {
    tag: u32,
    ep: EnvPtr,
}

impl SparseEnvSlot {
    const EMPTY: Self = Self {
        tag: 0,
        ep: EnvPtr::DANGLING,
    };
}

const _: () = assert!(std::mem::size_of::<SparseEnvSlot>() == 8);

struct SparseEnvIntern {
    slots: Vec<SparseEnvSlot>,
    len: usize,
    epoch: u8,
}

impl Default for SparseEnvIntern {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }
}

impl SparseEnvIntern {
    #[inline(always)]
    fn hash_key(mask: u64, vals: &[VPtr]) -> u32 {
        const K: u64 = 0x517cc1b727220a95;
        let mut h = mask.wrapping_mul(K);
        for &v in vals {
            h = (h.rotate_left(5) ^ u64::from(v.0.get())).wrapping_mul(K);
        }
        let h = h ^ (h >> 32);
        h as u32
    }

    #[inline]
    fn get_or_insert_with(
        &mut self,
        b: &mut Bump,
        mask: u64,
        vals: &[VPtr],
        make: impl FnOnce(&mut Bump) -> EnvPtr,
    ) -> EnvPtr {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let hash = Self::hash_key(mask, vals);
        let epoch_u32 = u32::from(self.epoch);
        let tag = (epoch_u32 << 24) | (hash & 0x00FF_FFFF);
        let bitmask = self.slots.len() - 1;
        let mut idx = (hash as usize) & bitmask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            if (slot.tag >> 24) != epoch_u32 {
                let ep = make(b);
                unsafe {
                    *self.slots.get_unchecked_mut(idx) = SparseEnvSlot { tag, ep };
                }
                self.len += 1;
                return ep;
            }
            if slot.tag == tag {
                let raw = slot.ep.raw_ptr(b);
                let stored_mask = unsafe { *(raw as *const u64) };
                if stored_mask == mask {
                    let stored_vals = unsafe {
                        std::slice::from_raw_parts(
                            raw.add(std::mem::size_of::<EnvSparseHeader>()) as *const VPtr,
                            vals.len(),
                        )
                    };
                    if stored_vals == vals {
                        return slot.ep;
                    }
                }
            }
            idx = (idx + 1) & bitmask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            256
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![SparseEnvSlot::EMPTY; new_cap];
        let bitmask = new_cap - 1;
        let epoch_u32 = u32::from(self.epoch);
        for &slot in &self.slots {
            if (slot.tag >> 24) == epoch_u32 {
                let mut idx = (slot.tag as usize) & bitmask;
                while (new_slots[idx].tag >> 24) == epoch_u32 {
                    idx = (idx + 1) & bitmask;
                }
                new_slots[idx] = slot;
            }
        }
        self.slots = new_slots;
    }

    fn clear_or_shrink(&mut self, retain: usize) {
        self.len = 0;
        if self.slots.len() > retain {
            self.slots = Vec::new();
            self.epoch = 1;
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            self.slots.fill(SparseEnvSlot::EMPTY);
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }
}

/// Epoch-cleared hash-consing table for wide sparse environments (`bvar >= 63`).
struct WideSparseEnvIntern {
    slots: Vec<SparseEnvSlot>,
    len: usize,
    epoch: u8,
}

impl Default for WideSparseEnvIntern {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }
}

impl WideSparseEnvIntern {
    #[inline(always)]
    fn hash_key(idxs: &[u16], vals: &[VPtr]) -> u32 {
        const K: u64 = 0x517cc1b727220a95;
        let mut h = (idxs.len() as u64).wrapping_mul(K);
        for (&idx, &v) in idxs.iter().zip(vals.iter()) {
            let pair = (u64::from(idx) << 32) | u64::from(v.0.get());
            h = (h.rotate_left(5) ^ pair).wrapping_mul(K);
        }
        (h ^ (h >> 32)) as u32
    }

    fn get_or_insert_with(
        &mut self,
        b: &mut Bump,
        idxs: &[u16],
        vals: &[VPtr],
        make: impl FnOnce(&mut Bump) -> EnvPtr,
    ) -> EnvPtr {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let hash = Self::hash_key(idxs, vals);
        let epoch_u32 = u32::from(self.epoch);
        let tag = (epoch_u32 << 24) | (hash & 0x00FF_FFFF);
        let bitmask = self.slots.len() - 1;
        let mut idx = (hash as usize) & bitmask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            if (slot.tag >> 24) != epoch_u32 {
                let ep = make(b);
                unsafe {
                    *self.slots.get_unchecked_mut(idx) = SparseEnvSlot { tag, ep };
                }
                self.len += 1;
                return ep;
            }
            if slot.tag == tag {
                let (s_vals, s_idxs) = slot.ep.wide_slices(b);
                if s_idxs == idxs && s_vals == vals {
                    return slot.ep;
                }
            }
            idx = (idx + 1) & bitmask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            128
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![SparseEnvSlot::EMPTY; new_cap];
        let bitmask = new_cap - 1;
        let epoch_u32 = u32::from(self.epoch);
        for &slot in &self.slots {
            if (slot.tag >> 24) == epoch_u32 {
                let mut idx = (slot.tag as usize) & bitmask;
                while (new_slots[idx].tag >> 24) == epoch_u32 {
                    idx = (idx + 1) & bitmask;
                }
                new_slots[idx] = slot;
            }
        }
        self.slots = new_slots;
    }

    fn clear_or_shrink(&mut self) {
        self.len = 0;
        if self.slots.len() > 16_384 {
            self.slots = Vec::new();
            self.epoch = 1;
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            self.slots.fill(SparseEnvSlot::EMPTY);
        }
    }
}

/// Flat, epoch-cleared open-addressed table for `(ExprId, sub, Env) -> VPtr`.
/// Packed to 16 bytes (4 slots per 64-byte cache line, zero straddling):
/// `term_env = (term << 32) | env`, `epoch_sub = epoch | (sub << 16)`.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct OpenValSlot {
    term_env: u64,
    epoch_sub: u32,
    val: VPtr,
}

const _: () = assert!(std::mem::size_of::<OpenValSlot>() == 16);

impl OpenValSlot {
    const EMPTY: Self = Self {
        term_env: 0,
        epoch_sub: 0,
        val: VPtr(NonZeroU32::MIN),
    };
}

struct OpenValTable {
    slots: Vec<OpenValSlot>,
    len: usize,
    epoch: u16,
}

impl Default for OpenValTable {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }
}

impl OpenValTable {
    #[inline(always)]
    fn pack_te(term: ExprId, env: Env) -> u64 {
        (u64::from(term.raw()) << 32) | u64::from(env.map_or(0, |ep| ep.0.get()))
    }

    #[inline(always)]
    fn hash_te(term_env: u64, sub: u16) -> usize {
        const K1: u64 = 0x517cc1b727220a95;
        const K2: u64 = 0x9e3779b97f4a7c15;
        let h = term_env.wrapping_mul(K1) ^ u64::from(sub).wrapping_mul(K2);
        (h ^ (h >> 32)) as usize
    }

    #[inline]
    fn get(&self, term: ExprId, sub: u32, env: Env) -> Option<VPtr> {
        let cap = self.slots.len();
        if cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let te = Self::pack_te(term, env);
        let s = sub as u16;
        let epoch = self.epoch;
        let want_es = u32::from(epoch) | (u32::from(s) << 16);
        let mut idx = Self::hash_te(te, s) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            if (slot.epoch_sub as u16) != epoch {
                return None;
            }
            if slot.term_env == te && slot.epoch_sub == want_es {
                return Some(slot.val);
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, term: ExprId, sub: u32, env: Env, val: VPtr) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let te = Self::pack_te(term, env);
        let s = sub as u16;
        let epoch = self.epoch;
        let want_es = u32::from(epoch) | (u32::from(s) << 16);
        let mut idx = Self::hash_te(te, s) & mask;
        loop {
            let slot = unsafe { self.slots.get_unchecked_mut(idx) };
            if (slot.epoch_sub as u16) != epoch {
                *slot = OpenValSlot {
                    term_env: te,
                    epoch_sub: want_es,
                    val,
                };
                self.len += 1;
                return;
            }
            if slot.term_env == te && slot.epoch_sub == want_es {
                slot.val = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Single-probe lookup-or-insert for `v_delay`: avoids hashing and probing
    /// twice on the common miss path.
    #[inline]
    fn get_or_insert_with(
        &mut self,
        term: ExprId,
        sub: u32,
        env: Env,
        make: impl FnOnce() -> VPtr,
    ) -> (VPtr, bool) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let te = Self::pack_te(term, env);
        let s = sub as u16;
        let epoch = self.epoch;
        let want_es = u32::from(epoch) | (u32::from(s) << 16);
        let mut idx = Self::hash_te(te, s) & mask;
        loop {
            let slot = unsafe { self.slots.get_unchecked_mut(idx) };
            if (slot.epoch_sub as u16) != epoch {
                let val = make();
                *slot = OpenValSlot {
                    term_env: te,
                    epoch_sub: want_es,
                    val,
                };
                self.len += 1;
                return (val, false);
            }
            if slot.term_env == te && slot.epoch_sub == want_es {
                return (slot.val, true);
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            1024
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![OpenValSlot::EMPTY; new_cap];
        let mask = new_cap - 1;
        let epoch = self.epoch;
        for &slot in &self.slots {
            if (slot.epoch_sub as u16) == epoch {
                let s = (slot.epoch_sub >> 16) as u16;
                let mut idx = Self::hash_te(slot.term_env, s) & mask;
                while (new_slots[idx].epoch_sub as u16) == epoch {
                    idx = (idx + 1) & mask;
                }
                new_slots[idx] = slot;
            }
        }
        self.slots = new_slots;
    }

    fn clear_or_shrink(&mut self, retain: usize) {
        self.len = 0;
        if self.slots.len() > retain {
            self.slots = Vec::new();
            self.epoch = 1;
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            for slot in &mut self.slots {
                slot.epoch_sub = 0;
            }
        }
    }
}

/// Flat, epoch-cleared open-addressed table for `(ExprId, sub, Env) -> (VPtr, checked_epoch)`.
/// Packed to 16 bytes (4 slots per 64-byte cache line):
/// `term_env = (term << 32) | env`,
/// `meta = epoch (bits 0..8) | (sub << 8) (bits 8..22) | (checked_decl << 22) (bits 22..32)`.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct OpenTySlot {
    term_env: u64,
    ty: VPtr,
    meta: u32,
}

const _: () = assert!(std::mem::size_of::<OpenTySlot>() == 16);

impl OpenTySlot {
    const EMPTY: Self = Self {
        term_env: 0,
        ty: VPtr(NonZeroU32::MIN),
        meta: 0,
    };
}

struct OpenTyTable {
    slots: Vec<OpenTySlot>,
    len: usize,
    epoch: u8,
}

impl Default for OpenTyTable {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            epoch: 1,
        }
    }
}

impl OpenTyTable {
    const EPOCH_MASK: u32 = 0xFF;
    const EPOCH_SUB_MASK: u32 = 0x003F_FFFF;

    #[inline]
    fn get(&self, term: ExprId, sub: u32, env: Env) -> Option<(VPtr, u32)> {
        let cap = self.slots.len();
        if cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let te = OpenValTable::pack_te(term, env);
        let epoch_u32 = u32::from(self.epoch);
        let want_tag = epoch_u32 | ((sub & 0x3FFF) << 8);
        let mut idx = OpenValTable::hash_te(te, sub as u16) & mask;
        loop {
            let slot = unsafe { *self.slots.get_unchecked(idx) };
            if (slot.meta & Self::EPOCH_MASK) != epoch_u32 {
                return None;
            }
            if slot.term_env == te && (slot.meta & Self::EPOCH_SUB_MASK) == want_tag {
                return Some((slot.ty, slot.meta >> 22));
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, term: ExprId, sub: u32, env: Env, ty: VPtr, checked_epoch: u32) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let te = OpenValTable::pack_te(term, env);
        let epoch_u32 = u32::from(self.epoch);
        let want_tag = epoch_u32 | ((sub & 0x3FFF) << 8);
        let meta = want_tag | (checked_epoch << 22);
        let mut idx = OpenValTable::hash_te(te, sub as u16) & mask;
        loop {
            let slot = unsafe { self.slots.get_unchecked_mut(idx) };
            if (slot.meta & Self::EPOCH_MASK) != epoch_u32 {
                *slot = OpenTySlot {
                    term_env: te,
                    ty,
                    meta,
                };
                self.len += 1;
                return;
            }
            if slot.term_env == te && (slot.meta & Self::EPOCH_SUB_MASK) == want_tag {
                slot.ty = ty;
                slot.meta = meta;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            512
        } else {
            self.slots.len() * 2
        };
        let mut new_slots = vec![OpenTySlot::EMPTY; new_cap];
        let mask = new_cap - 1;
        let epoch_u32 = u32::from(self.epoch);
        for &slot in &self.slots {
            if (slot.meta & Self::EPOCH_MASK) == epoch_u32 {
                let sub = ((slot.meta >> 8) & 0x3FFF) as u16;
                let mut idx = OpenValTable::hash_te(slot.term_env, sub) & mask;
                while (new_slots[idx].meta & Self::EPOCH_MASK) == epoch_u32 {
                    idx = (idx + 1) & mask;
                }
                new_slots[idx] = slot;
            }
        }
        self.slots = new_slots;
    }

    fn clear_or_shrink(&mut self, retain: usize) {
        self.len = 0;
        if self.slots.len() > retain {
            self.slots = Vec::new();
            self.epoch = 1;
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            for slot in &mut self.slots {
                slot.meta = 0;
            }
        }
    }
}

/// Maximum arena size for enabling dense O(1) per-`ExprId` open-term caches
/// Cap the two arrays at ~640 KiB per worker. Above this size, clearing
/// both arrays at every session reset costs more than sparse lookup on
/// workloads where each declaration touches only a fraction of the arena.
const MAX_DENSE_EXPRS: usize = 32_768;

#[derive(Clone, Copy)]
struct DenseValSlot {
    env: Env,
    val: Option<VPtr>,
}

impl DenseValSlot {
    const EMPTY: Self = Self {
        env: None,
        val: None,
    };
}

#[derive(Clone, Copy)]
struct DenseTySlot {
    checked_epoch: u32,
    env: Env,
    ty: Option<VPtr>,
}

impl DenseTySlot {
    const EMPTY: Self = Self {
        checked_epoch: 0,
        env: None,
        ty: None,
    };
}

// ---------------------------------------------------------------------------
// Values: compact tagged bump-allocated structs with inline memos & spines

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ValTag {
    Sort = 0,
    NatSmall = 1,
    NatBig = 2,
    Str = 3,
    Lam = 4,
    Pi = 5,
    Thunk = 6,
    NeuLocal = 7,
    NeuConst = 8,
    NeuProj = 9,
}

/// A compact 32-bit handle to an 8-byte-aligned value node inside `Nbe::bump`.
///
/// The first byte at the pointed address is always `ValTag`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub(super) struct VPtr(NonZeroU32);

const _: () = assert!(std::mem::size_of::<VPtr>() == 4);
const _: () = assert!(std::mem::size_of::<Option<VPtr>>() == 4);

const TYPED_BIT: u32 = 1 << 31;

/// A closure: a term under one binder, with the environment pointer for its
/// other loose bound variables and a universe substitution. A typed closure
/// stands for the type of its body (the codomain of a lambda's type).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Clo {
    env: Env,
    body: ExprId,
    sub_typed: u32,
}

impl Clo {
    #[inline]
    fn new(env: Env, body: ExprId, sub: u32, typed: bool) -> Self {
        debug_assert!(sub & TYPED_BIT == 0);
        Self {
            env,
            body,
            sub_typed: if typed { sub | TYPED_BIT } else { sub },
        }
    }

    #[inline]
    fn sub(self) -> u32 {
        self.sub_typed & !TYPED_BIT
    }

    #[inline]
    fn typed(self) -> bool {
        (self.sub_typed & TYPED_BIT) != 0
    }
}

#[repr(C)]
struct SortVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    univ: Univ,
}

#[repr(C)]
struct NatSmallVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    n: u64,
}

#[repr(C)]
struct NatBigVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    id: NatId,
}

#[repr(C)]
struct StrVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    term: ExprId,
}

#[repr(C)]
struct BinderVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    sub_typed: u32,
    body: ExprId,
    domain: VPtr,
    env: Env,
    ty: Cell<Option<VPtr>>,
}

#[repr(C)]
struct ThunkVal {
    tag: ValTag,
    /// `0` = `env` is already thinned; `1` = unthinned proof thunk (thin lazily on force).
    unthinned: u8,
    next_lvl: u16,
    sub: u32,
    term: ExprId,
    env: Env,
    force: Cell<Option<VPtr>>,
    ty: Cell<Option<VPtr>>,
}

#[repr(C)]
struct NeuLocalVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    len: u32,
    local: u32,
    ty: Cell<Option<VPtr>>,
    // Followed immediately by `len` `VPtr` arguments.
}

#[repr(C)]
struct NeuConstVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    len: u32,
    name: Name,
    levels: Levels,
    core: Cell<Option<VPtr>>,
    // One delta step, distinct from both core reduction and full WHNF.
    unfolded: Cell<Option<VPtr>>,
    whnf: Cell<Option<VPtr>>,
    ty: Cell<Option<VPtr>>,
    // Followed immediately by `len` `VPtr` arguments.
}

#[repr(C)]
struct NeuProjVal {
    tag: ValTag,
    _pad: u8,
    next_lvl: u16,
    len: u32,
    name: Name,
    index: u32,
    structure: VPtr,
    core: Cell<Option<VPtr>>,
    whnf: Cell<Option<VPtr>>,
    ty: Cell<Option<VPtr>>,
    // Followed immediately by `len` `VPtr` arguments.
}

// Trailing `[VPtr]` slices require header sizes to be multiples of 4.
const _: () = assert!(std::mem::size_of::<SortVal>() == 8);
const _: () = assert!(std::mem::size_of::<NatSmallVal>() == 16);
const _: () = assert!(std::mem::size_of::<NatBigVal>() == 8);
const _: () = assert!(std::mem::size_of::<StrVal>() == 8);
const _: () = assert!(std::mem::size_of::<BinderVal>() == 24);
const _: () = assert!(std::mem::size_of::<ThunkVal>() == 24);
const _: () = assert!(std::mem::size_of::<NeuLocalVal>() == 16);
const _: () = assert!(std::mem::size_of::<NeuConstVal>() == 32);
const _: () = assert!(std::mem::size_of::<NeuProjVal>() == 32);

#[derive(Clone, Copy)]
enum Head {
    Local(u32),
    Const(Name, Levels),
    Proj(Name, u32, VPtr),
}

impl VPtr {
    #[inline(always)]
    fn raw_ptr(self, b: &Bump) -> *const u8 {
        b.ptr(self.0).as_ptr()
    }

    #[inline]
    fn tag(self, b: &Bump) -> ValTag {
        unsafe { *(self.raw_ptr(b) as *const ValTag) }
    }

    /// Strict upper bound on local variable levels reachable from this value.
    #[inline]
    fn next_lvl(self, b: &Bump) -> u16 {
        unsafe { *(self.raw_ptr(b).add(2) as *const u16) }
    }

    #[inline]
    fn as_sort(self, b: &Bump) -> &'static SortVal {
        debug_assert_eq!(self.tag(b), ValTag::Sort);
        unsafe { &*(self.raw_ptr(b) as *const SortVal) }
    }

    #[inline]
    fn as_nat_small(self, b: &Bump) -> &'static NatSmallVal {
        debug_assert_eq!(self.tag(b), ValTag::NatSmall);
        unsafe { &*(self.raw_ptr(b) as *const NatSmallVal) }
    }

    #[inline]
    fn as_nat_big(self, b: &Bump) -> &'static NatBigVal {
        debug_assert_eq!(self.tag(b), ValTag::NatBig);
        unsafe { &*(self.raw_ptr(b) as *const NatBigVal) }
    }

    #[inline]
    fn as_str(self, b: &Bump) -> &'static StrVal {
        debug_assert_eq!(self.tag(b), ValTag::Str);
        unsafe { &*(self.raw_ptr(b) as *const StrVal) }
    }

    #[inline]
    fn as_binder(self, b: &Bump) -> &'static BinderVal {
        debug_assert!(matches!(self.tag(b), ValTag::Lam | ValTag::Pi));
        unsafe { &*(self.raw_ptr(b) as *const BinderVal) }
    }

    #[inline]
    fn as_thunk(self, b: &Bump) -> &'static ThunkVal {
        debug_assert_eq!(self.tag(b), ValTag::Thunk);
        unsafe { &*(self.raw_ptr(b) as *const ThunkVal) }
    }

    #[inline]
    fn as_neu_local(self, b: &Bump) -> &'static NeuLocalVal {
        debug_assert_eq!(self.tag(b), ValTag::NeuLocal);
        unsafe { &*(self.raw_ptr(b) as *const NeuLocalVal) }
    }

    #[inline]
    fn as_neu_const(self, b: &Bump) -> &'static NeuConstVal {
        debug_assert_eq!(self.tag(b), ValTag::NeuConst);
        unsafe { &*(self.raw_ptr(b) as *const NeuConstVal) }
    }

    #[inline]
    fn as_neu_proj(self, b: &Bump) -> &'static NeuProjVal {
        debug_assert_eq!(self.tag(b), ValTag::NeuProj);
        unsafe { &*(self.raw_ptr(b) as *const NeuProjVal) }
    }

    #[inline]
    fn neu_parts(self, b: &Bump) -> Option<(Head, *const VPtr, usize)> {
        let p = self.raw_ptr(b);
        match unsafe { *(p as *const ValTag) } {
            ValTag::NeuLocal => {
                let n = unsafe { &*(p as *const NeuLocalVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuLocalVal>()) as *const VPtr };
                Some((Head::Local(n.local), args, n.len as usize))
            }
            ValTag::NeuConst => {
                let n = unsafe { &*(p as *const NeuConstVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuConstVal>()) as *const VPtr };
                Some((Head::Const(n.name, n.levels), args, n.len as usize))
            }
            ValTag::NeuProj => {
                let n = unsafe { &*(p as *const NeuProjVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuProjVal>()) as *const VPtr };
                Some((Head::Proj(n.name, n.index, n.structure), args, n.len as usize))
            }
            _ => None,
        }
    }

    #[inline]
    fn neu_args_ptr_len(self, b: &Bump) -> (*const VPtr, usize) {
        let p = self.raw_ptr(b);
        match unsafe { *(p as *const ValTag) } {
            ValTag::NeuLocal => {
                let n = unsafe { &*(p as *const NeuLocalVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuLocalVal>()) as *const VPtr };
                (args, n.len as usize)
            }
            ValTag::NeuConst => {
                let n = unsafe { &*(p as *const NeuConstVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuConstVal>()) as *const VPtr };
                (args, n.len as usize)
            }
            ValTag::NeuProj => {
                let n = unsafe { &*(p as *const NeuProjVal) };
                let args = unsafe { p.add(std::mem::size_of::<NeuProjVal>()) as *const VPtr };
                (args, n.len as usize)
            }
            _ => unreachable!("neu_args_ptr_len called on non-neutral"),
        }
    }

    #[inline]
    fn neu_arg(self, b: &Bump, idx: usize) -> VPtr {
        let (ptr, len) = self.neu_args_ptr_len(b);
        debug_assert!(idx < len);
        unsafe { *ptr.add(idx) }
    }

    #[inline]
    fn ty_cell(self, b: &Bump) -> Option<&'static Cell<Option<VPtr>>> {
        let p = self.raw_ptr(b);
        match unsafe { *(p as *const ValTag) } {
            ValTag::Lam | ValTag::Pi => Some(unsafe { &(*(p as *const BinderVal)).ty }),
            ValTag::Thunk => Some(unsafe { &(*(p as *const ThunkVal)).ty }),
            ValTag::NeuLocal => Some(unsafe { &(*(p as *const NeuLocalVal)).ty }),
            ValTag::NeuConst => Some(unsafe { &(*(p as *const NeuConstVal)).ty }),
            ValTag::NeuProj => Some(unsafe { &(*(p as *const NeuProjVal)).ty }),
            ValTag::Sort | ValTag::NatSmall | ValTag::NatBig | ValTag::Str => None,
        }
    }

    #[inline]
    fn core_cell(self, b: &Bump) -> Option<&'static Cell<Option<VPtr>>> {
        let p = self.raw_ptr(b);
        match unsafe { *(p as *const ValTag) } {
            ValTag::NeuConst => Some(unsafe { &(*(p as *const NeuConstVal)).core }),
            ValTag::NeuProj => Some(unsafe { &(*(p as *const NeuProjVal)).core }),
            _ => None,
        }
    }

    #[inline]
    fn whnf_cell(self, b: &Bump) -> Option<&'static Cell<Option<VPtr>>> {
        let p = self.raw_ptr(b);
        match unsafe { *(p as *const ValTag) } {
            ValTag::NeuConst => Some(unsafe { &(*(p as *const NeuConstVal)).whnf }),
            ValTag::NeuProj => Some(unsafe { &(*(p as *const NeuProjVal)).whnf }),
            _ => None,
        }
    }

    #[inline]
    fn binder_clo(self, b: &Bump) -> (VPtr, Clo) {
        let bi = self.as_binder(b);
        (
            bi.domain,
            Clo {
                env: bi.env,
                body: bi.body,
                sub_typed: bi.sub_typed,
            },
        )
    }
}

// ---------------------------------------------------------------------------
// Compact direct-mapped Lossy cache (no Option discriminant overhead)

struct LossySlot<K: Copy, V: Copy> {
    epoch: u32,
    key: MaybeUninit<K>,
    val: MaybeUninit<V>,
}

/// A fixed-size direct-mapped cache that forgets on collision: `2^BITS` slots,
/// each holding one key with its value, valid for the current epoch.
struct Lossy<K: Copy, V: Copy, const BITS: u32> {
    slots: Vec<LossySlot<K, V>>,
    epoch: u32,
}

impl<K: Copy, V: Copy, const BITS: u32> Default for Lossy<K, V, BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<K: Copy + Eq + std::hash::Hash, V: Copy, const BITS: u32> Lossy<K, V, BITS> {
    #[inline]
    fn index(key: &K) -> usize {
        use std::hash::{BuildHasher, Hasher};
        let mut hasher = crate::hash::FxBuild::default().build_hasher();
        key.hash(&mut hasher);
        (hasher.finish().wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, key: &K) -> Option<V> {
        let slot = self.slots.get(Self::index(key))?;
        if slot.epoch == self.epoch {
            // Safety: `epoch == self.epoch != 0` guarantees `key` and `val` are initialized.
            let stored_key = unsafe { slot.key.assume_init() };
            if stored_key == *key {
                return Some(unsafe { slot.val.assume_init() });
            }
        }
        None
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) {
        if self.slots.is_empty() {
            let cap = 1usize << BITS;
            self.slots.reserve_exact(cap);
            for _ in 0..cap {
                self.slots.push(LossySlot {
                    epoch: 0,
                    key: MaybeUninit::uninit(),
                    val: MaybeUninit::uninit(),
                });
            }
        }
        let index = Self::index(&key);
        let slot = &mut self.slots[index];
        slot.epoch = self.epoch;
        slot.key.write(key);
        slot.val.write(value);
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            for slot in &mut self.slots {
                slot.epoch = 0;
            }
            self.epoch = 1;
        }
    }
}

/// 4-way set-associative conversion cache: each set occupies exactly one
/// 64-byte cache line (`keys: [u64; 4]`, `vals: [u32; 4]` packing
/// `(epoch << 1) | result`, plus a round-robin victim cursor).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct ConvSet {
    keys: [u64; 4],
    vals: [u32; 4],
    rr: u32,
    _pad: [u32; 3],
}

const _: () = assert!(std::mem::size_of::<ConvSet>() == 64);

impl ConvSet {
    const EMPTY: Self = Self {
        keys: [0; 4],
        vals: [0; 4],
        rr: 0,
        _pad: [0; 3],
    };
}

struct ConvCache<const SET_BITS: u32> {
    sets: Vec<ConvSet>,
    epoch: u32,
}

impl<const SET_BITS: u32> Default for ConvCache<SET_BITS> {
    fn default() -> Self {
        Self {
            sets: Vec::new(),
            epoch: 1,
        }
    }
}

impl<const SET_BITS: u32> ConvCache<SET_BITS> {
    #[inline(always)]
    fn pack_key(a: VPtr, b: VPtr) -> u64 {
        let (x, y) = (a.0.get(), b.0.get());
        if x <= y {
            (u64::from(x) << 32) | u64::from(y)
        } else {
            (u64::from(y) << 32) | u64::from(x)
        }
    }

    #[inline(always)]
    fn set_index(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - SET_BITS)) as usize
    }

    #[inline]
    fn get(&self, a: VPtr, b: VPtr) -> Option<bool> {
        if self.sets.is_empty() {
            return None;
        }
        let key = Self::pack_key(a, b);
        let set = unsafe { self.sets.get_unchecked(Self::set_index(key)) };
        let epoch_prefix = self.epoch << 1;
        for w in 0..4 {
            if set.keys[w] == key && (set.vals[w] & !1) == epoch_prefix {
                return Some((set.vals[w] & 1) != 0);
            }
        }
        None
    }

    #[inline]
    fn insert(&mut self, a: VPtr, b: VPtr, result: bool) {
        if self.sets.is_empty() {
            self.sets = vec![ConvSet::EMPTY; 1usize << SET_BITS];
        }
        let key = Self::pack_key(a, b);
        let set = unsafe { self.sets.get_unchecked_mut(Self::set_index(key)) };
        let epoch_prefix = self.epoch << 1;
        let val = epoch_prefix | u32::from(result);
        let mut empty_way: Option<usize> = None;
        for w in 0..4 {
            let v = set.vals[w];
            if (v & !1) != epoch_prefix {
                if empty_way.is_none() {
                    empty_way = Some(w);
                }
            } else if set.keys[w] == key {
                set.vals[w] = val;
                return;
            }
        }
        let way = match empty_way {
            Some(w) => w,
            None => {
                let w = (set.rr & 3) as usize;
                set.rr = set.rr.wrapping_add(1);
                w
            }
        };
        set.keys[way] = key;
        set.vals[way] = val;
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch >= (1 << 31) {
            for set in &mut self.sets {
                set.vals = [0; 4];
            }
            self.epoch = 1;
        }
    }
}

/// Compact 12-byte direct-mapped cache for 1-variable sparse environments
/// `(1 << k, val) -> EnvPtr` (saves 62.5% L3 footprint over `Lossy<(u64, VPtr), EnvPtr>`).
#[repr(C)]
#[derive(Clone, Copy)]
struct SingleVarSlot {
    val: VPtr,
    ep: EnvPtr,
    epoch_k: u32,
}

const _: () = assert!(std::mem::size_of::<SingleVarSlot>() == 12);

impl SingleVarSlot {
    const EMPTY: Self = Self {
        val: VPtr(NonZeroU32::MIN),
        ep: EnvPtr::DANGLING,
        epoch_k: 0,
    };
}

struct SingleVarCache<const BITS: u32> {
    slots: Vec<SingleVarSlot>,
    epoch: u32,
}

impl<const BITS: u32> Default for SingleVarCache<BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<const BITS: u32> SingleVarCache<BITS> {
    #[inline(always)]
    fn index(k: u32, val: VPtr) -> usize {
        let h = (u64::from(val.0.get()) << 6) | u64::from(k);
        (h.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, mask: u64, val: VPtr) -> Option<EnvPtr> {
        if self.slots.is_empty() {
            return None;
        }
        let k = mask.trailing_zeros();
        let want = (self.epoch << 6) | k;
        let slot = unsafe { *self.slots.get_unchecked(Self::index(k, val)) };
        (slot.epoch_k == want && slot.val == val).then_some(slot.ep)
    }

    #[inline]
    fn insert(&mut self, mask: u64, val: VPtr, ep: EnvPtr) {
        if self.slots.is_empty() {
            self.slots = vec![SingleVarSlot::EMPTY; 1usize << BITS];
        }
        let k = mask.trailing_zeros();
        let idx = Self::index(k, val);
        unsafe {
            *self.slots.get_unchecked_mut(idx) = SingleVarSlot {
                val,
                ep,
                epoch_k: (self.epoch << 6) | k,
            };
        }
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch >= (1 << 26) {
            self.slots.fill(SingleVarSlot::EMPTY);
            self.epoch = 1;
        }
    }
}

/// Compact 16-byte direct-mapped cache for 2-variable sparse environments
/// `((1 << k0) | (1 << k1), v0, v1) -> EnvPtr` (50% smaller than `Lossy`).
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct PairVarSlot {
    v0: VPtr,
    v1: VPtr,
    ep: EnvPtr,
    epoch_kk: u32,
}

const _: () = assert!(std::mem::size_of::<PairVarSlot>() == 16);

impl PairVarSlot {
    const EMPTY: Self = Self {
        v0: VPtr(NonZeroU32::MIN),
        v1: VPtr(NonZeroU32::MIN),
        ep: EnvPtr::DANGLING,
        epoch_kk: 0,
    };
}

struct PairVarCache<const BITS: u32> {
    slots: Vec<PairVarSlot>,
    epoch: u32,
}

impl<const BITS: u32> Default for PairVarCache<BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<const BITS: u32> PairVarCache<BITS> {
    #[inline(always)]
    fn pack_kk(mask: u64) -> u32 {
        let k0 = mask.trailing_zeros();
        let k1 = (mask & (mask - 1)).trailing_zeros();
        (k1 << 6) | k0
    }

    #[inline(always)]
    fn index(kk: u32, v0: VPtr, v1: VPtr) -> usize {
        let pair = (u64::from(v0.0.get()) << 32) | u64::from(v1.0.get());
        let h = pair.wrapping_mul(0x517cc1b727220a95)
            ^ u64::from(kk).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (h >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, mask: u64, v0: VPtr, v1: VPtr) -> Option<EnvPtr> {
        if self.slots.is_empty() {
            return None;
        }
        let kk = Self::pack_kk(mask);
        let want = (self.epoch << 12) | kk;
        let slot = unsafe { *self.slots.get_unchecked(Self::index(kk, v0, v1)) };
        (slot.epoch_kk == want && slot.v0 == v0 && slot.v1 == v1).then_some(slot.ep)
    }

    #[inline]
    fn insert(&mut self, mask: u64, v0: VPtr, v1: VPtr, ep: EnvPtr) {
        if self.slots.is_empty() {
            self.slots = vec![PairVarSlot::EMPTY; 1usize << BITS];
        }
        let kk = Self::pack_kk(mask);
        let idx = Self::index(kk, v0, v1);
        unsafe {
            *self.slots.get_unchecked_mut(idx) = PairVarSlot {
                v0,
                v1,
                ep,
                epoch_kk: (self.epoch << 12) | kk,
            };
        }
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch >= (1 << 20) {
            self.slots.fill(PairVarSlot::EMPTY);
            self.epoch = 1;
        }
    }
}

/// Compact 16-byte direct-mapped cache for `v_thin_env`: `(ep, mask32) -> out`
/// (50% smaller than `Lossy<(EnvPtr, u64), Env>`, zero `FxHasher` overhead).
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct ThinSlot {
    ep: EnvPtr,
    mask: u32,
    out: Env,
    epoch: u32,
}

const _: () = assert!(std::mem::size_of::<ThinSlot>() == 16);

impl ThinSlot {
    const EMPTY: Self = Self {
        ep: EnvPtr::DANGLING,
        mask: 0,
        out: None,
        epoch: 0,
    };
}

struct ThinCache<const BITS: u32> {
    slots: Vec<ThinSlot>,
    epoch: u32,
}

impl<const BITS: u32> Default for ThinCache<BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<const BITS: u32> ThinCache<BITS> {
    #[inline(always)]
    fn index(ep: EnvPtr, mask: u32) -> usize {
        let key = (u64::from(ep.0.get()) << 32) | u64::from(mask);
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, ep: EnvPtr, mask: u32) -> Option<Env> {
        if self.slots.is_empty() {
            return None;
        }
        let slot = unsafe { *self.slots.get_unchecked(Self::index(ep, mask)) };
        (slot.epoch == self.epoch && slot.ep == ep && slot.mask == mask).then_some(slot.out)
    }

    #[inline]
    fn insert(&mut self, ep: EnvPtr, mask: u32, out: Env) {
        if self.slots.is_empty() {
            self.slots = vec![ThinSlot::EMPTY; 1usize << BITS];
        }
        let idx = Self::index(ep, mask);
        unsafe {
            *self.slots.get_unchecked_mut(idx) = ThinSlot {
                ep,
                mask,
                out,
                epoch: self.epoch,
            };
        }
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill(ThinSlot::EMPTY);
            self.epoch = 1;
        }
    }
}

/// Compact 16-byte direct-mapped cache for closed checked terms across
/// declarations in a session: `term -> (ty, scope)`. `scope == Params::EMPTY`
/// means the term has no universe parameters and is valid under every
/// declaration's universe scope; otherwise it is valid whenever `scope` is
/// included in the current declaration's universe parameters.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct CheckedTySlot {
    term: u32,
    ty: VPtr,
    scope: Params,
    epoch: u32,
}

const _: () = assert!(std::mem::size_of::<CheckedTySlot>() == 16);

impl CheckedTySlot {
    const EMPTY: Self = Self {
        term: 0,
        ty: VPtr(NonZeroU32::MIN),
        scope: Params::EMPTY,
        epoch: 0,
    };
}

struct CheckedTyCache<const BITS: u32> {
    slots: Vec<CheckedTySlot>,
    epoch: u32,
}

impl<const BITS: u32> Default for CheckedTyCache<BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }
}

impl<const BITS: u32> CheckedTyCache<BITS> {
    #[inline(always)]
    fn index(term: u32) -> usize {
        (u64::from(term).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, term: ExprId) -> Option<(VPtr, Params)> {
        if self.slots.is_empty() {
            return None;
        }
        let raw = term.raw();
        let slot = unsafe { *self.slots.get_unchecked(Self::index(raw)) };
        (slot.epoch == self.epoch && slot.term == raw).then_some((slot.ty, slot.scope))
    }

    #[inline]
    fn insert(&mut self, term: ExprId, ty: VPtr, scope: Params) {
        if self.slots.is_empty() {
            self.slots = vec![CheckedTySlot::EMPTY; 1usize << BITS];
        }
        let raw = term.raw();
        let idx = Self::index(raw);
        unsafe {
            *self.slots.get_unchecked_mut(idx) = CheckedTySlot {
                term: raw,
                ty,
                scope,
                epoch: self.epoch,
            };
        }
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill(CheckedTySlot::EMPTY);
            self.epoch = 1;
        }
    }
}

/// Lazily cached interned `Name` handles for well-known kernel constants so
/// hot paths avoid thread-local `Name::new(...)` lookups and string compares.
#[derive(Default)]
struct KnownNames {
    nat: Cell<Option<Name>>,
    nat_zero: Cell<Option<Name>>,
    nat_succ: Cell<Option<Name>>,
    nat_rec: Cell<Option<Name>>,
    string: Cell<Option<Name>>,
    bool_true: Cell<Option<Name>>,
    bool_false: Cell<Option<Name>>,
    decide: Cell<Option<Name>>,
}

impl KnownNames {
    #[inline(always)]
    fn get_or_init(cell: &Cell<Option<Name>>, s: &str) -> Name {
        if let Some(n) = cell.get() {
            return n;
        }
        let n = Name::new(s);
        cell.set(Some(n));
        n
    }

    #[inline(always)]
    fn nat(&self) -> Name {
        Self::get_or_init(&self.nat, super::literal::NAT)
    }

    #[inline(always)]
    fn nat_zero(&self) -> Name {
        Self::get_or_init(&self.nat_zero, super::literal::NAT_ZERO)
    }

    #[inline(always)]
    fn nat_succ(&self) -> Name {
        Self::get_or_init(&self.nat_succ, super::literal::NAT_SUCC)
    }

    #[inline(always)]
    fn nat_rec(&self) -> Name {
        Self::get_or_init(&self.nat_rec, super::literal::NAT_REC)
    }

    #[inline(always)]
    fn string(&self) -> Name {
        Self::get_or_init(&self.string, super::literal::STRING)
    }

    #[inline(always)]
    fn bool_true(&self) -> Name {
        Self::get_or_init(&self.bool_true, "s4:Bools4:true")
    }

    #[inline(always)]
    fn bool_false(&self) -> Name {
        Self::get_or_init(&self.bool_false, "s4:Bools5:false")
    }

    #[inline(always)]
    fn decide(&self) -> Name {
        Self::get_or_init(&self.decide, "s9:Decidables6:decide")
    }
}

// ---------------------------------------------------------------------------
// NbE worker state

/// Universe substitution: parameters and the levels they stand for.
#[derive(Clone, Copy)]
struct Sub {
    params: Params,
    levels: Levels,
}

fn step_limit() -> u64 {
    static LIMIT: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("AITP_NBE_STEPS")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(10_000_000)
    })
}

/// Step budget for a single top-level conversion check (`v_conv`), preventing
/// one diverging conversion on a bad proof or pathological AIG term from
/// consuming the whole per-declaration budget while letting large valid proofs
/// (many moderate conversions) finish in NbE without falling back.
const CONV_STEP_LIMIT: u64 = 1_000_000;

/// Per-declaration NbE bump memory safety cap (default 256 MiB).
fn bump_decl_limit() -> usize {
    static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("AITP_NBE_MAX_BUMP_MB")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap_or(256)
            .saturating_mul(1024 * 1024)
    })
}

/// Speculative fast-evaluator steps allowed per NbE step of a declaration
/// for racing a conversion with refutation attempts (`v_race_disprove`).
const DISPROVE_RATIO: u64 = 32;

/// The head of a value compared without reduction (`Kernel::v_rigid_head`):
/// a constant applied to `arity` arguments, a literal or a sort.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RigidHead {
    Const(Name, u32),
    Nat(u64),
    Str(ExprId),
    Sort,
}

/// A refutation attempt racing a conversion of two closed terms that keeps
/// unfolding (`Kernel::v_race_disprove`, `Kernel::v_race_tick`).
#[derive(Clone, Copy)]
struct DisproveRace {
    a: ExprId,
    b: ExprId,
    /// Budget of the last attempt.
    last_budget: u64,
    /// The fast evaluator has shown the two terms different.
    refuted: bool,
}

fn nbe_debug() -> bool {
    static DEBUG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *DEBUG.get_or_init(|| std::env::var_os("AITP_NBE_DEBUG").is_some())
}

const DEPTH_LIMIT: usize = 4_000;
const SOFT_BAIL_LINE: u32 = u32::MAX;
/// Unwinds to the conversion whose `DisproveRace` refuted its two sides.
const RACE_BAIL_LINE: u32 = u32::MAX - 1;
/// A value whose type the checker cannot form, such as a projection out of
/// a value of another structure. Conversion meets such values when it
/// compares arguments whose types differ (it skips discarded and proof
/// arguments that would otherwise tell them apart): that comparison is
/// "not shown equal" rather than a reason to give up on the declaration.
const ILL_TYPED_LINE: u32 = u32::MAX - 2;

/// Values a session may create before it starts over.
fn session_values() -> usize {
    static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("AITP_NBE_SESSION")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(300_000)
    })
}

/// Slots of `Nbe::neu_intern` (log2): small enough to stay in cache, as a
/// probe that misses memory costs more than the allocation it may save.
const NEU_INTERN_BITS: u32 = 12;

/// A slot of `Nbe::neu_intern`: a recently built neutral and 32 bits of its
/// key's hash (the bits below those choosing the slot). A lookup whose
/// fingerprint differs is rejected without loading the candidate, which is
/// usually out of cache; an equal fingerprint is still checked in full.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct NeuInternSlot {
    fingerprint: u32,
    value: Option<VPtr>,
}

impl NeuInternSlot {
    const EMPTY: Self = Self { fingerprint: 0, value: None };
}

/// Copy `n` arguments from `src` to `dst`. Spines are mostly short, where a
/// constant-length copy is a few moves rather than a `memcpy` call.
///
/// # Safety
///
/// As `std::ptr::copy_nonoverlapping(src, dst, n)`.
#[inline(always)]
unsafe fn copy_args(src: *const VPtr, dst: *mut VPtr, n: usize) {
    unsafe {
        match n {
            0 => {}
            1 => std::ptr::copy_nonoverlapping(src, dst, 1),
            2 => std::ptr::copy_nonoverlapping(src, dst, 2),
            3 => std::ptr::copy_nonoverlapping(src, dst, 3),
            4 => std::ptr::copy_nonoverlapping(src, dst, 4),
            5 => std::ptr::copy_nonoverlapping(src, dst, 5),
            6 => std::ptr::copy_nonoverlapping(src, dst, 6),
            7 => std::ptr::copy_nonoverlapping(src, dst, 7),
            8 => std::ptr::copy_nonoverlapping(src, dst, 8),
            _ => std::ptr::copy_nonoverlapping(src, dst, n),
        }
    }
}

/// Compute the identity hash while extending the spine's local-level bound.
#[inline(always)]
fn neu_key(
    bump: &Bump, name: Name, levels: Levels, mut lvl: u16, olds: &[VPtr], extra: &[VPtr],
) -> (u64, u16) {
    const K: u64 = 0x517cc1b727220a95;
    let mix = |h: u64, a: VPtr| (h.rotate_left(5) ^ u64::from(a.0.get())).wrapping_mul(K);
    let mut h = (u64::from(name.raw()) << 32 | u64::from(levels.raw())).wrapping_mul(K);
    for &a in olds {
        h = mix(h, a);
    }
    for &a in extra {
        h = mix(h, a);
        lvl = lvl.max(a.next_lvl(bump));
    }
    (h, lvl)
}

const ATOM_FAST_BITS: usize = 10;
const ATOM_FAST_SIZE: usize = 1 << ATOM_FAST_BITS;

#[derive(Clone, Copy)]
struct AtomFastSlot {
    name: Name,
    levels: Levels,
    val: Option<VPtr>,
}

/// Proof-argument mask for a constant: inline bitmask for <= 64 args (zero heap
/// alloc & zero refcounting), `Rc<[bool]>` fallback only for huge arities.
#[derive(Clone)]
enum ProofMask {
    Bits(u64),
    Large(std::rc::Rc<[bool]>),
}

impl ProofMask {
    #[inline]
    fn is_proof(&self, idx: usize) -> bool {
        match self {
            Self::Bits(bits) => mask_bit(*bits, idx),
            // Out of range: not known to be a proof, so it is compared.
            Self::Large(slice) => slice.get(idx).copied().unwrap_or(false),
        }
    }
}

/// Bit `idx` of `mask`; `false` past the 64 bits a mask can describe.
#[inline]
fn mask_bit(mask: u64, idx: usize) -> bool {
    u32::try_from(idx)
        .ok()
        .and_then(|shift| mask.checked_shr(shift))
        .is_some_and(|bits| bits & 1 != 0)
}

/// Whether argument `idx` is left out of a pairwise argument comparison:
/// a proof (proof irrelevance) or an argument the unfolded head discards.
#[inline]
fn arg_skipped(proofs: Option<&ProofMask>, discarded: u64, idx: usize) -> bool {
    proofs.is_some_and(|mask| mask.is_proof(idx)) || mask_bit(discarded, idx)
}

#[derive(Clone, Copy)]
enum NatLit {
    Small(u64),
    Big(NatId),
}

#[derive(Default)]
pub(super) struct Nbe {
    /// Monotonic bump arena holding all values, environments, and neutral spines.
    bump: Bump,
    /// Number of values allocated in the current session.
    val_count: usize,
    /// L1-resident direct-mapped front cache for zero-arg constant atoms (16 KiB).
    const_atom_fast: Vec<AtomFastSlot>,
    /// Atom interning for zero-arg constants (shares inline whnf/ty memos) and sorts.
    const_atoms: HashMap<(Name, Levels), VPtr>,
    /// `String.ofList [...]` expansions of string literals, one per literal,
    /// so that its reduction (UTF-8 encoding into a `ByteArray`) is shared by
    /// every use of the literal through the expansion's whnf and thunk memos.
    str_ctors: HashMap<StrLit, VPtr>,
    bool_true_val: Option<VPtr>,
    bool_false_val: Option<VPtr>,
    sort_atoms: HashMap<Univ, VPtr>,
    /// Fast direct-indexed cache for small `Nat` literals `0..256` (1 KiB).
    small_nats: Vec<Option<VPtr>>,
    /// Large natural numbers (> u64::MAX): input literals by node, computed
    /// ones evicted past a budget and replayed from their recipe.
    nats: NatStore,
    /// Universe substitutions; 0 is the identity.
    subs: Vec<Sub>,
    sub_fast: Lossy<(Params, Levels), u32, 8>,
    sub_ids: HashMap<(Params, Levels), u32>,
    univ_fast: Lossy<(Univ, u32), Univ, 9>,
    univ_cache: HashMap<(Univ, u32), Univ>,
    levels_fast: Lossy<(Levels, u32), Levels, 9>,
    levels_cache: HashMap<(Levels, u32), Levels>,
    /// Cached universe operations so `Sort`/`Pi`/`Prop` never clone `Level` trees.
    succ_cache: HashMap<Univ, Univ>,
    imax_cache: HashMap<(Univ, Univ), Univ>,
    univ_eq_cache: HashMap<(Univ, Univ), bool>,
    levels_eq_cache: HashMap<(Levels, Levels), bool>,
    zero_univ_cache: HashMap<Univ, bool>,
    /// `(type, level + 1)` for each allocated canonical local variable.
    local_types: Vec<(VPtr, u16)>,
    /// Canonical local variables interned by `(level, domain_ty)`.
    local_intern: HashMap<(u16, VPtr), VPtr>,
    /// Hash-consed canonical sparse environments `(mask, values) -> EnvPtr`.
    sparse_envs: SparseEnvIntern,
    /// Recently built constant-headed neutral applications, by hash
    /// (direct-mapped, lossy): an equal one built again is the same value.
    neu_intern: Vec<NeuInternSlot>,
    /// Hash-consed canonical wide sparse environments (`bvar >= 63`).
    wide_sparse_envs: WideSparseEnvIntern,
    /// L1/L2 direct-mapped fast cache for 1-variable sparse environments
    /// `(mask, val) -> EnvPtr` (avoids `Bump` pointer chasing in `SparseEnvIntern`).
    single_var_envs: SingleVarCache<10>,
    /// L2 direct-mapped fast cache for 2-variable sparse environments
    /// `(mask, v0, v1) -> EnvPtr`.
    pair_var_envs: PairVarCache<10>,
    /// Direct-mapped cache for `v_thin_env`: `(env, mask32) -> thinned_env`.
    thin_cache: ThinCache<11>,
    /// Direct-mapped front cache for `v_free_bvars` (32 KiB, L1/L2 resident).
    free_bvars_fast: Lossy<ExprId, u64, 9>,
    /// Exact per-session DAG cache of free de Bruijn variable bitmasks
    /// (bit 63 = overflow >= 63). Bounded and cleared on `reset()` instead of
    /// allocating a full `arena_nodes * 8 B` dense array per worker thread.
    free_bvars: HashMap<ExprId, u64>,
    /// Exact sorted free de Bruijn variable lists for terms referencing `bvar >= 63`.
    wide_free_bvars: HashMap<ExprId, std::rc::Rc<[u16]>>,
    /// Approximate retained bytes of `wide_free_bvars` lists (2 bytes/entry);
    /// the map is cleared when this exceeds a few MiB so deep terms (e.g.
    /// `app-lam` with thousands of binders) cannot retain O(depth^2) bytes.
    wide_free_bvars_bytes: usize,
    /// Terms whose exact wide free-variable list exceeds the supported size
    /// (see `v_free_bvars_wide_compute`); remembering them avoids recomputing
    /// (and re-aborting) the same large merges at every closure creation.
    wide_too_wide: HashSet<ExprId>,
    /// Monotonically incremented whenever the declaration's universe parameter
    /// scope changes so `open_types` checked entries stay valid across
    /// consecutive declarations sharing the same universe parameters.
    decl_epoch: u32,
    /// Universe parameter list of the active declaration in this session.
    cur_decl_params: Params,
    /// Highest constant `order` observed during the current session (or
    /// `u32::MAX` if a negative visibility / failed check occurred). A session
    /// only needs to reset on order regression when `cur <= max_const_order`.
    max_const_order: Cell<u32>,
    /// Whether dense per-`ExprId` open-term arrays are active for this session.
    dense_active: bool,
    /// Target length for dense arrays (= arena node count at start of declaration).
    dense_target: usize,
    /// Dense 1-entry-per-`ExprId` front caches for `sub == 0` open values & types.
    dense_open_values: Vec<DenseValSlot>,
    dense_open_types: Vec<DenseTySlot>,
    /// L1/L2-friendly direct-mapped caches for closed evaluations/types and
    /// conversions, plus exact DAG caches for open terms.
    closed_values: Lossy<(ExprId, u32), VPtr, 11>,
    closed_types: Lossy<(ExprId, u32), VPtr, 9>,
    checked_types: CheckedTyCache<11>,
    /// Unified open value & thunk cache (overflow when dense is active).
    open_values: OpenValTable,
    /// Unified open type cache (overflow when dense is active).
    open_types: OpenTyTable,
    conv_cache: ConvCache<10>,
    /// Per-declaration cache of validated parameterized `Levels` (cleared O(1) per decl).
    validated_levels: Lossy<Levels, (), 6>,
    /// Lazily cached `Name` IDs for well-known kernel constants.
    known_names: KnownNames,
    /// Whether a constant applied to a number of arguments is never a
    /// proof, by the shape of its type.
    not_proof_fast: Lossy<(Name, u32), bool, 9>,
    not_proof: HashMap<(Name, u32), bool>,
    /// Which of the first 64 arguments of a constant are proofs (keyed by
    /// `Name` alone so all arities `<= 64` share one entry).
    proof_args_64_fast: Lossy<Name, u64, 9>,
    proof_args_64: HashMap<Name, u64>,
    /// Fallback for huge arities (`> 64`).
    proof_args: HashMap<(Name, u32), ProofMask>,
    /// L1-resident direct-mapped cache for hot-definition rule IDs:
    /// `0` = rejected, `id >= 1` = `derive_pool[id - 1]`.
    derive_fast: Lossy<Name, u32, 8>,
    derive_pool: Vec<std::sync::Arc<DRule>>,
    /// Per-constant hot-definition decision trees (VPtr-free; survive routine resets).
    derive_rules: HashMap<Name, DeriveSlot>,
    steps: u64,
    /// Times a computation hit the temporary soft step cap (fast-bool
    /// probing) in this session; used to avoid caching context-dependent
    /// negative conversion results.
    soft_bails: u64,
    /// Times `v_try_fast_bool` produced a decisive answer in this session.
    fast_bool_uses: u64,
    /// Fast-evaluator steps spent in this declaration on speculative
    /// refutations of closed conversion pairs (`v_race_disprove`).
    spec_fast_steps: u64,
    /// Steps of the declaration spent forcing values to (weak-head) normal
    /// form whose results are memoized (`Kernel::v_forcing`), each counted
    /// once however deeply forcing nests.
    forcing_steps: u64,
    /// Set while a chain `v_local_spine_tail_eq` could not show equal is
    /// compared argument by argument, so that the levels below do not walk
    /// the chain again.
    spine_fallback: bool,
    /// The refutation racing the outermost long conversion of closed terms.
    race: Option<DisproveRace>,
    step_cap: u64,
    hard_step_limit: u64,
    conv_depth: u32,
    bump_decl_limit: usize,
    depth: usize,
}

static BAIL_LINES: std::sync::Mutex<std::collections::BTreeMap<u32, u64>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// Where the NbE checker gave up, by source line (0: a conversion failed).
pub fn bail_lines() -> Vec<(u32, u64)> {
    let mut lines: Vec<_> = BAIL_LINES
        .lock()
        .unwrap()
        .iter()
        .map(|(&l, &n)| (l, n))
        .collect();
    lines.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
    lines
}

static ACCEPTED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static BAILED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// NbE steps of all declarations, for `AITP_DIAG` statistics.
pub static STEPS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Declarations accepted by the NbE checker and left to the kernel.
pub fn statistics() -> (u64, u64) {
    use std::sync::atomic::Ordering::Relaxed;
    (ACCEPTED.load(Relaxed), BAILED.load(Relaxed))
}

impl Nbe {
    /// Before each declaration. Facts about values hold across
    /// declarations (the environment only grows, and declarations are
    /// checked in order), except those checked against the declaration's
    /// universe parameters.
    fn start_declaration(
        &mut self,
        arena_nodes: usize,
        order_limit: Option<u32>,
        decl_params: Params,
    ) {
        if self.wide_free_bvars_bytes > (4 << 20) {
            self.wide_free_bvars.clear();
            self.wide_free_bvars_bytes = 0;
            self.wide_too_wide.clear();
        }
        let want_dense = arena_nodes <= MAX_DENSE_EXPRS;
        self.dense_target = arena_nodes.min(MAX_DENSE_EXPRS);
        // Large inputs keep a worker's values across more declarations, so
        // related ones (siblings of one proof, repeated auxiliary lemmas)
        // reuse each other's work; small inputs keep their low peak RSS.
        let (bump_limit, table_limit) = if want_dense {
            (1536 * 1024, 10_500)
        } else {
            (4 * 1024 * 1024, 50_000)
        };
        let order_regressed = match order_limit {
            Some(cur) => {
                let m = self.max_const_order.get();
                self.val_count > 0 && (m == u32::MAX || cur <= m)
            }
            None => self.val_count > 0 && self.max_const_order.get() == u32::MAX,
        };
        if order_regressed
            || self.val_count > session_values()
            || self.bump.total_bytes + self.nats.bytes() > bump_limit
            || self.open_values.len > table_limit
            || self.sparse_envs.len() > table_limit
            || self.subs.is_empty()
            || (self.dense_active && !want_dense)
        {
            self.reset(want_dense, false);
        }
        if decl_params != self.cur_decl_params {
            self.cur_decl_params = decl_params;
            self.validated_levels.clear();
            self.decl_epoch = self.decl_epoch.wrapping_add(1);
            if self.decl_epoch >= 1024 {
                self.open_types.clear_or_shrink(16_384);
                self.dense_open_types.fill(DenseTySlot::EMPTY);
                self.decl_epoch = 1;
            }
        }
        self.steps = 0;
        self.spec_fast_steps = 0;
        self.forcing_steps = 0;
        self.spine_fallback = false;
        self.race = None;
        let limit = step_limit();
        self.hard_step_limit = limit;
        self.step_cap = limit;
        self.conv_depth = 0;
        self.bump_decl_limit = bump_decl_limit();
        self.depth = 0;
    }

    /// Force a full NbE cache/arena reset before the next declaration (called
    /// whenever `Kernel` truncates `Arena` nodes in non-session mode).
    pub(super) fn invalidate(&mut self) {
        self.reset(false, true);
    }

    /// Clear all `ExprId`- and `Bump`-dependent caches after an overlay arena
    /// truncation in `Kernel::end_session`, preserving `Name`/`Univ`-only
    /// metadata (`derive_rules`, `subs`, universe algebra caches).
    pub(super) fn invalidate_arena_only(&mut self) {
        self.reset(false, false);
        self.free_bvars_fast.clear();
        if self.free_bvars.capacity() > 65_536 {
            self.free_bvars = HashMap::default();
        } else {
            self.free_bvars.clear();
        }
        if self.wide_free_bvars.capacity() > 16_384 {
            self.wide_free_bvars = HashMap::default();
        } else {
            self.wide_free_bvars.clear();
        }
        self.wide_free_bvars_bytes = 0;
        self.wide_too_wide.clear();
    }

    fn reset(&mut self, want_dense: bool, full_invalidate: bool) {
        crate::profile_span!("nbe_reset");
        if self.neu_intern.is_empty() {
            self.neu_intern = vec![NeuInternSlot::EMPTY; 1 << NEU_INTERN_BITS];
        } else {
            self.neu_intern.fill(NeuInternSlot::EMPTY);
        }
        self.bump.reset();
        self.val_count = 0;
        for slot in &mut self.const_atom_fast {
            slot.val = None;
        }
        if self.const_atoms.capacity() > 4_096 {
            self.const_atoms = HashMap::default();
        } else {
            self.const_atoms.clear();
        }
        if self.str_ctors.capacity() > 4_096 {
            self.str_ctors = HashMap::default();
        } else {
            self.str_ctors.clear();
        }
        self.bool_true_val = None;
        self.bool_false_val = None;
        if self.sort_atoms.capacity() > 1_024 {
            self.sort_atoms = HashMap::default();
        } else {
            self.sort_atoms.clear();
        }
        self.small_nats.fill(None);
        self.nats.clear();
        // Universe algebra caches hold only permanent `Univ`/`Levels` handles
        // and never depend on bump pointers, `Arena`, or `order_limit`.
        if self.succ_cache.len() > 4_096 || self.succ_cache.capacity() > 8_192 {
            self.succ_cache = HashMap::default();
        }
        if self.imax_cache.len() > 4_096 || self.imax_cache.capacity() > 8_192 {
            self.imax_cache = HashMap::default();
        }
        if self.univ_eq_cache.len() > 4_096 || self.univ_eq_cache.capacity() > 8_192 {
            self.univ_eq_cache = HashMap::default();
        }
        if self.levels_eq_cache.len() > 4_096 || self.levels_eq_cache.capacity() > 8_192 {
            self.levels_eq_cache = HashMap::default();
        }
        if self.zero_univ_cache.len() > 4_096 || self.zero_univ_cache.capacity() > 8_192 {
            self.zero_univ_cache = HashMap::default();
        }
        // Universe substitutions depend only on `(Params, Levels)` and never on
        // bump pointers; preserve across routine resets (capped below 16_384 so
        // `sub` fits in 14 bits of `OpenTySlot::meta`).
        if full_invalidate || self.subs.is_empty() || self.subs.len() > 4_000 {
            if self.subs.capacity() > 8_192 {
                self.subs = Vec::new();
            } else {
                self.subs.clear();
            }
            self.subs.push(Sub {
                params: Params::EMPTY,
                levels: Levels::EMPTY,
            });
            self.sub_fast.clear();
            self.sub_ids = HashMap::default();
            self.univ_fast.clear();
            self.univ_cache = HashMap::default();
            self.levels_fast.clear();
            self.levels_cache = HashMap::default();
        } else {
            if self.univ_cache.len() > 4_096 || self.univ_cache.capacity() > 8_192 {
                self.univ_fast.clear();
                self.univ_cache = HashMap::default();
            }
            if self.levels_cache.len() > 4_096 || self.levels_cache.capacity() > 8_192 {
                self.levels_fast.clear();
                self.levels_cache = HashMap::default();
            }
        }
        if self.local_types.capacity() > 4_096 {
            self.local_types = Vec::new();
        } else {
            self.local_types.clear();
        }
        if self.local_intern.capacity() > 4_096 {
            self.local_intern = HashMap::default();
        } else {
            self.local_intern.clear();
        }
        // Large sessions routinely cross the 16K-slot growth boundary.
        // Keep one warm table up to the next power of two above the 50K
        // session limit, but still discard oversized single-declaration tables.
        let retain = if want_dense || full_invalidate { 16_384 } else { 65_536 };
        self.sparse_envs.clear_or_shrink(retain);
        self.wide_sparse_envs.clear_or_shrink();
        self.single_var_envs.clear();
        self.pair_var_envs.clear();
        self.thin_cache.clear();
        if full_invalidate || self.free_bvars.len() > 16_384 {
            self.free_bvars_fast.clear();
            if self.free_bvars.capacity() > 16_384 {
                self.free_bvars = HashMap::default();
            } else {
                self.free_bvars.clear();
            }
        }
        if full_invalidate || self.wide_free_bvars.len() > 16_384 {
            if self.wide_free_bvars.capacity() > 16_384 {
                self.wide_free_bvars = HashMap::default();
            } else {
                self.wide_free_bvars.clear();
            }
            self.wide_free_bvars_bytes = 0;
            self.wide_too_wide.clear();
        }
        if self.not_proof.capacity() > 32_768 {
            self.not_proof_fast.clear();
            self.not_proof = HashMap::default();
        }
        if self.proof_args_64.capacity() > 32_768 {
            self.proof_args_64_fast.clear();
            self.proof_args_64 = HashMap::default();
        }
        if self.proof_args.capacity() > 32_768 {
            self.proof_args = HashMap::default();
        }
        self.closed_values.clear();
        self.closed_types.clear();
        self.checked_types.clear();
        self.validated_levels.clear();
        self.open_values.clear_or_shrink(retain);
        self.open_types.clear_or_shrink(retain);
        self.dense_active = want_dense;
        if !want_dense {
            self.dense_open_values = Vec::new();
            self.dense_open_types = Vec::new();
        } else {
            self.dense_open_values.fill(DenseValSlot::EMPTY);
            self.dense_open_types.fill(DenseTySlot::EMPTY);
        }
        if full_invalidate {
            self.derive_fast.clear();
            self.derive_pool.clear();
            self.derive_rules.clear();
        }
        self.decl_epoch = 1;
        self.cur_decl_params = Params::EMPTY;
        self.max_const_order.set(0);
        self.conv_cache.clear();
    }

    #[inline]
    fn get_open_value(&self, term: ExprId, sub: u32, env: Env) -> Option<VPtr> {
        if sub == 0 && self.dense_active {
            let idx = term.raw() as usize;
            let Some(slot) = self.dense_open_values.get(idx) else {
                return None;
            };
            let val = slot.val?;
            if slot.env == env {
                return Some(val);
            }
        }
        self.open_values.get(term, sub, env)
    }

    #[inline]
    fn insert_open_value(&mut self, term: ExprId, sub: u32, env: Env, val: VPtr) {
        if sub == 0 && self.dense_active {
            let idx = term.raw() as usize;
            if idx < MAX_DENSE_EXPRS {
                if idx >= self.dense_open_values.len() {
                    let new_len = (idx + 1).max(self.dense_target).min(MAX_DENSE_EXPRS);
                    self.dense_open_values.resize(new_len, DenseValSlot::EMPTY);
                }
                let slot = &mut self.dense_open_values[idx];
                if slot.val.is_none() || slot.env == env {
                    *slot = DenseValSlot {
                        env,
                        val: Some(val),
                    };
                    return;
                }
            }
        }
        self.open_values.insert(term, sub, env, val);
    }

    /// Single-probe lookup-or-insert thunk for `v_delay` / `v_delay_thinned`.
    #[inline]
    fn get_or_alloc_thunk(&mut self, term: ExprId, sub: u32, env: Env) -> VPtr {
        if sub == 0 && self.dense_active {
            let idx = term.raw() as usize;
            if let Some(slot) = self.dense_open_values.get(idx)
                && let Some(existing) = slot.val
                && slot.env == env
            {
                pcount(PC::OpenValHit, 1);
                if existing.tag(&self.bump) == ValTag::Thunk
                    && let Some(forced) = existing.as_thunk(&self.bump).force.get()
                {
                    return forced;
                }
                return existing;
            }
            if let Some(existing) = self.open_values.get(term, sub, env) {
                pcount(PC::OpenValHit, 1);
                if existing.tag(&self.bump) == ValTag::Thunk
                    && let Some(forced) = existing.as_thunk(&self.bump).force.get()
                {
                    return forced;
                }
                return existing;
            }
            let thunk = self.alloc_thunk(env, sub, term);
            self.insert_open_value(term, sub, env, thunk);
            return thunk;
        }
        let bump = &mut self.bump;
        let val_count = &mut self.val_count;
        let (val, hit) = self.open_values.get_or_insert_with(term, sub, env, || {
            pcount(PC::ValsAlloc, 1);
            *val_count += 1;
            let next_lvl = env_next_lvl(bump, env);
            let id = bump.alloc_val(ThunkVal {
                tag: ValTag::Thunk,
                unthinned: 0,
                next_lvl,
                env,
                sub,
                term,
                force: Cell::new(None),
                ty: Cell::new(None),
            });
            VPtr(id)
        });
        if hit {
            pcount(PC::OpenValHit, 1);
            if val.tag(&self.bump) == ValTag::Thunk
                && let Some(forced) = val.as_thunk(&self.bump).force.get()
            {
                return forced;
            }
        }
        val
    }

    #[inline]
    fn get_open_type(&self, term: ExprId, sub: u32, env: Env, check: bool) -> Option<VPtr> {
        let decl_epoch = self.decl_epoch;
        if sub == 0 && self.dense_active {
            let idx = term.raw() as usize;
            let Some(slot) = self.dense_open_types.get(idx) else {
                return None;
            };
            let ty = slot.ty?;
            if slot.env == env {
                return (!check || slot.checked_epoch == decl_epoch).then_some(ty);
            }
        }
        if let Some((ty, checked_epoch)) = self.open_types.get(term, sub, env)
            && (!check || checked_epoch == decl_epoch)
        {
            Some(ty)
        } else {
            None
        }
    }

    #[inline]
    fn insert_open_type(&mut self, term: ExprId, sub: u32, env: Env, ty: VPtr, check: bool) {
        let checked_epoch = if check { self.decl_epoch } else { 0 };
        if sub == 0 && self.dense_active {
            let idx = term.raw() as usize;
            if idx < MAX_DENSE_EXPRS {
                if idx >= self.dense_open_types.len() {
                    let new_len = (idx + 1).max(self.dense_target).min(MAX_DENSE_EXPRS);
                    self.dense_open_types.resize(new_len, DenseTySlot::EMPTY);
                }
                let slot = &mut self.dense_open_types[idx];
                if slot.ty.is_none() || slot.env == env {
                    *slot = DenseTySlot {
                        checked_epoch,
                        env,
                        ty: Some(ty),
                    };
                    return;
                }
            }
        }
        self.open_types.insert(term, sub, env, ty, checked_epoch);
    }

    #[inline]
    fn alloc_sort(&mut self, univ: Univ) -> VPtr {
        if let Some(&v) = self.sort_atoms.get(&univ) {
            pcount(PC::AtomHit, 1);
            return v;
        }
        pcount(PC::AtomMiss, 1);
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let id = self.bump.alloc_val(SortVal {
            tag: ValTag::Sort,
            _pad: 0,
            next_lvl: 0,
            univ,
        });
        let v = VPtr(id);
        self.sort_atoms.insert(univ, v);
        v
    }

    #[inline]
    fn alloc_nat_small(&mut self, n: u64) -> VPtr {
        if n < 256 {
            let idx = n as usize;
            if let Some(&Some(v)) = self.small_nats.get(idx) {
                return v;
            }
            pcount(PC::ValsAlloc, 1);
            self.val_count += 1;
            let v = VPtr(self.bump.alloc_val(NatSmallVal {
                tag: ValTag::NatSmall,
                _pad: 0,
                next_lvl: 0,
                n,
            }));
            if self.small_nats.is_empty() {
                self.small_nats = vec![None; 256];
            }
            self.small_nats[idx] = Some(v);
            return v;
        }
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        VPtr(self.bump.alloc_val(NatSmallVal {
            tag: ValTag::NatSmall,
            _pad: 0,
            next_lvl: 0,
            n,
        }))
    }

    #[inline]
    fn alloc_nat_big(&mut self, id: NatId) -> VPtr {
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        VPtr(self.bump.alloc_val(NatBigVal {
            tag: ValTag::NatBig,
            _pad: 0,
            next_lvl: 0,
            id,
        }))
    }

    #[inline]
    fn alloc_str(&mut self, term: ExprId) -> VPtr {
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        VPtr(self.bump.alloc_val(StrVal {
            tag: ValTag::Str,
            _pad: 0,
            next_lvl: 0,
            term,
        }))
    }

    #[inline]
    fn alloc_binder(&mut self, tag: ValTag, domain: VPtr, clo: Clo) -> VPtr {
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let next_lvl = domain
            .next_lvl(&self.bump)
            .max(env_next_lvl(&self.bump, clo.env));
        VPtr(self.bump.alloc_val(BinderVal {
            tag,
            _pad: 0,
            next_lvl,
            sub_typed: clo.sub_typed,
            body: clo.body,
            domain,
            env: clo.env,
            ty: Cell::new(None),
        }))
    }

    #[inline]
    fn alloc_thunk(&mut self, env: Env, sub: u32, term: ExprId) -> VPtr {
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let next_lvl = env_next_lvl(&self.bump, env);
        VPtr(self.bump.alloc_val(ThunkVal {
            tag: ValTag::Thunk,
            unthinned: 0,
            next_lvl,
            sub,
            term,
            env,
            force: Cell::new(None),
            ty: Cell::new(None),
        }))
    }

    #[inline]
    fn alloc_thunk_unthinned(&mut self, env: Env, sub: u32, term: ExprId) -> VPtr {
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let next_lvl = env_next_lvl(&self.bump, env);
        VPtr(self.bump.alloc_val(ThunkVal {
            tag: ValTag::Thunk,
            unthinned: u8::from(env.is_some()),
            next_lvl,
            sub,
            term,
            env,
            force: Cell::new(None),
            ty: Cell::new(None),
        }))
    }

    #[inline]
    fn alloc_const_atom(&mut self, name: Name, levels: Levels) -> VPtr {
        let idx = ((name.raw().wrapping_mul(0x9e37_79b9) ^ levels.raw().wrapping_mul(0x85eb_ca6b))
            >> (32 - ATOM_FAST_BITS)) as usize;
        if let Some(slot) = self.const_atom_fast.get(idx)
            && let Some(v) = slot.val
            && slot.name == name
            && slot.levels == levels
        {
            pcount(PC::AtomHit, 1);
            return v;
        }
        let v = if let Some(&v) = self.const_atoms.get(&(name, levels)) {
            pcount(PC::AtomHit, 1);
            v
        } else {
            pcount(PC::AtomMiss, 1);
            pcount(PC::ValsAlloc, 1);
            self.val_count += 1;
            let id = self.bump.alloc_val(NeuConstVal {
                tag: ValTag::NeuConst,
                _pad: 0,
                next_lvl: 0,
                len: 0,
                name,
                levels,
                core: Cell::new(None),
                unfolded: Cell::new(None),
                whnf: Cell::new(None),
                ty: Cell::new(None),
            });
            let v = VPtr(id);
            self.const_atoms.insert((name, levels), v);
            if levels.is_empty() {
                if name == self.known_names.bool_true() {
                    self.bool_true_val = Some(v);
                } else if name == self.known_names.bool_false() {
                    self.bool_false_val = Some(v);
                }
            }
            v
        };
        if self.const_atom_fast.is_empty() {
            self.const_atom_fast = vec![
                AtomFastSlot {
                    name,
                    levels,
                    val: None,
                };
                ATOM_FAST_SIZE
            ];
        }
        self.const_atom_fast[idx] = AtomFastSlot {
            name,
            levels,
            val: Some(v),
        };
        v
    }

    #[inline]
    fn alloc_neu_local(
        &mut self,
        local: u32,
        base_lvl: u16,
        old: (*const VPtr, usize),
        extra: &[VPtr],
    ) -> VPtr {
        let total = old.1 + extra.len();
        let len = u32::try_from(total).expect("spine length limit");
        let mut next_lvl = base_lvl;
        for &a in extra {
            next_lvl = next_lvl.max(a.next_lvl(&self.bump));
        }
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let header_size = std::mem::size_of::<NeuLocalVal>();
        let (id, raw) = self
            .bump
            .alloc_raw(header_size + total * std::mem::size_of::<VPtr>());
        unsafe {
            raw.cast::<NeuLocalVal>().as_ptr().write(NeuLocalVal {
                tag: ValTag::NeuLocal,
                _pad: 0,
                next_lvl,
                len,
                local,
                ty: Cell::new(None),
            });
            let dst = raw.as_ptr().add(header_size) as *mut VPtr;
            if old.1 > 0 {
                copy_args(old.0, dst, old.1);
            }
            if !extra.is_empty() {
                copy_args(extra.as_ptr(), dst.add(old.1), extra.len());
            }
        }
        VPtr(id)
    }

    #[inline]
    fn alloc_neu_const(
        &mut self,
        name: Name,
        levels: Levels,
        base_lvl: u16,
        old: (*const VPtr, usize),
        extra: &[VPtr],
    ) -> VPtr {
        let total = old.1 + extra.len();
        if total == 0 {
            return self.alloc_const_atom(name, levels);
        }
        // SAFETY: `old` is a live spine of `old.1` arguments (or empty, with
        // a possibly null pointer, which `from_raw_parts` must not see).
        let olds: &[VPtr] = if old.1 == 0 {
            &[]
        } else {
            unsafe { std::slice::from_raw_parts(old.0, old.1) }
        };
        let (key, next_lvl) = neu_key(&self.bump, name, levels, base_lvl, olds, extra);
        let slot = (key >> (64 - NEU_INTERN_BITS)) as usize;
        let fingerprint = key as u32;
        if let Some(NeuInternSlot { fingerprint: f, value: Some(p) }) = self.neu_intern.get(slot).copied()
            && f == fingerprint
        {
            let c = p.as_neu_const(&self.bump);
            if c.name == name && c.levels == levels && c.len as usize == total {
                let (pa, _) = p.neu_args_ptr_len(&self.bump);
                // SAFETY: this session's pinned neutral has exactly `total`
                // initialized arguments. A hash hit alone never implies equality.
                let same = unsafe { std::slice::from_raw_parts(pa, total) };
                if &same[..old.1] == olds && &same[old.1..] == extra {
                    return p;
                }
            }
        }
        let len = u32::try_from(total).expect("spine length limit");
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let header_size = std::mem::size_of::<NeuConstVal>();
        let (id, raw) = self
            .bump
            .alloc_raw(header_size + total * std::mem::size_of::<VPtr>());
        unsafe {
            raw.cast::<NeuConstVal>().as_ptr().write(NeuConstVal {
                tag: ValTag::NeuConst,
                _pad: 0,
                next_lvl,
                len,
                name,
                levels,
                core: Cell::new(None),
                unfolded: Cell::new(None),
                whnf: Cell::new(None),
                ty: Cell::new(None),
            });
            let dst = raw.as_ptr().add(header_size) as *mut VPtr;
            copy_args(olds.as_ptr(), dst, olds.len());
            copy_args(extra.as_ptr(), dst.add(old.1), extra.len());
        }
        if let Some(entry) = self.neu_intern.get_mut(slot) {
            *entry = NeuInternSlot { fingerprint, value: Some(VPtr(id)) };
        }
        VPtr(id)
    }

    #[inline]
    fn alloc_neu_proj(
        &mut self,
        name: Name,
        index: u32,
        structure: VPtr,
        base_lvl: u16,
        old: (*const VPtr, usize),
        extra: &[VPtr],
    ) -> VPtr {
        let total = old.1 + extra.len();
        let len = u32::try_from(total).expect("spine length limit");
        let mut next_lvl = base_lvl.max(structure.next_lvl(&self.bump));
        for &a in extra {
            next_lvl = next_lvl.max(a.next_lvl(&self.bump));
        }
        pcount(PC::ValsAlloc, 1);
        self.val_count += 1;
        let header_size = std::mem::size_of::<NeuProjVal>();
        let (id, raw) = self
            .bump
            .alloc_raw(header_size + total * std::mem::size_of::<VPtr>());
        unsafe {
            raw.cast::<NeuProjVal>().as_ptr().write(NeuProjVal {
                tag: ValTag::NeuProj,
                _pad: 0,
                next_lvl,
                len,
                name,
                index,
                structure,
                core: Cell::new(None),
                whnf: Cell::new(None),
                ty: Cell::new(None),
            });
            let dst = raw.as_ptr().add(header_size) as *mut VPtr;
            if old.1 > 0 {
                copy_args(old.0, dst, old.1);
            }
            if !extra.is_empty() {
                copy_args(extra.as_ptr(), dst.add(old.1), extra.len());
            }
        }
        VPtr(id)
    }

    #[inline]
    fn alloc_neu(
        &mut self,
        head: Head,
        base_lvl: u16,
        old: (*const VPtr, usize),
        extra: &[VPtr],
    ) -> VPtr {
        match head {
            Head::Local(local) => {
                let base_lvl = base_lvl.max(self.local_types[local as usize].1);
                self.alloc_neu_local(local, base_lvl, old, extra)
            }
            Head::Const(name, levels) => self.alloc_neu_const(name, levels, base_lvl, old, extra),
            Head::Proj(name, index, structure) => {
                self.alloc_neu_proj(name, index, structure, base_lvl, old, extra)
            }
        }
    }

    #[inline]
    fn push_env(&mut self, env: Env, value: VPtr) -> Env {
        let cons_len = match env {
            Some(e) if e.mask(&self.bump) == 0 => e.as_cons(&self.bump).cons_len.wrapping_add(1),
            _ => 1,
        };
        let next_lvl = value.next_lvl(&self.bump).max(env_next_lvl(&self.bump, env));
        let jump = if cons_len % SKIP == 0 && cons_len > SKIP {
            let mut below = env;
            for _ in 1..SKIP {
                below = below.and_then(|e| e.as_cons(&self.bump).rest);
            }
            below
        } else {
            None
        };
        pcount(PC::EnvsAlloc, 1);
        let id = self.bump.alloc_val(EnvCons {
            mask: 0,
            value,
            rest: env,
            jump,
            cons_len,
            next_lvl,
        });
        Some(EnvPtr(id))
    }

    #[inline]
    fn intern_single_var_env(&mut self, mask: u64, val: VPtr) -> EnvPtr {
        if let Some(ep) = self.single_var_envs.get(mask, val) {
            return ep;
        }
        let ep = self.intern_sparse_env_slow(mask, &[val]);
        self.single_var_envs.insert(mask, val, ep);
        ep
    }

    #[inline]
    fn intern_pair_var_env(&mut self, mask: u64, v0: VPtr, v1: VPtr) -> EnvPtr {
        if let Some(ep) = self.pair_var_envs.get(mask, v0, v1) {
            return ep;
        }
        let ep = self.intern_sparse_env_slow(mask, &[v0, v1]);
        self.pair_var_envs.insert(mask, v0, v1, ep);
        ep
    }

    fn intern_sparse_env(&mut self, mask: u64, vals: &[VPtr]) -> EnvPtr {
        debug_assert!(mask != 0 && mask.count_ones() as usize == vals.len());
        match vals.len() {
            1 => self.intern_single_var_env(mask, vals[0]),
            2 => self.intern_pair_var_env(mask, vals[0], vals[1]),
            _ => self.intern_sparse_env_slow(mask, vals),
        }
    }

    fn intern_sparse_env_slow(&mut self, mask: u64, vals: &[VPtr]) -> EnvPtr {
        self.sparse_envs
            .get_or_insert_with(&mut self.bump, mask, vals, |bump| {
                let mut next_lvl = 0u16;
                for &v in vals {
                    next_lvl = next_lvl.max(v.next_lvl(bump));
                }
                pcount(PC::EnvsAlloc, 1);
                let header_size = std::mem::size_of::<EnvSparseHeader>();
                let (id, raw) =
                    bump.alloc_raw(header_size + vals.len() * std::mem::size_of::<VPtr>());
                unsafe {
                    raw.cast::<EnvSparseHeader>()
                        .as_ptr()
                        .write(EnvSparseHeader { mask, next_lvl });
                    let dst = raw.as_ptr().add(header_size) as *mut VPtr;
                    copy_args(vals.as_ptr(), dst, vals.len());
                }
                EnvPtr(id)
            })
    }

    fn intern_wide_sparse_env(&mut self, idxs: &[u16], vals: &[VPtr]) -> EnvPtr {
        debug_assert!(!idxs.is_empty() && idxs.len() == vals.len());
        self.wide_sparse_envs
            .get_or_insert_with(&mut self.bump, idxs, vals, |bump| {
                let mut next_lvl = 0u16;
                for &v in vals {
                    next_lvl = next_lvl.max(v.next_lvl(bump));
                }
                pcount(PC::EnvsAlloc, 1);
                let header_size = std::mem::size_of::<EnvSparseHeader>();
                let vals_bytes = vals.len() * std::mem::size_of::<VPtr>();
                let idxs_bytes = idxs.len() * std::mem::size_of::<u16>();
                let (id, raw) = bump.alloc_raw(header_size + vals_bytes + idxs_bytes);
                unsafe {
                    raw.cast::<EnvSparseHeader>().as_ptr().write(EnvSparseHeader {
                        mask: ENV_WIDE_BIT | (idxs.len() as u64),
                        next_lvl,
                    });
                    let vdst = raw.as_ptr().add(header_size) as *mut VPtr;
                    copy_args(vals.as_ptr(), vdst, vals.len());
                    let idst = raw.as_ptr().add(header_size + vals_bytes) as *mut u16;
                    std::ptr::copy_nonoverlapping(idxs.as_ptr(), idst, idxs.len());
                }
                EnvPtr(id)
            })
    }
}

/// Whether the NbE checker is used (`AITP_NBE=0` turns it off).
pub(super) fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("AITP_NBE").map_or(true, |value| value != "0"))
}

impl Kernel {
    /// Try to show that a declaration is well typed: `true` if it is.
    pub(super) fn nbe_check(
        &mut self,
        params: &[Name],
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        crate::profile_span!("nbe_check");
        let decl_params = Params::from_names(params);
        self.nbe
            .start_declaration(self.arena.checkpoint(), self.order_limit, decl_params);
        let debug = nbe_debug();
        let t0 = debug.then(std::time::Instant::now);
        if debug {
            DEBUG_UNFOLDS.with(|d| *d.borrow_mut() = Some(Default::default()));
        }
        let steps_before = self.nbe.steps;
        let result = self.nbe_check_inner(ty, value, theorem);
        if crate::diag::level() >= crate::diag::BASIC {
            STEPS.fetch_add(self.nbe.steps.saturating_sub(steps_before) as u64, std::sync::atomic::Ordering::Relaxed);
        }
        let accepted = matches!(result, Ok(true));
        if !accepted {
            self.nbe.max_const_order.set(u32::MAX);
        }
        if debug && !accepted {
            DEBUG_UNFOLDS.with(|d| {
                if let Some(map) = d.borrow_mut().as_mut() {
                    let mut v: Vec<_> = map.drain().collect();
                    v.sort_by_key(|x| std::cmp::Reverse(x.1));
                    eprintln!("UNFOLDS {:?}", &v[..v.len().min(12)]);
                }
            });
            let why = match result {
                Err(Bail(l)) => l,
                _ => 0,
            };
            let elapsed = t0.map_or(0.0, |t| t.elapsed().as_secs_f64());
            eprintln!(
                "BAIL line {} at {} after {:.3}s steps {}",
                self.line, why, elapsed, self.nbe.steps
            );
        }
        if crate::diag::level() >= crate::diag::BASIC {
            let line = match result {
                Ok(_) => 0,
                Err(Bail(line)) => line,
            };
            if line != 0 || !accepted {
                *BAIL_LINES.lock().unwrap().entry(line).or_insert(0) += 1;
            }
        }
        if accepted {
            pcount(PC::NbeAccept, 1);
            ACCEPTED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        } else {
            pcount(PC::NbeBail, 1);
            BAILED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        accepted
    }

    fn nbe_check_inner(&mut self, mut ty: ExprId, value: Option<ExprId>, theorem: bool) -> R<bool> {
        let Some(mut value) = value else {
            let sort = self.v_infer(ty, None, 0, true)?;
            let univ = self.v_ensure_sort(sort)?;
            if theorem && !self.v_is_zero_univ(univ)? {
                return Err(Bail(line!()));
            }
            return Ok(true);
        };
        let mut env: Env = None;
        let mut min_level: u16 = 0;
        while let (Node::Pi(pdom, pbody), Node::Lam(ldom, lbody)) =
            (*self.arena.get(ty), *self.arena.get(value))
        {
            self.v_step()?;
            let (_, pdom_closed) = self.arena.node_and_closed(pdom);
            let pdom_env = if pdom_closed {
                None
            } else {
                self.v_thin_env(pdom, env)
            };
            let sort = self.v_infer_thinned(pdom, pdom_env, pdom_closed, 0, true)?;
            self.v_ensure_sort(sort)?;
            let pbody_mask = self.arena.bvar_mask(pbody);
            let lbody_mask = self.arena.bvar_mask(lbody);
            let uses_0 = ((pbody_mask | lbody_mask)
                & (1 | crate::arena::interner::BVAR_MASK_OVERFLOW))
                != 0;
            if ldom != pdom {
                let dom_val = self.v_delay_thinned(pdom, pdom_env, 0)?;
                let (_, ldom_closed) = self.arena.node_and_closed(ldom);
                let ldom_env = if ldom_closed {
                    None
                } else {
                    self.v_thin_env(ldom, env)
                };
                let lsort = self.v_infer_thinned(ldom, ldom_env, ldom_closed, 0, true)?;
                self.v_ensure_sort(lsort)?;
                let ldom_val = self.v_delay_thinned(ldom, ldom_env, 0)?;
                if !self.v_conv(ldom_val, dom_val)? {
                    return Ok(false);
                }
                if !uses_0 {
                    if pbody_mask != 0 || lbody_mask != 0 {
                        let dummy = self.nbe.alloc_sort(Univ::ZERO);
                        env = self.v_push(env, dummy);
                    } else {
                        env = None;
                    }
                    ty = pbody;
                    value = lbody;
                    continue;
                }
                let dom_val = if dom_val.tag(&self.nbe.bump) == ValTag::Thunk
                    && let Some(forced) = dom_val.as_thunk(&self.nbe.bump).force.get()
                {
                    forced
                } else {
                    dom_val
                };
                let level = min_level.max(dom_val.next_lvl(&self.nbe.bump));
                if level == u16::MAX {
                    return Err(Bail(line!()));
                }
                let local = self.intern_local(level, dom_val);
                min_level = level + 1;
                env = self.v_push(env, local);
            } else if !uses_0 {
                if pbody_mask != 0 || lbody_mask != 0 {
                    let dummy = self.nbe.alloc_sort(Univ::ZERO);
                    env = self.v_push(env, dummy);
                } else {
                    env = None;
                }
            } else {
                let dom_val = self.v_delay_thinned(pdom, pdom_env, 0)?;
                let dom_val = if dom_val.tag(&self.nbe.bump) == ValTag::Thunk
                    && let Some(forced) = dom_val.as_thunk(&self.nbe.bump).force.get()
                {
                    forced
                } else {
                    dom_val
                };
                let level = min_level.max(dom_val.next_lvl(&self.nbe.bump));
                if level == u16::MAX {
                    return Err(Bail(line!()));
                }
                let local = self.intern_local(level, dom_val);
                min_level = level + 1;
                env = self.v_push(env, local);
            }
            ty = pbody;
            value = lbody;
        }
        let sort = self.v_infer(ty, env, 0, true)?;
        let univ = self.v_ensure_sort(sort)?;
        if theorem && !self.v_is_zero_univ(univ)? {
            return Err(Bail(line!()));
        }
        let expected = self.v_eval(ty, env, 0)?;
        let (val_node, val_closed) = self.arena.node_and_closed(value);
        if matches!(val_node, Node::Lam(..) | Node::Let(..)) {
            let val_env = if val_closed {
                None
            } else {
                self.v_thin_env(value, env)
            };
            return self.v_check_lam(value, val_env, val_closed, 0, expected);
        }
        let inferred = self.v_infer(value, env, 0, true)?;
        self.v_conv(inferred, expected)
    }

    #[inline]
    fn intern_local(&mut self, level: u16, dom_val: VPtr) -> VPtr {
        if let Some(&existing) = self.nbe.local_intern.get(&(level, dom_val)) {
            return existing;
        }
        let index = u32::try_from(self.nbe.local_types.len()).expect("local limit");
        self.nbe.local_types.push((dom_val, level + 1));
        let ptr = self
            .nbe
            .alloc_neu_local(index, level + 1, (std::ptr::null(), 0), &[]);
        self.nbe.local_intern.insert((level, dom_val), ptr);
        ptr
    }

    /// Check that a `Node::Lam` argument has type `expected` in a single pass
    /// by peeling matching `Lam` / `Pi` telescopes in lockstep, avoiding
    /// allocating `ValTag::Pi(typed=true)` closures and re-walking the lambda
    /// spine during `v_conv`.
    fn v_check_lam(
        &mut self,
        mut arg: ExprId,
        mut env: Env,
        arg_closed: bool,
        sub: u32,
        mut expected: VPtr,
    ) -> R<bool> {
        // Preserve DAG sharing if `arg` already has a cached checked type.
        if arg_closed {
            if sub == 0
                && let Some(cached) = self.v_get_checked_type(arg, true)
            {
                pcount(PC::CheckedTyHit, 1);
                return self.v_conv(cached, expected);
            }
        } else if let Some(cached) = self.nbe.get_open_type(arg, sub, env, true) {
            pcount(PC::OpenCheckedHit, 1);
            return self.v_conv(cached, expected);
        }
        let orig_arg = arg;
        let orig_env = env;
        let orig_expected = expected;
        self.v_enter()?;
        let res = (|| -> R<bool> {
            loop {
                match *self.arena.get(arg) {
                    Node::Let(lty, lval, lbody) => {
                        self.v_step()?;
                        let (_, ty_closed) = self.arena.node_and_closed(lty);
                        let ty_env = if ty_closed {
                            None
                        } else {
                            self.v_thin_env(lty, env)
                        };
                        let sort = self.v_infer_thinned(lty, ty_env, ty_closed, sub, true)?;
                        self.v_ensure_sort(sort)?;
                        let expected_val = self.v_eval_thinned(lty, ty_env, ty_closed, sub)?;
                        let (val_node, val_closed) = self.arena.node_and_closed(lval);
                        let val_is_checkable = matches!(val_node, Node::Lam(..) | Node::Let(..));
                        let val_env = if val_closed {
                            None
                        } else {
                            self.v_thin_env(lval, env)
                        };
                        let ok = if val_is_checkable {
                            self.v_check_lam(lval, val_env, val_closed, sub, expected_val)?
                        } else {
                            let actual =
                                self.v_infer_thinned(lval, val_env, val_closed, sub, true)?;
                            self.v_conv(actual, expected_val)?
                        };
                        if !ok {
                            return Ok(false);
                        }
                        let delayed = self.v_delay_thinned(lval, val_env, sub)?;
                        env = self.v_push(env, delayed);
                        arg = lbody;
                    }
                    Node::Lam(ldom, lbody) => {
                        self.v_step()?;
                        let (mut pdom, clo) = match self.v_ensure_pi(expected) {
                            Ok(pair) => pair,
                            Err(_) => return Ok(false),
                        };
                        if !clo.typed() {
                            let mut frame = SmallBuf::<VPtr, 16>::new();
                            let mut pbody = clo.body;
                            let clo_sub = clo.sub();
                            let mut min_level = expected
                                .next_lvl(&self.nbe.bump)
                                .max(env_next_lvl(&self.nbe.bump, env));
                            let mut cur_ldom = ldom;
                            let mut cur_lbody = lbody;
                            loop {
                                let (_, ldom_closed) = self.arena.node_and_closed(cur_ldom);
                                let ldom_env = if ldom_closed {
                                    None
                                } else {
                                    self.v_thin_env(cur_ldom, env)
                                };
                                let lsort = self.v_infer_thinned(
                                    cur_ldom,
                                    ldom_env,
                                    ldom_closed,
                                    sub,
                                    true,
                                )?;
                                self.v_ensure_sort(lsort)?;
                                let ldom_val = self.v_delay_thinned(cur_ldom, ldom_env, sub)?;
                                if !self.v_conv(ldom_val, pdom)? {
                                    return Ok(false);
                                }
                                let pdom_f = self.v_unwrap_forced(pdom);
                                let level = min_level.max(pdom_f.next_lvl(&self.nbe.bump));
                                if level == u16::MAX {
                                    return Err(Bail(line!()));
                                }
                                let local = self.intern_local(level, pdom_f);
                                min_level = level + 1;
                                env = self.v_push(env, local);
                                frame.push(local);
                                arg = cur_lbody;
                                if let (
                                    Node::Lam(next_ldom, next_lbody),
                                    Node::Pi(next_pdom, next_pbody),
                                ) = (*self.arena.get(arg), *self.arena.get(pbody))
                                {
                                    self.v_step()?;
                                    pdom = self.v_eval_in_frame(
                                        next_pdom,
                                        clo.env,
                                        frame.as_slice(),
                                        clo_sub,
                                    )?;
                                    pbody = next_pbody;
                                    cur_ldom = next_ldom;
                                    cur_lbody = next_lbody;
                                    continue;
                                }
                                expected = self.v_eval_in_frame(
                                    pbody,
                                    clo.env,
                                    frame.as_slice(),
                                    clo_sub,
                                )?;
                                break;
                            }
                        } else {
                            let (_, ldom_closed) = self.arena.node_and_closed(ldom);
                            let ldom_env = if ldom_closed {
                                None
                            } else {
                                self.v_thin_env(ldom, env)
                            };
                            let lsort =
                                self.v_infer_thinned(ldom, ldom_env, ldom_closed, sub, true)?;
                            self.v_ensure_sort(lsort)?;
                            let ldom_val = self.v_delay_thinned(ldom, ldom_env, sub)?;
                            if !self.v_conv(ldom_val, pdom)? {
                                return Ok(false);
                            }
                            let pdom_f = self.v_unwrap_forced(pdom);
                            let level = expected
                                .next_lvl(&self.nbe.bump)
                                .max(env_next_lvl(&self.nbe.bump, env))
                                .max(pdom_f.next_lvl(&self.nbe.bump));
                            if level == u16::MAX {
                                return Err(Bail(line!()));
                            }
                            let local = self.intern_local(level, pdom_f);
                            env = self.v_push(env, local);
                            arg = lbody;
                            expected = self.v_inst(clo, local)?;
                        }
                    }
                    _ => break,
                }
            }
            let actual = self.v_infer(arg, env, sub, true)?;
            self.v_conv(actual, expected)
        })();
        self.v_leave();
        if matches!(res, Ok(true))
            && orig_expected.next_lvl(&self.nbe.bump) <= env_next_lvl(&self.nbe.bump, orig_env)
        {
            if arg_closed {
                if sub == 0 {
                    self.v_insert_checked_type(orig_arg, orig_expected);
                }
            } else {
                self.nbe
                    .insert_open_type(orig_arg, sub, orig_env, orig_expected, true);
            }
        }
        res
    }

    /// Infer and check the universe sort of each constructor field in telescope
    /// `parameters ++ fields[..i]` using NbE. Returns `None` on bail so the
    /// caller can fall back to the substitution kernel.
    pub(super) fn nbe_ctor_field_sorts(
        &mut self,
        params: &[Name],
        parameters: &[ExprId],
        fields: &[ExprId],
    ) -> Option<Vec<Univ>> {
        if !enabled() || self.allow_unsafe || self.allow_partial {
            return None;
        }
        let decl_params = Params::from_names(params);
        self.nbe
            .start_declaration(self.arena.checkpoint(), self.order_limit, decl_params);
        let mut env: Env = None;
        let mut min_level: u16 = 0;
        for &param_dom in parameters {
            let dom_val = self.v_eval(param_dom, env, 0).ok()?;
            let dom_val = if dom_val.tag(&self.nbe.bump) == ValTag::Thunk
                && let Some(forced) = dom_val.as_thunk(&self.nbe.bump).force.get()
            {
                forced
            } else {
                dom_val
            };
            let level = min_level.max(dom_val.next_lvl(&self.nbe.bump));
            if level == u16::MAX {
                return None;
            }
            let local = if let Some(&existing) = self.nbe.local_intern.get(&(level, dom_val)) {
                existing
            } else {
                let index = u32::try_from(self.nbe.local_types.len()).expect("local limit");
                self.nbe.local_types.push((dom_val, level + 1));
                let ptr = self
                    .nbe
                    .alloc_neu_local(index, level + 1, (std::ptr::null(), 0), &[]);
                self.nbe.local_intern.insert((level, dom_val), ptr);
                ptr
            };
            min_level = level + 1;
            env = self.v_push(env, local);
        }
        let mut sorts = Vec::with_capacity(fields.len());
        for &field in fields {
            let sort_val = self.v_infer(field, env, 0, true).ok()?;
            let univ = self.v_ensure_sort(sort_val).ok()?;
            sorts.push(univ);
            let field_val = self.v_delay(field, env, 0).ok()?;
            let field_val = if field_val.tag(&self.nbe.bump) == ValTag::Thunk
                && let Some(forced) = field_val.as_thunk(&self.nbe.bump).force.get()
            {
                forced
            } else {
                field_val
            };
            let level = min_level.max(field_val.next_lvl(&self.nbe.bump));
            if level == u16::MAX {
                return None;
            }
            let local = if let Some(&existing) = self.nbe.local_intern.get(&(level, field_val)) {
                existing
            } else {
                let index = u32::try_from(self.nbe.local_types.len()).expect("local limit");
                self.nbe.local_types.push((field_val, level + 1));
                let ptr = self
                    .nbe
                    .alloc_neu_local(index, level + 1, (std::ptr::null(), 0), &[]);
                self.nbe.local_intern.insert((level, field_val), ptr);
                ptr
            };
            min_level = level + 1;
            env = self.v_push(env, local);
        }
        Some(sorts)
    }

    // ------------------------------------------------------------------
    // Values & environments

    #[inline]
    fn v_neu(&mut self, head: Head, args: &[VPtr]) -> VPtr {
        self.nbe.alloc_neu(head, 0, (std::ptr::null(), 0), args)
    }

    #[inline]
    fn v_push(&mut self, env: Env, value: VPtr) -> Env {
        self.nbe.push_env(env, value)
    }

    #[inline]
    fn v_lookup(&self, env: Env, mut index: usize) -> R<VPtr> {
        let mut cur = env.ok_or(Bail(line!()))?;
        loop {
            let mask = cur.mask(&self.nbe.bump);
            if mask != 0 {
                if (mask & ENV_WIDE_BIT) != 0 {
                    return cur.wide_lookup(&self.nbe.bump, index).ok_or(Bail(line!()));
                }
                if index >= 63 {
                    return Err(Bail(line!()));
                }
                let bit = 1u64 << index;
                if (mask & bit) == 0 {
                    return Err(Bail(line!()));
                }
                let slot = (mask & (bit - 1)).count_ones() as usize;
                return Ok(cur.sparse_val(&self.nbe.bump, slot));
            }
            let node = cur.as_cons(&self.nbe.bump);
            if index == 0 {
                return Ok(node.value);
            }
            if let Some(jump) = node.jump
                && index >= SKIP as usize
            {
                cur = jump;
                index -= SKIP as usize;
            } else {
                cur = node.rest.ok_or(Bail(line!()))?;
                index -= 1;
            }
        }
    }

    /// Bitmask of free de Bruijn variables `0..63` in `term` (bit 63 set if
    /// any free variable has index >= 63). Fast-paths via the 24-bit `bvar_mask`
    /// stored directly in `Arena::Entry` (O(1), 0 hash lookups for all terms
    /// with free bvars `< 23`).
    #[inline]
    fn v_free_bvars(&mut self, term: ExprId) -> u64 {
        let m = self.arena.bvar_mask(term);
        if (m & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
            return u64::from(m);
        }
        self.v_free_bvars_slow(term)
    }

    fn v_free_bvars_slow(&mut self, term: ExprId) -> u64 {
        const OVERFLOW: u64 = 1u64 << 63;
        if let Some(mask) = self.nbe.free_bvars_fast.get(&term) {
            return mask;
        }
        if let Some(&mask) = self.nbe.free_bvars.get(&term) {
            self.nbe.free_bvars_fast.insert(term, mask);
            return mask;
        }
        let (node, closed) = self.arena.node_and_closed(term);
        if closed {
            return 0;
        }
        let mask = match *node {
            Node::Bvar(bidx) => {
                if bidx < 63 {
                    1u64 << bidx
                } else {
                    OVERFLOW
                }
            }
            Node::App(f, a) => self.v_free_bvars(f) | self.v_free_bvars(a),
            Node::Lam(d, b) | Node::Pi(d, b) => {
                let dm = self.v_free_bvars(d);
                let bm = self.v_free_bvars(b);
                if (bm & OVERFLOW) != 0 {
                    OVERFLOW
                } else {
                    dm | (bm >> 1)
                }
            }
            Node::Let(t, v, b) => {
                let tm = self.v_free_bvars(t);
                let vm = self.v_free_bvars(v);
                let bm = self.v_free_bvars(b);
                if (bm & OVERFLOW) != 0 {
                    OVERFLOW
                } else {
                    tm | vm | (bm >> 1)
                }
            }
            Node::Proj(_, _, s) => self.v_free_bvars(s),
            Node::Sort(_)
            | Node::Const(..)
            | Node::Nat(_)
            | Node::String(_)
            | Node::Local(_)
            | Node::ErasedProof => 0,
        };
        self.nbe.free_bvars.insert(term, mask);
        self.nbe.free_bvars_fast.insert(term, mask);
        mask
    }

    /// Exact sorted free de Bruijn variable indices for terms referencing
    /// `bvar >= 63` (returns `None` only if an index exceeds `u16::MAX`).
    fn v_free_bvars_wide(&mut self, term: ExprId) -> Option<std::rc::Rc<[u16]>> {
        if let Some(cached) = self.nbe.wide_free_bvars.get(&term) {
            return Some(std::rc::Rc::clone(cached));
        }
        if self.nbe.wide_too_wide.contains(&term) {
            return None;
        }
        let result = self.v_free_bvars_wide_compute(term);
        if result.is_none() && (self.v_free_bvars(term) & ENV_WIDE_BIT) != 0 {
            self.nbe.wide_too_wide.insert(term);
        }
        result
    }

    fn v_free_bvars_wide_compute(&mut self, term: ExprId) -> Option<std::rc::Rc<[u16]>> {
        let m = self.v_free_bvars(term);
        if (m & ENV_WIDE_BIT) == 0 {
            let mut v = Vec::with_capacity(m.count_ones() as usize);
            let mut rem = m;
            while rem != 0 {
                v.push(rem.trailing_zeros() as u16);
                rem &= rem - 1;
            }
            let rc: std::rc::Rc<[u16]> = v.into();
            return Some(rc);
        }
        let merge_sorted = |a: &[u16], b: &[u16], shift_b: u16| -> Vec<u16> {
            let mut out = Vec::with_capacity(a.len() + b.len());
            let (mut i, mut j) = (0usize, 0usize);
            while j < b.len() && b[j] < shift_b {
                j += 1;
            }
            while i < a.len() && j < b.len() {
                let bv = b[j] - shift_b;
                if a[i] < bv {
                    out.push(a[i]);
                    i += 1;
                } else if bv < a[i] {
                    out.push(bv);
                    j += 1;
                } else {
                    out.push(a[i]);
                    i += 1;
                    j += 1;
                }
            }
            out.extend_from_slice(&a[i..]);
            while j < b.len() {
                out.push(b[j] - shift_b);
                j += 1;
            }
            out
        };
        let list: Vec<u16> = match *self.arena.get(term) {
            Node::Bvar(bidx) => vec![u16::try_from(bidx).ok()?],
            Node::App(f, a) => {
                let fa = self.v_free_bvars_wide(f)?;
                let aa = self.v_free_bvars_wide(a)?;
                merge_sorted(&fa, &aa, 0)
            }
            Node::Lam(d, b) | Node::Pi(d, b) => {
                let da = self.v_free_bvars_wide(d)?;
                let ba = self.v_free_bvars_wide(b)?;
                merge_sorted(&da, &ba, 1)
            }
            Node::Let(t, v, b) => {
                let ta = self.v_free_bvars_wide(t)?;
                let va = self.v_free_bvars_wide(v)?;
                let tv = merge_sorted(&ta, &va, 0);
                let ba = self.v_free_bvars_wide(b)?;
                merge_sorted(&tv, &ba, 1)
            }
            Node::Proj(_, _, s) => return self.v_free_bvars_wide(s),
            Node::Sort(_)
            | Node::Const(..)
            | Node::Nat(_)
            | Node::String(_)
            | Node::Local(_)
            | Node::ErasedProof => Vec::new(),
        };
        if list.len() > 256 {
            // Exact wide lists for very wide terms cost O(size) memory per
            // subterm (quadratic on deep terms like `app-lam`); callers fall
            // back to unthinned envs on `None`, matching the pre-wide-env
            // overflow behavior. Children above the threshold abort first,
            // so this stays O(threshold) work per node.
            return None;
        }
        let rc: std::rc::Rc<[u16]> = list.into();
        self.nbe.wide_free_bvars_bytes += rc.len() * std::mem::size_of::<u16>();
        self.nbe
            .wide_free_bvars
            .insert(term, std::rc::Rc::clone(&rc));
        Some(rc)
    }

    /// Whether `ep` has more than `limit` bindings (sparse heads count
    /// inline), in at most `limit + 1` steps: `cons_len` is a lower bound on the
    /// cons cells below a node (it wraps, so it only ever undercounts), and
    /// the walk stops once the limit is passed. Deep environments are exactly
    /// the ones asked about, and a full walk made each query O(depth).
    fn env_depth_exceeds(&self, ep: EnvPtr, limit: usize) -> bool {
        let mut depth = 0usize;
        let mut cur = ep;
        loop {
            let m = cur.mask(&self.nbe.bump);
            if m != 0 {
                let inline = if (m & ENV_WIDE_BIT) != 0 {
                    cur.wide_len(&self.nbe.bump)
                } else {
                    m.count_ones() as usize
                };
                return depth + inline > limit;
            }
            let node = cur.as_cons(&self.nbe.bump);
            if depth == limit || depth + usize::from(node.cons_len) > limit {
                return true;
            }
            depth += 1;
            match node.rest {
                Some(rest) => cur = rest,
                None => return false,
            }
        }
    }

    fn v_thin_env_wide(&mut self, term: ExprId, ep: EnvPtr) -> Env {
        if self.env_depth_exceeds(ep, 256) {
            // Computing exact wide free-variable lists and materializing a
            // wide env costs O(depth) walk + hash-consing per closure for
            // little sharing gain on deep envs (e.g. `app-lam`); the
            // unthinned env is correct (lookup by de Bruijn index is
            // unaffected), matching the pre-wide-env overflow behavior.
            return Some(ep);
        }
        let Some(idxs) = self.v_free_bvars_wide(term) else {
            return Some(ep);
        };
        if idxs.is_empty() {
            return None;
        }
        let cmask = ep.mask(&self.nbe.bump);
        if (cmask & ENV_WIDE_BIT) != 0 && ep.wide_slices(&self.nbe.bump).1 == &*idxs {
            return Some(ep);
        }
        let mut vals = SmallBuf::<VPtr, 32>::new();
        let mut cur = ep;
        let mut cur_offset = 0usize;
        for &w in idxs.iter() {
            let want = w as usize;
            loop {
                let m = cur.mask(&self.nbe.bump);
                if m != 0 {
                    let k = want - cur_offset;
                    if (m & ENV_WIDE_BIT) != 0 {
                        let Some(v) = cur.wide_lookup(&self.nbe.bump, k) else {
                            return Some(ep);
                        };
                        vals.push(v);
                        break;
                    }
                    if k >= 63 {
                        return Some(ep);
                    }
                    let bit = 1u64 << k;
                    if (m & bit) == 0 {
                        return Some(ep);
                    }
                    let slot = (m & (bit - 1)).count_ones() as usize;
                    vals.push(cur.sparse_val(&self.nbe.bump, slot));
                    break;
                }
                let node = cur.as_cons(&self.nbe.bump);
                if cur_offset == want {
                    vals.push(node.value);
                    break;
                }
                if want - cur_offset >= SKIP as usize
                    && let Some(jump) = node.jump
                {
                    cur = jump;
                    cur_offset += SKIP as usize;
                } else if let Some(rest) = node.rest {
                    cur = rest;
                    cur_offset += 1;
                } else {
                    return Some(ep);
                }
            }
        }
        Some(self.nbe.intern_wide_sparse_env(&idxs, vals.as_slice()))
    }

    /// Restrict `env` to a canonical hash-consed sparse environment containing
    /// only the free de Bruijn variables of `term`.
    #[inline]
    fn v_thin_env(&mut self, term: ExprId, env: Env) -> Env {
        const OVERFLOW: u64 = 1u64 << 63;
        let Some(ep) = env else {
            return None;
        };
        let mask = self.v_free_bvars(term);
        if mask == 0 {
            return None;
        }
        if (mask & OVERFLOW) != 0 {
            return self.v_thin_env_wide(term, ep);
        }
        let cmask = ep.mask(&self.nbe.bump);
        if cmask == mask {
            return env;
        }
        // Fast-path 1-variable and 2-variable masks without touching
        // `thin_cache` or walking `v_thin_env_slow`.
        if cmask == 0 {
            if mask == 1 {
                let v = ep.as_cons(&self.nbe.bump).value;
                return Some(self.nbe.intern_single_var_env(1, v));
            }
            if mask == 3 {
                let n0 = ep.as_cons(&self.nbe.bump);
                if let Some(rest) = n0.rest
                    && rest.mask(&self.nbe.bump) == 0
                {
                    let v1 = rest.as_cons(&self.nbe.bump).value;
                    return Some(self.nbe.intern_pair_var_env(3, n0.value, v1));
                }
            }
            if (mask & (mask - 1)) == 0 {
                // Any single-variable mask `1 << k` on an `EnvCons` chain:
                // walk directly to `k` and intern without touching `thin_cache`.
                let mut k = mask.trailing_zeros() as usize;
                let mut cur = ep;
                loop {
                    let m = cur.mask(&self.nbe.bump);
                    if m != 0 {
                        if (m & ENV_WIDE_BIT) != 0 {
                            if let Some(v) = cur.wide_lookup(&self.nbe.bump, k) {
                                return Some(self.nbe.intern_single_var_env(mask, v));
                            }
                            return Some(ep);
                        }
                        let bit = 1u64 << k;
                        if (m & bit) != 0 {
                            let slot = (m & (bit - 1)).count_ones() as usize;
                            let v = cur.sparse_val(&self.nbe.bump, slot);
                            return Some(self.nbe.intern_single_var_env(mask, v));
                        }
                        return Some(ep);
                    }
                    let node = cur.as_cons(&self.nbe.bump);
                    if k == 0 {
                        return Some(self.nbe.intern_single_var_env(mask, node.value));
                    }
                    if k >= SKIP as usize
                        && let Some(jump) = node.jump
                    {
                        cur = jump;
                        k -= SKIP as usize;
                    } else if let Some(rest) = node.rest {
                        cur = rest;
                        k -= 1;
                    } else {
                        return Some(ep);
                    }
                }
            }
        } else if (cmask & ENV_WIDE_BIT) == 0 && (cmask & mask) == mask {
            let pop = mask.count_ones();
            if pop == 1 {
                let slot = (cmask & (mask - 1)).count_ones() as usize;
                let v = ep.sparse_val(&self.nbe.bump, slot);
                return Some(self.nbe.intern_single_var_env(mask, v));
            }
            if pop == 2 {
                let b0 = mask & mask.wrapping_neg();
                let b1 = mask ^ b0;
                let s0 = (cmask & (b0 - 1)).count_ones() as usize;
                let s1 = (cmask & (b1 - 1)).count_ones() as usize;
                let base = unsafe {
                    ep.raw_ptr(&self.nbe.bump)
                        .add(std::mem::size_of::<EnvSparseHeader>()) as *const VPtr
                };
                let v0 = unsafe { *base.add(s0) };
                let v1 = unsafe { *base.add(s1) };
                return Some(self.nbe.intern_pair_var_env(mask, v0, v1));
            }
        }
        if mask <= u64::from(u32::MAX) {
            let m32 = mask as u32;
            if let Some(cached) = self.nbe.thin_cache.get(ep, m32) {
                return cached;
            }
            let out = self.v_thin_env_slow(ep, mask);
            self.nbe.thin_cache.insert(ep, m32, out);
            return out;
        }
        self.v_thin_env_slow(ep, mask)
    }

    fn v_thin_env_slow(&mut self, ep: EnvPtr, mask: u64) -> Env {
        let mut vals = [const { MaybeUninit::<VPtr>::uninit() }; 64];
        let mut count = 0usize;
        let mut rem = mask;
        let mut cur = ep;
        while rem != 0 {
            let raw = cur.raw_ptr(&self.nbe.bump);
            let cmask = unsafe { *(raw as *const u64) };
            if cmask != 0 {
                if (cmask & ENV_WIDE_BIT) != 0 {
                    while rem != 0 {
                        let k = rem.trailing_zeros() as usize;
                        let Some(v) = cur.wide_lookup(&self.nbe.bump, k) else {
                            return Some(ep);
                        };
                        vals[count].write(v);
                        count += 1;
                        rem &= rem - 1;
                    }
                    break;
                }
                if (cmask & rem) != rem {
                    return Some(ep);
                }
                let base = unsafe {
                    raw.add(std::mem::size_of::<EnvSparseHeader>()) as *const VPtr
                };
                while rem != 0 {
                    let bit = rem & rem.wrapping_neg();
                    let slot = (cmask & (bit - 1)).count_ones() as usize;
                    vals[count].write(unsafe { *base.add(slot) });
                    count += 1;
                    rem ^= bit;
                }
                break;
            }
            let node = unsafe { &*(raw as *const EnvCons) };
            if let Some(jump) = node.jump
                && rem.trailing_zeros() >= u32::from(SKIP)
            {
                cur = jump;
                rem >>= SKIP;
                continue;
            }
            if (rem & 1) != 0 {
                vals[count].write(node.value);
                count += 1;
            }
            rem >>= 1;
            if rem == 0 {
                break;
            }
            let Some(next) = node.rest else {
                return Some(ep);
            };
            cur = next;
        }
        let slice = unsafe { std::slice::from_raw_parts(vals.as_ptr() as *const VPtr, count) };
        Some(self.nbe.intern_sparse_env(mask, slice))
    }

    /// Run `f` under a canonical local variable at the minimal fresh level
    /// `>= min_level` (strictly greater than all local levels in the operands
    /// and in `ty`), with immutable type `ty`.
    #[inline]
    fn v_with_local<T>(
        &mut self,
        min_level: u16,
        ty: VPtr,
        f: impl FnOnce(&mut Self, VPtr) -> R<T>,
    ) -> R<T> {
        let ty = if ty.tag(&self.nbe.bump) == ValTag::Thunk
            && let Some(forced) = ty.as_thunk(&self.nbe.bump).force.get()
        {
            forced
        } else {
            ty
        };
        let level = min_level.max(ty.next_lvl(&self.nbe.bump));
        if level == u16::MAX {
            return Err(Bail(line!()));
        }
        let local = if let Some(&existing) = self.nbe.local_intern.get(&(level, ty)) {
            existing
        } else {
            let index = u32::try_from(self.nbe.local_types.len()).expect("local limit");
            self.nbe.local_types.push((ty, level + 1));
            let ptr = self
                .nbe
                .alloc_neu_local(index, level + 1, (std::ptr::null(), 0), &[]);
            self.nbe.local_intern.insert((level, ty), ptr);
            ptr
        };
        f(self, local)
    }

    #[inline]
    fn v_step(&mut self) -> R<()> {
        self.nbe.steps += 1;
        if self.nbe.steps > self.nbe.step_cap {
            if self.nbe.step_cap < self.nbe.hard_step_limit {
                self.nbe.soft_bails += 1;
                return Err(Bail(SOFT_BAIL_LINE));
            }
            return Err(Bail(line!()));
        }
        if (self.nbe.steps & 4095) == 0 {
            if self.nbe.race.is_some() {
                self.v_race_tick()?;
            }
            if self.nbe.bump.total_bytes > self.nbe.bump_decl_limit {
                return Err(Bail(line!()));
            }
        }
        Ok(())
    }

    #[inline]
    fn v_enter(&mut self) -> R<()> {
        self.nbe.depth += 1;
        if self.nbe.depth > DEPTH_LIMIT {
            self.nbe.depth -= 1;
            return Err(Bail(line!()));
        }
        Ok(())
    }

    #[inline]
    fn v_leave(&mut self) {
        self.nbe.depth -= 1;
    }

    // ------------------------------------------------------------------
    // Universe substitutions

    /// The substitution of a constant's universe parameters by `levels`.
    #[inline]
    fn v_sub_for_params(&mut self, params: Params, levels: Levels) -> R<u32> {
        if levels.is_empty() {
            return Ok(0);
        }
        if let Some(id) = self.nbe.sub_fast.get(&(params, levels)) {
            return Ok(id);
        }
        self.v_sub_for_params_slow(params, levels)
    }

    fn v_sub_for_params_slow(&mut self, params: Params, levels: Levels) -> R<u32> {
        if let Some(&id) = self.nbe.sub_ids.get(&(params, levels)) {
            self.nbe.sub_fast.insert((params, levels), id);
            return Ok(id);
        }
        let pslice = params.as_slice();
        let lslice = levels.as_slice();
        if pslice.len() != lslice.len() {
            return Err(Bail(line!()));
        }
        if pslice
            .iter()
            .zip(lslice.iter())
            .all(|(&p, &l)| l.has_param() && matches!(l.node(), LevelNode::Param(n) if n == p))
        {
            self.nbe.sub_ids.insert((params, levels), 0);
            self.nbe.sub_fast.insert((params, levels), 0);
            return Ok(0);
        }
        if self.nbe.subs.len() >= 16_384 {
            return Err(Bail(line!()));
        }
        let id = self.nbe.subs.len() as u32;
        self.nbe.subs.push(Sub { params, levels });
        self.nbe.sub_ids.insert((params, levels), id);
        self.nbe.sub_fast.insert((params, levels), id);
        Ok(id)
    }

    #[inline]
    fn nbe_record_order(&self, order: u32) {
        if order > self.nbe.max_const_order.get() {
            self.nbe.max_const_order.set(order);
        }
    }

    #[inline]
    fn nbe_fast_const(&self, name: Name) -> Option<&super::FastConst> {
        match self.fast_const(name) {
            Some(fc) => {
                self.nbe_record_order(fc.order);
                Some(fc)
            }
            None => {
                self.nbe.max_const_order.set(u32::MAX);
                None
            }
        }
    }

    #[inline]
    fn nbe_visible_constant(&self, name: &Name) -> Option<&super::Constant> {
        match self.visible_constant(name) {
            Some(c) => {
                self.nbe_record_order(c.order);
                Some(c)
            }
            None => {
                self.nbe.max_const_order.set(u32::MAX);
                None
            }
        }
    }

    #[inline]
    fn nbe_has_nat(&mut self) -> bool {
        if self.has_nat() {
            let nat = self.nbe.known_names.nat();
            let _ = self.nbe_fast_const(nat);
            true
        } else {
            self.nbe.max_const_order.set(u32::MAX);
            false
        }
    }

    #[inline]
    fn v_sub_for(&mut self, name: Name, levels: Levels) -> R<u32> {
        if levels.is_empty() {
            return Ok(0);
        }
        let params = self.nbe_fast_const(name).ok_or(Bail(line!()))?.params;
        self.v_sub_for_params(params, levels)
    }

    #[inline(always)]
    fn v_subst_univ(&mut self, univ: Univ, sub: u32) -> Univ {
        if sub == 0 || !univ.has_param() {
            return univ;
        }
        if let Some(result) = self.nbe.univ_fast.get(&(univ, sub)) {
            return result;
        }
        self.v_subst_univ_slow(univ, sub)
    }

    #[cold]
    fn v_subst_univ_slow(&mut self, univ: Univ, sub: u32) -> Univ {
        if let Some(&result) = self.nbe.univ_cache.get(&(univ, sub)) {
            self.nbe.univ_fast.insert((univ, sub), result);
            return result;
        }
        let entry = self.nbe.subs[sub as usize];
        let params = entry.params.as_slice();
        let level_slice = entry.levels.as_slice();
        let result = univ.substitute(&|name| {
            params
                .iter()
                .position(|&param| param == name)
                .map_or_else(|| Univ::param(name), |i| level_slice[i])
        });
        self.nbe.univ_cache.insert((univ, sub), result);
        self.nbe.univ_fast.insert((univ, sub), result);
        result
    }

    #[inline(always)]
    fn v_subst_levels(&mut self, levels: Levels, sub: u32) -> Levels {
        if sub == 0 || !levels.has_param() {
            return levels;
        }
        if let Some(result) = self.nbe.levels_fast.get(&(levels, sub)) {
            return result;
        }
        self.v_subst_levels_slow(levels, sub)
    }

    #[cold]
    fn v_subst_levels_slow(&mut self, levels: Levels, sub: u32) -> Levels {
        if let Some(&result) = self.nbe.levels_cache.get(&(levels, sub)) {
            self.nbe.levels_fast.insert((levels, sub), result);
            return result;
        }
        let entry = self.nbe.subs[sub as usize];
        let params = entry.params.as_slice();
        let level_slice = entry.levels.as_slice();
        let in_slice = levels.as_slice();
        let result = if in_slice.len() == params.len()
            && in_slice
                .iter()
                .zip(params.iter())
                .all(|(&l, &p)| l.has_param() && matches!(l.node(), LevelNode::Param(n) if n == p))
        {
            entry.levels
        } else {
            let mut substituted = SmallBuf::<Univ, 8>::new();
            for &level in in_slice {
                let s = if !level.has_param() {
                    level
                } else if let LevelNode::Param(name) = level.node() {
                    params
                        .iter()
                        .position(|&param| param == name)
                        .map_or(level, |i| level_slice[i])
                } else {
                    level.substitute(&|name| {
                        params
                            .iter()
                            .position(|&param| param == name)
                            .map_or_else(|| Univ::param(name), |i| level_slice[i])
                    })
                };
                substituted.push(s);
            }
            let out_slice = substituted.as_slice();
            if out_slice == level_slice {
                entry.levels
            } else if out_slice == in_slice {
                levels
            } else {
                Levels::from_univs(out_slice)
            }
        };
        self.nbe.levels_cache.insert((levels, sub), result);
        self.nbe.levels_fast.insert((levels, sub), result);
        result
    }

    #[inline]
    fn v_validate_levels(&mut self, levels: Levels) -> R<()> {
        if !levels.has_param() || self.nbe.validated_levels.get(&levels).is_some() {
            return Ok(());
        }
        for level in levels.iter() {
            self.validate_level(*level, 0).map_err(|_| Bail(line!()))?;
        }
        self.nbe.validated_levels.insert(levels, ());
        Ok(())
    }

    // ------------------------------------------------------------------
    // Evaluation

    /// The value of a delayed term (any other value is itself).
    #[inline]
    fn v_force(&mut self, value: VPtr) -> R<VPtr> {
        if value.tag(&self.nbe.bump) != ValTag::Thunk {
            return Ok(value);
        }
        let thunk = value.as_thunk(&self.nbe.bump);
        if let Some(forced) = thunk.force.get() {
            pcount(PC::ForceHit, 1);
            return Ok(forced);
        }
        self.v_force_slow(value)
    }

    /// Only for scheduling speculative work. `v_step` still charges every step
    /// against the declaration and conversion limits.
    #[inline]
    fn v_conversion_steps(&self) -> u64 {
        self.nbe.steps - self.nbe.forcing_steps
    }

    /// Run `f`, a computation whose result is memoized (forcing a thunk, or
    /// a value to weak-head normal form), counting its steps as forcing.
    /// Conversions do not count forcing towards their own work: it makes
    /// progress that every later use shares.
    #[inline(always)]
    fn v_forcing<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let (steps, forcing) = (self.nbe.steps, self.nbe.forcing_steps);
        let result = f(self);
        self.nbe.forcing_steps = forcing + (self.nbe.steps - steps);
        result
    }

    #[inline(never)]
    fn v_force_slow(&mut self, value: VPtr) -> R<VPtr> {
        pcount(PC::ForceMiss, 1);
        let thunk = value.as_thunk(&self.nbe.bump);
        let (term, raw_env, sub, unthinned) = (thunk.term, thunk.env, thunk.sub, thunk.unthinned);
        let env = if unthinned != 0 {
            self.v_thin_env(term, raw_env)
        } else {
            raw_env
        };
        let mut forced = if env.is_none()
            && let Some(cached) = self.nbe.closed_values.get(&(term, sub))
        {
            pcount(PC::ClosedValHit, 1);
            cached
        } else if unthinned != 0
            && env.is_some()
            && let Some(entry) = self.nbe.get_open_value(term, sub, env)
            && let cached = self.v_unwrap_forced(entry)
            && cached.tag(&self.nbe.bump) != ValTag::Thunk
        {
            pcount(PC::OpenValHit, 1);
            cached
        } else {
            self.v_enter()?;
            let res = self.v_forcing(|this| this.v_eval_uncached(term, env, sub));
            self.v_leave();
            let mut val = res?;
            while val.tag(&self.nbe.bump) == ValTag::Thunk {
                val = self.v_force(val)?;
            }
            if env.is_none() {
                self.nbe.closed_values.insert((term, sub), val);
            } else if unthinned != 0 {
                // Regular thunks are already in open_values. Their force cell
                // is the memo, so replacing the entry would just re-probe it.
                self.nbe.insert_open_value(term, sub, env, val);
            }
            val
        };
        while forced.tag(&self.nbe.bump) == ValTag::Thunk {
            forced = self.v_force(forced)?;
        }
        thunk.force.set(Some(forced));
        Ok(forced)
    }

    /// Delay a proof argument of a `Const` application without thinning or
    /// hashing into `open_values`: proof arguments are skipped by `v_same` and
    /// `v_args_eq`, and if ever forced, `v_force_slow` thins lazily.
    #[inline(always)]
    fn v_delay_proof(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        let (node, closed, has_univ) = self.arena.node_closed_univ(term);
        let sub = if has_univ { sub } else { 0 };
        if let Node::Bvar(index) = *node {
            return self.v_lookup(env, index);
        }
        let env = if closed { None } else { env };
        Ok(self.nbe.alloc_thunk_unthinned(env, sub, term))
    }

    /// A term's value, evaluated only when needed.
    #[inline(always)]
    fn v_delay(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        self.v_delay_inner::<false>(term, env, sub)
    }

    #[inline]
    fn v_delay_thinned(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        self.v_delay_inner::<true>(term, env, sub)
    }

    #[inline(always)]
    fn v_delay_inner<const THINNED: bool>(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        match *self.arena.get(term) {
            Node::Bvar(index) => return self.v_lookup(env, index),
            Node::Sort(univ) => {
                let univ = self.v_subst_univ(univ, sub);
                return Ok(self.nbe.alloc_sort(univ));
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                return Ok(self.nbe.alloc_const_atom(name, levels));
            }
            Node::Nat(_) | Node::String(_) => {
                return self.v_eval_atom(term);
            }
            _ => {}
        }
        let (_, closed, has_univ) = self.arena.node_closed_univ(term);
        let sub = if has_univ { sub } else { 0 };
        if closed {
            if let Some(value) = self.nbe.closed_values.get(&(term, sub)) {
                pcount(PC::ClosedValHit, 1);
                return Ok(value);
            }
            pcount(PC::ClosedValMiss, 1);
            return Ok(self.nbe.get_or_alloc_thunk(term, sub, None));
        }
        let env = if THINNED { env } else { self.v_thin_env(term, env) };
        Ok(self.nbe.get_or_alloc_thunk(term, sub, env))
    }

    fn v_eval_atom(&mut self, term: ExprId) -> R<VPtr> {
        match self.arena.get(term) {
            Node::Nat(n) => {
                if let Some(small) = n.to_u64() {
                    Ok(self.nbe.alloc_nat_small(small))
                } else {
                    let id = self.nbe.nats.input(term, &self.arena);
                    Ok(self.nbe.alloc_nat_big(id))
                }
            }
            Node::String(_) => Ok(self.nbe.alloc_str(term)),
            _ => Err(Bail(line!())),
        }
    }

    fn v_eval(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        // Fast-path trivial leaf nodes before probing any cache table.
        match *self.arena.get(term) {
            Node::Bvar(index) => return self.v_lookup(env, index),
            Node::Sort(univ) => {
                let univ = self.v_subst_univ(univ, sub);
                return Ok(self.nbe.alloc_sort(univ));
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                return Ok(self.nbe.alloc_const_atom(name, levels));
            }
            Node::Nat(_) | Node::String(_) => return self.v_eval_atom(term),
            _ => {}
        }
        let (_, closed, has_univ) = self.arena.node_closed_univ(term);
        let sub = if has_univ { sub } else { 0 };
        let env = if closed { None } else { self.v_thin_env(term, env) };
        self.v_eval_thinned(term, env, closed, sub)
    }

    fn v_eval_thinned(&mut self, term: ExprId, env: Env, closed: bool, sub: u32) -> R<VPtr> {
        let mut existing_thunk: Option<VPtr> = None;
        if closed {
            if let Some(value) = self.nbe.closed_values.get(&(term, sub)) {
                pcount(PC::ClosedValHit, 1);
                return Ok(value);
            }
            pcount(PC::ClosedValMiss, 1);
        } else if let Some(value) = self.nbe.get_open_value(term, sub, env) {
            if value.tag(&self.nbe.bump) != ValTag::Thunk {
                pcount(PC::OpenValHit, 1);
                return Ok(value);
            }
            if let Some(forced) = value.as_thunk(&self.nbe.bump).force.get() {
                pcount(PC::OpenValHit, 1);
                return Ok(forced);
            }
            existing_thunk = Some(value);
            pcount(PC::OpenValMiss, 1);
        } else {
            pcount(PC::OpenValMiss, 1);
        }
        self.v_enter()?;
        let result = self.v_eval_uncached(term, env, sub);
        self.v_leave();
        let value = result?;
        if let Some(thunk) = existing_thunk {
            let mut forced = value;
            while forced.tag(&self.nbe.bump) == ValTag::Thunk {
                forced = self.v_force(forced)?;
            }
            thunk.as_thunk(&self.nbe.bump).force.set(Some(forced));
            return Ok(forced);
        }
        if closed {
            self.nbe.closed_values.insert((term, sub), value);
        } else {
            self.nbe.insert_open_value(term, sub, env, value);
        }
        Ok(value)
    }

    fn v_eval_uncached(&mut self, term: ExprId, env: Env, sub: u32) -> R<VPtr> {
        self.v_step()?;
        match *self.arena.get(term) {
            Node::Bvar(index) => self.v_lookup(env, index),
            Node::Sort(univ) => {
                let univ = self.v_subst_univ(univ, sub);
                Ok(self.nbe.alloc_sort(univ))
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                Ok(self.nbe.alloc_const_atom(name, levels))
            }
            Node::App(..) => {
                let mut args = SmallBuf::<ExprId, 16>::new();
                let mut head = term;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    args.push(arg);
                    head = fun;
                }
                let head_node = *self.arena.get(head);
                if let Node::Const(name, levels) = head_node {
                    let levels = self.v_subst_levels(levels, sub);
                    let n = args.as_slice().len();
                    let proof_mask = if n <= 63 {
                        self.v_proof_args_63_readonly(name)
                    } else {
                        0
                    };
                    let mut values = SmallBuf::<VPtr, 16>::new();
                    for (i, &arg) in args.as_slice().iter().rev().enumerate() {
                        let v = if proof_mask != 0 && (proof_mask & (1u64 << i)) != 0 {
                            self.v_delay_proof(arg, env, sub)?
                        } else {
                            self.v_delay(arg, env, sub)?
                        };
                        values.push(v);
                    }
                    return Ok(self.nbe.alloc_neu_const(
                        name,
                        levels,
                        0,
                        (std::ptr::null(), 0),
                        values.as_slice(),
                    ));
                }
                let mut values = SmallBuf::<VPtr, 16>::new();
                for &arg in args.as_slice().iter().rev() {
                    values.push(self.v_delay(arg, env, sub)?);
                }
                let head = match head_node {
                    Node::Bvar(idx) => self.v_lookup(env, idx)?,
                    _ => self.v_eval(head, env, sub)?,
                };
                self.v_apply(head, values.as_slice())
            }
            Node::Lam(domain, body) => {
                let domain = self.v_delay(domain, env, sub)?;
                Ok(self
                    .nbe
                    .alloc_binder(ValTag::Lam, domain, Clo::new(env, body, sub, false)))
            }
            Node::Pi(domain, body) => {
                let domain = self.v_delay(domain, env, sub)?;
                Ok(self
                    .nbe
                    .alloc_binder(ValTag::Pi, domain, Clo::new(env, body, sub, false)))
            }
            Node::Let(_, value, body) => {
                let value = self.v_delay(value, env, sub)?;
                let env = self.v_push(env, value);
                self.v_eval(body, env, sub)
            }
            Node::Proj(name, index, value) => {
                let value = self.v_delay(value, env, sub)?;
                Ok(self.v_neu(Head::Proj(name, index, value), &[]))
            }
            Node::Nat(_) | Node::String(_) => self.v_eval_atom(term),
            Node::Local(_) | Node::ErasedProof => Err(Bail(line!())),
        }
    }

    /// Instantiate a closure with a value.
    #[inline]
    fn v_inst(&mut self, clo: Clo, arg: VPtr) -> R<VPtr> {
        let env = self.v_push(clo.env, arg);
        if clo.typed() {
            self.v_infer(clo.body, env, clo.sub(), false)
        } else {
            self.v_eval(clo.body, env, clo.sub())
        }
    }

    #[inline]
    fn v_frame_lookup(&self, base: Env, frame: &[VPtr], index: usize) -> R<VPtr> {
        if index < frame.len() {
            Ok(frame[frame.len() - 1 - index])
        } else {
            self.v_lookup(base, index - frame.len())
        }
    }

    fn v_materialize_frame_wide(&mut self, term: ExprId, base: Env, frame: &[VPtr]) -> Env {
        let push_all = |this: &mut Self| {
            let mut env = base;
            for &v in frame {
                env = this.v_push(env, v);
            }
            env
        };
        if frame.len() > 256 {
            // See `v_thin_env_wide`: avoid exact wide free-variable lists and
            // wide materialization for deep frames; the Cons chain is correct.
            return push_all(self);
        }
        let Some(idxs) = self.v_free_bvars_wide(term) else {
            return push_all(self);
        };
        if idxs.is_empty() {
            return None;
        }
        let flen = frame.len();
        let mut vals = SmallBuf::<VPtr, 32>::new();
        let mut pos = 0usize;
        while pos < idxs.len() && (idxs[pos] as usize) < flen {
            vals.push(frame[flen - 1 - (idxs[pos] as usize)]);
            pos += 1;
        }
        if pos < idxs.len() {
            let Some(mut cur) = base else {
                return push_all(self);
            };
            let mut cur_offset = flen;
            for &w in &idxs[pos..] {
                let want = w as usize;
                loop {
                    let m = cur.mask(&self.nbe.bump);
                    if m != 0 {
                        let k = want - cur_offset;
                        if (m & ENV_WIDE_BIT) != 0 {
                            let Some(v) = cur.wide_lookup(&self.nbe.bump, k) else {
                                return push_all(self);
                            };
                            vals.push(v);
                            break;
                        }
                        if k >= 63 {
                            return push_all(self);
                        }
                        let bit = 1u64 << k;
                        if (m & bit) == 0 {
                            return push_all(self);
                        }
                        let slot = (m & (bit - 1)).count_ones() as usize;
                        vals.push(cur.sparse_val(&self.nbe.bump, slot));
                        break;
                    }
                    let node = cur.as_cons(&self.nbe.bump);
                    if cur_offset == want {
                        vals.push(node.value);
                        break;
                    }
                    if want - cur_offset >= SKIP as usize
                        && let Some(jump) = node.jump
                    {
                        cur = jump;
                        cur_offset += SKIP as usize;
                    } else if let Some(rest) = node.rest {
                        cur = rest;
                        cur_offset += 1;
                    } else {
                        return push_all(self);
                    }
                }
            }
        }
        Some(self.nbe.intern_wide_sparse_env(&idxs, vals.as_slice()))
    }

    /// Materialize the live bindings of `(base, frame)` referenced by `term`
    /// directly into a canonical `EnvSparse`, avoiding intermediate `EnvCons`.
    fn v_materialize_frame(&mut self, term: ExprId, base: Env, frame: &[VPtr]) -> Env {
        const OVERFLOW: u64 = 1u64 << 63;
        if frame.is_empty() {
            return base;
        }
        let mask = self.v_free_bvars(term);
        if mask == 0 {
            return None;
        }
        if (mask & OVERFLOW) != 0 {
            return self.v_materialize_frame_wide(term, base, frame);
        }
        let flen = frame.len();
        let frame_mask = if flen >= 64 { !0u64 } else { (1u64 << flen) - 1 };
        if (mask & !frame_mask) == 0 {
            let pop = mask.count_ones();
            if pop == 1 {
                let k = mask.trailing_zeros() as usize;
                return Some(self.nbe.intern_single_var_env(mask, frame[flen - 1 - k]));
            }
            if pop == 2 {
                let k0 = mask.trailing_zeros() as usize;
                let k1 = (mask & (mask - 1)).trailing_zeros() as usize;
                return Some(self.nbe.intern_pair_var_env(
                    mask,
                    frame[flen - 1 - k0],
                    frame[flen - 1 - k1],
                ));
            }
        }
        let mut vals = [const { MaybeUninit::<VPtr>::uninit() }; 64];
        let mut count = 0usize;
        let mut in_frame = mask & frame_mask;
        while in_frame != 0 {
            let k = in_frame.trailing_zeros() as usize;
            vals[count].write(frame[flen - 1 - k]);
            count += 1;
            in_frame &= in_frame - 1;
        }
        let mut rem = if flen >= 64 { 0 } else { mask >> flen };
        if rem != 0 {
            let Some(mut cur) = base else {
                let mut env = base;
                for &v in frame {
                    env = self.v_push(env, v);
                }
                return env;
            };
            while rem != 0 {
                let raw = cur.raw_ptr(&self.nbe.bump);
                let cmask = unsafe { *(raw as *const u64) };
                if cmask != 0 {
                    if (cmask & ENV_WIDE_BIT) != 0 {
                        while rem != 0 {
                            let k = rem.trailing_zeros() as usize;
                            let Some(v) = cur.wide_lookup(&self.nbe.bump, k) else {
                                let mut env = base;
                                for &v in frame {
                                    env = self.v_push(env, v);
                                }
                                return env;
                            };
                            vals[count].write(v);
                            count += 1;
                            rem &= rem - 1;
                        }
                        break;
                    }
                    if (cmask & rem) != rem {
                        let mut env = base;
                        for &v in frame {
                            env = self.v_push(env, v);
                        }
                        return env;
                    }
                    let base_ptr = unsafe {
                        raw.add(std::mem::size_of::<EnvSparseHeader>()) as *const VPtr
                    };
                    while rem != 0 {
                        let bit = rem & rem.wrapping_neg();
                        let slot = (cmask & (bit - 1)).count_ones() as usize;
                        vals[count].write(unsafe { *base_ptr.add(slot) });
                        count += 1;
                        rem ^= bit;
                    }
                    break;
                }
                let node = unsafe { &*(raw as *const EnvCons) };
                if let Some(jump) = node.jump
                    && rem.trailing_zeros() >= u32::from(SKIP)
                {
                    cur = jump;
                    rem >>= SKIP;
                    continue;
                }
                if (rem & 1) != 0 {
                    vals[count].write(node.value);
                    count += 1;
                }
                rem >>= 1;
                if rem == 0 {
                    break;
                }
                let Some(next) = node.rest else {
                    let mut env = base;
                    for &v in frame {
                        env = self.v_push(env, v);
                    }
                    return env;
                };
                cur = next;
            }
        }
        let slice = unsafe { std::slice::from_raw_parts(vals.as_ptr() as *const VPtr, count) };
        Some(self.nbe.intern_sparse_env(mask, slice))
    }

    #[inline]
    fn v_eval_in_frame(&mut self, term: ExprId, base: Env, frame: &[VPtr], sub: u32) -> R<VPtr> {
        let node = *self.arena.get(term);
        match node {
            Node::Bvar(index) => return self.v_frame_lookup(base, frame, index),
            Node::Sort(univ) => {
                let univ = self.v_subst_univ(univ, sub);
                return Ok(self.nbe.alloc_sort(univ));
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                return Ok(self.nbe.alloc_const_atom(name, levels));
            }
            Node::Nat(_) | Node::String(_) => return self.v_eval_atom(term),
            _ => {}
        }
        let (_, closed, has_univ) = self.arena.node_closed_univ(term);
        let sub = if has_univ { sub } else { 0 };
        match node {
            Node::App(..) if !closed => {
                // Fast-path application spines whose arguments are leaves or
                // closed terms (e.g. `Eq (List Nat) xs ys`, `LE.le Nat inst x y`,
                // `HAdd.hAdd Nat Nat Nat inst x y`) directly against `(base, frame)`
                // without materializing a `SparseEnv` or probing `open_values`.
                let mut args = SmallBuf::<ExprId, 16>::new();
                let mut head = term;
                let mut all_fast = true;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    // Only a bound variable can be an open leaf.
                    if !matches!(self.arena.get(arg), Node::Bvar(_))
                        && !self.arena.node_and_closed(arg).1
                    {
                        all_fast = false;
                        break;
                    }
                    args.push(arg);
                    head = fun;
                }
                if all_fast {
                    let (hnode, hclosed) = self.arena.node_and_closed(head);
                    if matches!(*hnode, Node::Const(..) | Node::Bvar(_)) || hclosed {
                        let head_node = *hnode;
                        let mut values = SmallBuf::<VPtr, 16>::new();
                        for &arg in args.as_slice().iter().rev() {
                            let v = match *self.arena.get(arg) {
                                Node::Bvar(idx) => self.v_frame_lookup(base, frame, idx)?,
                                Node::Sort(univ) => {
                                    let univ = self.v_subst_univ(univ, sub);
                                    self.nbe.alloc_sort(univ)
                                }
                                Node::Const(name, levels) => {
                                    let levels = self.v_subst_levels(levels, sub);
                                    self.nbe.alloc_const_atom(name, levels)
                                }
                                Node::Nat(_) | Node::String(_) => self.v_eval_atom(arg)?,
                                _ => {
                                    let asub = if self.arena.has_univ_param(arg) { sub } else { 0 };
                                    if let Some(cached) = self.nbe.closed_values.get(&(arg, asub)) {
                                        pcount(PC::ClosedValHit, 1);
                                        cached
                                    } else {
                                        pcount(PC::ClosedValMiss, 1);
                                        self.nbe.get_or_alloc_thunk(arg, asub, None)
                                    }
                                }
                            };
                            values.push(v);
                        }
                        return match head_node {
                            Node::Const(name, levels) => {
                                let levels = self.v_subst_levels(levels, sub);
                                Ok(self.nbe.alloc_neu_const(
                                    name,
                                    levels,
                                    0,
                                    (std::ptr::null(), 0),
                                    values.as_slice(),
                                ))
                            }
                            Node::Bvar(idx) => {
                                let head_val = self.v_frame_lookup(base, frame, idx)?;
                                self.v_apply(head_val, values.as_slice())
                            }
                            _ => {
                                let head_val = self.v_eval(head, None, sub)?;
                                self.v_apply(head_val, values.as_slice())
                            }
                        };
                    }
                }
            }
            _ => {}
        }
        let env = if closed {
            None
        } else {
            self.v_materialize_frame(term, base, frame)
        };
        self.v_eval_thinned(term, env, closed, sub)
    }

    fn v_apply(&mut self, mut fun: VPtr, args: &[VPtr]) -> R<VPtr> {
        let mut index = 0;
        while index < args.len() {
            fun = self.v_force(fun)?;
            match fun.tag(&self.nbe.bump) {
                ValTag::Lam => {
                    let (_, clo) = fun.binder_clo(&self.nbe.bump);
                    if !clo.typed() {
                        let start = index;
                        let mut body = clo.body;
                        let clo_sub = clo.sub();
                        loop {
                            index += 1;
                            if index < args.len()
                                && let Node::Lam(_, next_body) = *self.arena.get(body)
                            {
                                body = next_body;
                                continue;
                            }
                            fun = self.v_eval_in_frame(body, clo.env, &args[start..index], clo_sub)?;
                            break;
                        }
                    } else {
                        fun = self.v_inst(clo, args[index])?;
                        index += 1;
                    }
                }
                ValTag::NeuLocal | ValTag::NeuConst | ValTag::NeuProj => {
                    let Some((head, old_ptr, old_len)) = fun.neu_parts(&self.nbe.bump) else {
                        return Err(Bail(line!()));
                    };
                    return Ok(self.nbe.alloc_neu(
                        head,
                        fun.next_lvl(&self.nbe.bump),
                        (old_ptr, old_len),
                        &args[index..],
                    ));
                }
                _ => return Err(Bail(line!())),
            }
        }
        Ok(fun)
    }

    /// Apply `fun` to a slice of arguments stored directly inside a neutral `src`.
    #[inline]
    fn v_apply_neu_range(&mut self, fun: VPtr, src: VPtr, start: usize, end: usize) -> R<VPtr> {
        if start >= end {
            return Ok(fun);
        }
        let (ptr, len) = src.neu_args_ptr_len(&self.nbe.bump);
        debug_assert!(end <= len);
        // Safety: bump-allocated slices stay pinned for the entire declaration.
        let slice = unsafe { std::slice::from_raw_parts(ptr.add(start), end - start) };
        self.v_apply(fun, slice)
    }

    // ------------------------------------------------------------------
    // Reduction

    /// Reduction without unfolding definitions (Lean's `whnf_core`).
    #[inline]
    fn v_whnf_core(&mut self, value: VPtr) -> R<VPtr> {
        let value = self.v_force(value)?;
        if value.tag(&self.nbe.bump) == ValTag::NeuConst {
            let c = value.as_neu_const(&self.nbe.bump);
            if let Some(fc) = self.nbe_fast_const(c.name) {
                if (fc.flags & (FLAG_RECURSOR | FLAG_QUOTIENT)) == 0 {
                    return Ok(value);
                }
            } else if !self.recursors.contains_key(&c.name) && !self.quotients.contains(&c.name) {
                return Ok(value);
            }
        }
        let Some(cell) = value.core_cell(&self.nbe.bump) else {
            return Ok(value);
        };
        if let Some(result) = cell.get() {
            pcount(PC::CoreHit, 1);
            return Ok(result);
        }
        pcount(PC::CoreMiss, 1);
        self.v_enter()?;
        let result = self.v_whnf_core_uncached(value);
        self.v_leave();
        let result = result?;
        cell.set(Some(result));
        Ok(result)
    }

    fn v_whnf_core_uncached(&mut self, mut value: VPtr) -> R<VPtr> {
        loop {
            self.v_step()?;
            value = self.v_force(value)?;
            let reduced = match value.tag(&self.nbe.bump) {
                ValTag::NeuProj => {
                    let p = value.as_neu_proj(&self.nbe.bump);
                    let structure = self.v_whnf_core(p.structure)?;
                    match self.v_field(p.name, p.index, structure)? {
                        Some(field) => Some(self.v_apply_neu_range(field, value, 0, p.len as usize)?),
                        None => None,
                    }
                }
                ValTag::NeuConst => {
                    let c = value.as_neu_const(&self.nbe.bump);
                    self.v_iota(c.name, c.levels, value, c.len as usize)?
                }
                _ => return Ok(value),
            };
            match reduced {
                Some(next) => value = next,
                None => return Ok(value),
            }
        }
    }

    /// Extract the projected field of a stuck projection value *now*: whnf
    /// the structure until its head is known (constructor arguments stay
    /// lazy thunks), then take the field. Used by the lazy projection
    /// comparison in `v_conv_structural`; returns `None` when the structure
    /// stays neutral (e.g. a local variable) so the caller can fall back to
    /// the unfold loop instead of forcing other fields.
    fn v_proj_extract(&mut self, value: VPtr) -> R<Option<VPtr>> {
        let p = value.as_neu_proj(&self.nbe.bump);
        let (name, index, structure, len) = (p.name, p.index, p.structure, p.len as usize);
        // Cheap paths first: already-constructor structures and one-step
        // unfolds (the common `P a`/`Q a` shape) without a full whnf, which
        // is expensive when projections are compared many times.
        let structure = self.v_force(structure)?;
        if let Some(field) = self.v_field(name, index, structure)? {
            return Ok(Some(self.v_apply_neu_range(field, value, 0, len)?));
        }
        let Some(structure) = self.v_try_unfold_core(structure)? else {
            return Ok(None);
        };
        if let Some(field) = self.v_field(name, index, structure)? {
            return Ok(Some(self.v_apply_neu_range(field, value, 0, len)?));
        }
        let structure = self.v_whnf(structure)?;
        match self.v_field(name, index, structure)? {
            Some(field) => Ok(Some(self.v_apply_neu_range(field, value, 0, len)?)),
            None => Ok(None),
        }
    }

    /// Field `index` of a structure value in constructor form.
    fn v_field(&mut self, name: Name, index: u32, structure: VPtr) -> R<Option<VPtr>> {
        if self.nbe_visible_constant(&name).is_none() {
            return Err(Bail(line!()));
        }
        let Some(info) = self.structures.get(&name) else {
            return Err(Bail(line!()));
        };
        let (ctor, params, fields) = (info.ctor, info.num_params, info.fields);
        if index as usize >= fields {
            return Err(Bail(line!()));
        }
        let structure = if structure.tag(&self.nbe.bump) == ValTag::Str {
            let expanded = self.v_str_ctor(structure)?;
            self.v_whnf(expanded)?
        } else {
            self.v_nat_ctor(structure)?
        };
        match structure.tag(&self.nbe.bump) {
            ValTag::NeuConst => {
                let c = structure.as_neu_const(&self.nbe.bump);
                if c.name == ctor && c.len as usize == params + fields {
                    Ok(Some(structure.neu_arg(&self.nbe.bump, params + index as usize)))
                } else {
                    Ok(None)
                }
            }
            ValTag::NatSmall | ValTag::NatBig | ValTag::Str => Err(Bail(line!())),
            _ => Ok(None),
        }
    }

    /// Bail when a number cannot be produced.
    fn v_nat_error(err: NatError) -> Bail {
        match err {
            NatError::TooLarge(_) => Bail(line!()),
            NatError::ReplayDepth => Bail(line!()),
        }
    }

    #[inline]
    fn v_nat_from_id(&mut self, id: NatId) -> VPtr {
        if let Some(small) = self.nbe.nats.as_small(id) {
            self.nbe.alloc_nat_small(small)
        } else {
            self.nbe.alloc_nat_big(id)
        }
    }

    /// A `Nat` literal as `Nat.zero` or `Nat.succ` of a literal.
    fn v_nat_ctor(&mut self, value: VPtr) -> R<VPtr> {
        match value.tag(&self.nbe.bump) {
            ValTag::NatSmall => {
                if !self.nbe_has_nat() {
                    return Err(Bail(line!()));
                }
                let n = value.as_nat_small(&self.nbe.bump).n;
                if n == 0 {
                    let name = self.nbe.known_names.nat_zero();
                    Ok(self.nbe.alloc_const_atom(name, Levels::EMPTY))
                } else {
                    let pred = self.nbe.alloc_nat_small(n - 1);
                    let name = self.nbe.known_names.nat_succ();
                    let succ = self.nbe.alloc_const_atom(name, Levels::EMPTY);
                    self.v_apply(succ, &[pred])
                }
            }
            ValTag::NatBig => {
                if !self.nbe_has_nat() {
                    return Err(Bail(line!()));
                }
                let id = value.as_nat_big(&self.nbe.bump).id;
                if self.nbe.nats.is_zero(id) {
                    let name = self.nbe.known_names.nat_zero();
                    Ok(self.nbe.alloc_const_atom(name, Levels::EMPTY))
                } else {
                    let pred = self
                        .nbe
                        .nats
                        .pred(id, &self.arena)
                        .map_err(Self::v_nat_error)?;
                    let pred = self.v_nat_from_id(pred);
                    let name = self.nbe.known_names.nat_succ();
                    let succ = self.nbe.alloc_const_atom(name, Levels::EMPTY);
                    self.v_apply(succ, &[pred])
                }
            }
            _ => Ok(value),
        }
    }

    /// A `String` literal as `String.ofList [Char.ofNat c_0, ...]`, matching
    /// `Kernel::string_constructor`.
    fn v_str_ctor(&mut self, value: VPtr) -> R<VPtr> {
        if value.tag(&self.nbe.bump) != ValTag::Str {
            return Ok(value);
        }
        let of_list_name = Name::new("s6:Strings6:ofList");
        if self.nbe_visible_constant(&of_list_name).is_none() {
            return Err(Bail(line!()));
        }
        let term = value.as_str(&self.nbe.bump).term;
        let Node::String(lit) = *self.arena.get(term) else {
            return Err(Bail(line!()));
        };
        if let Some(&expanded) = self.nbe.str_ctors.get(&lit) {
            return Ok(expanded);
        }
        let of_list = self.nbe.alloc_const_atom(of_list_name, Levels::EMPTY);
        let char_ty = self.nbe.alloc_const_atom(Name::new("s4:Char"), Levels::EMPTY);
        let of_nat = self
            .nbe
            .alloc_const_atom(Name::new("s4:Chars5:ofNat"), Levels::EMPTY);
        let u0 = Levels::from_univs(&[Univ::ZERO]);
        let nil = self.nbe.alloc_const_atom(Name::new("s4:Lists3:nil"), u0);
        let cons = self.nbe.alloc_const_atom(Name::new("s4:Lists4:cons"), u0);
        let mut chars = self.v_apply(nil, &[char_ty])?;
        for ch in lit.as_str().chars().rev() {
            self.v_step()?;
            let code = self.nbe.alloc_nat_small(u64::from(u32::from(ch)));
            let ch_val = self.v_apply(of_nat, &[code])?;
            chars = self.v_apply(cons, &[char_ty, ch_val, chars])?;
        }
        let expanded = self.v_apply(of_list, &[chars])?;
        self.nbe.str_ctors.insert(lit, expanded);
        Ok(expanded)
    }

    /// Recursor and quotient reduction on a constructor.
    fn v_iota(&mut self, name: Name, levels: Levels, neu: VPtr, argc: usize) -> R<Option<VPtr>> {
        pcount(PC::IotaCalls, 1);
        if self.nbe_visible_constant(&name).is_none() {
            return Ok(None);
        }
        if let Some(rec) = self.recursors.get(&name) {
            let np = rec.num_params;
            let before = np + rec.num_motives + rec.num_minors;
            let major_at = before + rec.num_indices;
            if argc <= major_at || rec.rules.is_empty() {
                return Ok(None);
            }
            let constructor_params = rec.constructor_params;
            let major = self.v_whnf(neu.neu_arg(&self.nbe.bump, major_at))?;
            let major = if name == self.nbe.known_names.nat_rec() {
                self.v_nat_ctor(major)?
            } else if major.tag(&self.nbe.bump) == ValTag::Str {
                let expanded = self.v_str_ctor(major)?;
                self.v_whnf(expanded)?
            } else {
                major
            };
            let direct = match major.tag(&self.nbe.bump) {
                ValTag::NeuConst => {
                    let c = major.as_neu_const(&self.nbe.bump);
                    let rec = &self.recursors[&name];
                    rec.rules
                        .iter()
                        .find(|(n, _, arity)| {
                            *n == c.name && *arity + constructor_params == c.len as usize
                        })
                        .map(|&(_, rule, _)| (rule, c.len as usize))
                }
                ValTag::NatSmall | ValTag::NatBig | ValTag::Str => return Err(Bail(line!())),
                _ => None,
            };
            let sub = self.v_sub_for(name, levels)?;
            if let Some((rule, major_len)) = direct {
                let rule = self.v_eval(rule, None, sub)?;
                let r1 = self.v_apply_neu_range(rule, neu, 0, before)?;
                let r2 = self.v_apply_neu_range(r1, major, constructor_params, major_len)?;
                let r3 = self.v_apply_neu_range(r2, neu, major_at + 1, argc)?;
                return Ok(Some(r3));
            }
            let Some((rule, fields)) =
                self.v_iota_without_constructor(name, levels, sub, neu, major)?
            else {
                return Ok(None);
            };
            let rule = self.v_eval(rule, None, sub)?;
            let r1 = self.v_apply_neu_range(rule, neu, 0, before)?;
            let r2 = self.v_apply(r1, fields.as_slice())?;
            let r3 = self.v_apply_neu_range(r2, neu, major_at + 1, argc)?;
            return Ok(Some(r3));
        }
        if self.quotients.contains(&name) {
            let (arity, function) = match name.as_str() {
                "s4:Quots4:lift" => (6, 3),
                "s4:Quots3:ind" => (5, 3),
                _ => return Ok(None),
            };
            if argc < arity {
                return Ok(None);
            }
            let major = self.v_whnf(neu.neu_arg(&self.nbe.bump, arity - 1))?;
            if major.tag(&self.nbe.bump) == ValTag::NeuConst {
                let c = major.as_neu_const(&self.nbe.bump);
                if c.len == 3
                    && c.name.as_str() == "s4:Quots2:mk"
                    && self.quotients.contains(&c.name)
                {
                    let value = major.neu_arg(&self.nbe.bump, 2);
                    let result = self.v_apply(neu.neu_arg(&self.nbe.bump, function), &[value])?;
                    return Ok(Some(self.v_apply_neu_range(result, neu, arity, argc)?));
                }
            }
        }
        Ok(None)
    }

    /// The rule and fields for a major premise that is not a constructor
    /// application: K-like recursors (the indices match the constructor's)
    /// and structures (fields are projections), as `reduce_recursor` does.
    fn v_iota_without_constructor(
        &mut self,
        name: Name,
        levels: Levels,
        sub: u32,
        neu: VPtr,
        major: VPtr,
    ) -> R<Option<(ExprId, SmallBuf<VPtr, 16>)>> {
        let rec = &self.recursors[&name];
        let (np, num_indices) = (rec.num_params, rec.num_indices);
        let before = np + rec.num_motives + rec.num_minors;
        if let Some(ref k_indices) = rec.k_indices {
            let [(_, rule, 0)] = rec.rules[..] else {
                return Ok(None);
            };
            let mut indices = SmallBuf::<ExprId, 8>::new();
            for &idx in k_indices.iter().take(num_indices) {
                indices.push(idx);
            }
            let mut env = None;
            for i in 0..np {
                env = self.v_push(env, neu.neu_arg(&self.nbe.bump, i));
            }
            for (offset, &index) in indices.as_slice().iter().enumerate() {
                let expected = self.v_eval(index, env, sub)?;
                let actual = neu.neu_arg(&self.nbe.bump, before + offset);
                if !self.v_conv(expected, actual)? {
                    return Ok(None);
                }
            }
            return Ok(Some((rule, SmallBuf::new())));
        }
        let Some(structure) = rec.structure else {
            return Ok(None);
        };
        let (major_sort_check, structure_sort) = (rec.major_sort_check, rec.structure_sort);
        if major_sort_check {
            let ty = self.v_type(major)?;
            let ty = self.v_whnf(ty)?;
            if ty.tag(&self.nbe.bump) != ValTag::NeuConst
                || ty.as_neu_const(&self.nbe.bump).name != structure
            {
                return Ok(None);
            }
            let sort_ty = self.v_type(ty)?;
            let sort = self.v_ensure_sort(sort_ty)?;
            if self.v_is_zero_univ(sort)? {
                return Ok(None);
            }
        }
        if let Some(sort) = structure_sort {
            let univ = if sub == 0 {
                sort
            } else {
                self.v_subst_univ(sort, sub)
            };
            if self.v_is_zero_univ(univ)? {
                return Ok(None);
            }
        }
        let _ = levels;
        let rec = &self.recursors[&name];
        let (_, rule, arity) = rec.rules[0];
        let mut fields = SmallBuf::<VPtr, 16>::new();
        for index in 0..arity {
            fields.push(self.v_neu(Head::Proj(structure, index as u32, major), &[]));
        }
        Ok(Some((rule, fields)))
    }

    /// Unfold the head definition of a value, if it has one (or force-reduce a
    /// stuck projection via `v_whnf(p.structure)`).
    /// For `decide (b = true)` / `decide (true = b)` with the canonical
    /// `instDecidableEqBool` instance, return the `b` argument value:
    /// deciding a Bool equality against `true` reduces by cases on `b` to
    /// `b` itself, without evaluating `b`.
    fn v_decide_eq_bool_arg(&mut self, value: VPtr) -> R<Option<VPtr>> {
        let inst = self.v_force(value.neu_arg(&self.nbe.bump, 1))?;
        if inst.tag(&self.nbe.bump) != ValTag::NeuConst
            || inst.as_neu_const(&self.nbe.bump).name != Name::new("s21:instDecidableEqBool")
        {
            return Ok(None);
        }
        let p = self.v_force(value.neu_arg(&self.nbe.bump, 0))?;
        if p.tag(&self.nbe.bump) != ValTag::NeuConst {
            return Ok(None);
        }
        let c = p.as_neu_const(&self.nbe.bump);
        if c.name != Name::new("s2:Eq") || c.len != 3 {
            return Ok(None);
        }
        let ty = self.v_force(p.neu_arg(&self.nbe.bump, 0))?;
        if ty.tag(&self.nbe.bump) != ValTag::NeuConst
            || ty.as_neu_const(&self.nbe.bump).name != Name::new("s4:Bool")
        {
            return Ok(None);
        }
        let lhs = self.v_force(p.neu_arg(&self.nbe.bump, 1))?;
        let rhs = self.v_force(p.neu_arg(&self.nbe.bump, 2))?;
        if self.v_bool_const(lhs) == Some(true) {
            return Ok(Some(rhs));
        }
        if self.v_bool_const(rhs) == Some(true) {
            return Ok(Some(lhs));
        }
        Ok(None)
    }

    #[inline]
    fn v_unfold(&mut self, value: VPtr) -> R<Option<VPtr>> {
        if value.tag(&self.nbe.bump) != ValTag::NeuConst {
            return self.v_unfold_uncached(value);
        }
        // The value fixes the head, levels and complete argument spine. Its
        // memo dies with the session, including on a visibility regression.
        let slot = &value.as_neu_const(&self.nbe.bump).unfolded;
        if let Some(result) = slot.get() {
            return Ok(Some(result));
        }
        let result = self.v_unfold_uncached(value)?;
        slot.set(result);
        Ok(result)
    }

    fn v_unfold_uncached(&mut self, value: VPtr) -> R<Option<VPtr>> {
        match value.tag(&self.nbe.bump) {
            ValTag::NeuConst => {
                pcount(PC::UnfoldCalls, 1);
                let c = value.as_neu_const(&self.nbe.bump);
                let (cname, clevels, clen) = (c.name, c.levels, c.len as usize);
                let Some(fc) = self.nbe_fast_const(cname) else {
                    return Err(Bail(line!()));
                };
                let Some(body) = fc.value else {
                    return Ok(None);
                };
                let (params, flags, order) = (fc.params, fc.flags, fc.order);
                if clen >= 2 && cname == self.nbe.known_names.decide()
                    && let Some(b) = self.v_decide_eq_bool_arg(value)?
                {
                    return Ok(Some(self.v_apply_neu_range(b, value, 2, clen)?));
                }
                if nbe_debug() {
                    DEBUG_UNFOLDS.with(|d| {
                        if let Some(map) = d.borrow_mut().as_mut() {
                            *map.entry(cname.as_str().to_string()).or_insert(0) += 1;
                        }
                    });
                }
                if params.len() != clevels.len() {
                    return Err(Bail(line!()));
                }
                if clen > 0 && (flags & (FLAG_UNSAFE | FLAG_PARTIAL | FLAG_NATIVE)) == 0 {
                    if let Some(id) = self.nbe.derive_fast.get(&cname) {
                        if id != 0 {
                            let rule = std::sync::Arc::clone(&self.nbe.derive_pool[(id - 1) as usize]);
                            if clen >= rule.arity as usize
                                && let Some(res) =
                                    self.v_fire_rule(&rule, clevels, params, value, clen)?
                            {
                                return Ok(Some(res));
                            }
                        }
                    } else {
                        let mut rule_opt: Option<std::sync::Arc<DRule>> = None;
                        let mut shared_hit = false;
                        if let Some(shared) = self.shared_nbe_meta.as_deref()
                            && let Some(slot) = shared.derive_state.get(cname.raw() as usize)
                        {
                            let st = slot.load(std::sync::atomic::Ordering::Acquire);
                            if st == 1 {
                                self.nbe.derive_fast.insert(cname, 0);
                                shared_hit = true;
                            } else if st >= 2 {
                                let arc = std::sync::Arc::clone(
                                    &shared.derive_pool.read().unwrap()[(st - 2) as usize],
                                );
                                self.nbe.derive_pool.push(std::sync::Arc::clone(&arc));
                                let id = self.nbe.derive_pool.len() as u32;
                                self.nbe.derive_fast.insert(cname, id);
                                rule_opt = Some(arc);
                                shared_hit = true;
                            }
                        }
                        if !shared_hit {
                            let mut should_derive = false;
                            match self.nbe.derive_rules.get_mut(&cname) {
                                Some(DeriveSlot::Compiled(r)) => {
                                    rule_opt = Some(std::sync::Arc::clone(r));
                                }
                                Some(DeriveSlot::Rejected) => {
                                    self.nbe.derive_fast.insert(cname, 0);
                                }
                                Some(DeriveSlot::Counting(cnt)) => {
                                    *cnt = cnt.saturating_add(1);
                                    if *cnt >= HOT_THRESHOLD {
                                        should_derive = true;
                                    }
                                }
                                None => {
                                    self.nbe
                                        .derive_rules
                                        .insert(cname, DeriveSlot::Counting(1));
                                }
                            }
                            if should_derive {
                                let nat_rec = self.nbe.known_names.nat_rec();
                                let nat_zero = self.nbe.known_names.nat_zero();
                                let nat_succ = self.nbe.known_names.nat_succ();
                                if let Some(rule) =
                                    derive_rule(self, body, order, nat_rec, nat_zero, nat_succ)
                                {
                                    let arc = std::sync::Arc::new(rule);
                                    if let Some(shared) = self.shared_nbe_meta.as_deref()
                                        && let Some(slot) =
                                            shared.derive_state.get(cname.raw() as usize)
                                    {
                                        let mut pool = shared.derive_pool.write().unwrap();
                                        let cur = slot.load(std::sync::atomic::Ordering::Relaxed);
                                        if cur == 0 {
                                            pool.push(std::sync::Arc::clone(&arc));
                                            let shared_id = (pool.len() as u32) + 1;
                                            slot.store(
                                                shared_id,
                                                std::sync::atomic::Ordering::Release,
                                            );
                                        }
                                    }
                                    self.nbe.derive_pool.push(std::sync::Arc::clone(&arc));
                                    let id = self.nbe.derive_pool.len() as u32;
                                    self.nbe.derive_fast.insert(cname, id);
                                    self.nbe.derive_rules.insert(
                                        cname,
                                        DeriveSlot::Compiled(std::sync::Arc::clone(&arc)),
                                    );
                                    rule_opt = Some(arc);
                                } else {
                                    if let Some(shared) = self.shared_nbe_meta.as_deref()
                                        && let Some(slot) =
                                            shared.derive_state.get(cname.raw() as usize)
                                    {
                                        slot.store(1, std::sync::atomic::Ordering::Release);
                                    }
                                    self.nbe.derive_fast.insert(cname, 0);
                                    self.nbe.derive_rules.insert(cname, DeriveSlot::Rejected);
                                }
                            }
                        }
                        if let Some(rule) = rule_opt
                            && clen >= rule.arity as usize
                            && let Some(res) =
                                self.v_fire_rule(&rule, clevels, params, value, clen)?
                        {
                            return Ok(Some(res));
                        }
                    }
                }
                let sub = self.v_sub_for_params(params, clevels)?;
                if clen > 0
                    && let Node::Lam(_, mut inner) = *self.arena.get(body)
                {
                    let mut peeled = 1usize;
                    while peeled < clen
                        && let Node::Lam(_, next) = *self.arena.get(inner)
                    {
                        inner = next;
                        peeled += 1;
                    }
                    let mut frame = SmallBuf::<VPtr, 16>::new();
                    let (ptr, _) = value.neu_args_ptr_len(&self.nbe.bump);
                    // SAFETY: `peeled <= clen`, bump args stay pinned.
                    for i in 0..peeled {
                        frame.push(unsafe { *ptr.add(i) });
                    }
                    let res = self.v_eval_in_frame(inner, None, frame.as_slice(), sub)?;
                    return if peeled < clen {
                        Ok(Some(self.v_apply_neu_range(res, value, peeled, clen)?))
                    } else {
                        Ok(Some(res))
                    };
                }
                let body = self.v_eval(body, None, sub)?;
                Ok(Some(self.v_apply_neu_range(body, value, 0, clen)?))
            }
            ValTag::NeuProj => {
                let p = value.as_neu_proj(&self.nbe.bump);
                let (name, index, orig_s, len) = (p.name, p.index, p.structure, p.len as usize);
                let structure = self.v_whnf(orig_s)?;
                if let Some(field) = self.v_field(name, index, structure)? {
                    return Ok(Some(self.v_apply_neu_range(field, value, 0, len)?));
                }
                if structure != orig_s {
                    let (old_ptr, old_len) = value.neu_args_ptr_len(&self.nbe.bump);
                    let rebuilt = self.nbe.alloc_neu_proj(
                        name,
                        index,
                        structure,
                        0,
                        (old_ptr, old_len),
                        &[],
                    );
                    return Ok(Some(rebuilt));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Execute a derived hot-definition decision tree on `value`. Returns
    /// `Ok(None)` if a scrutinee does not match a constructor (falling back to
    /// standard `v_unfold`).
    fn v_fire_rule(
        &mut self,
        rule: &DRule,
        levels: Levels,
        params: Params,
        value: VPtr,
        argc: usize,
    ) -> R<Option<VPtr>> {
        let arity = rule.arity as usize;
        let mut vars = [VPtr(NonZeroU32::MIN); MAX_SLOTS];
        let (ptr, _) = value.neu_args_ptr_len(&self.nbe.bump);
        // SAFETY: `arity <= argc <= len`, bump args stay pinned.
        unsafe {
            std::ptr::copy_nonoverlapping(ptr, vars.as_mut_ptr(), arity);
        }
        let mut node = &rule.tree;
        loop {
            match node {
                DTree::Proj {
                    var,
                    struct_name,
                    ctor,
                    num_params,
                    fields,
                    field_idx,
                    dst,
                    next,
                } => {
                    // Never call `v_whnf` here: preserve lazy projection
                    // semantics when `vars[var]` is an unfoldable definition
                    // (e.g. a typeclass instance) by producing `NeuProj`.
                    let s = self.v_whnf_core(vars[*var as usize])?;
                    let want_len = (*num_params as usize) + (*fields as usize);
                    if s.tag(&self.nbe.bump) == ValTag::NeuConst
                        && {
                            let sc = s.as_neu_const(&self.nbe.bump);
                            sc.name == *ctor && sc.len as usize == want_len
                        }
                    {
                        vars[*dst as usize] = s.neu_arg(
                            &self.nbe.bump,
                            (*num_params as usize) + (*field_idx as usize),
                        );
                        node = next;
                    } else if matches!(**next, DTree::Return(DOut::Var(v)) if v == *dst) {
                        let (old_ptr, _) = value.neu_args_ptr_len(&self.nbe.bump);
                        let extra = unsafe {
                            std::slice::from_raw_parts(old_ptr.add(arity), argc - arity)
                        };
                        return Ok(Some(self.nbe.alloc_neu_proj(
                            *struct_name,
                            u32::from(*field_idx),
                            s,
                            0,
                            (std::ptr::null(), 0),
                            extra,
                        )));
                    } else {
                        vars[*dst as usize] =
                            self.v_neu(Head::Proj(*struct_name, u32::from(*field_idx), s), &[]);
                        node = next;
                    }
                }
                DTree::Switch { var, is_nat, cases } => {
                    let major = self.v_whnf(vars[*var as usize])?;
                    if *is_nat {
                        match major.tag(&self.nbe.bump) {
                            ValTag::NatSmall => {
                                if !self.nbe_has_nat() {
                                    return Ok(None);
                                }
                                let n = major.as_nat_small(&self.nbe.bump).n;
                                if n == 0 {
                                    let zero = self.nbe.known_names.nat_zero();
                                    let Some(case) =
                                        cases.iter().find(|c| c.ctor == zero && c.ctor_arity == 0)
                                    else {
                                        return Ok(None);
                                    };
                                    node = &case.next;
                                } else {
                                    let succ = self.nbe.known_names.nat_succ();
                                    let Some(case) =
                                        cases.iter().find(|c| c.ctor == succ && c.ctor_arity == 1)
                                    else {
                                        return Ok(None);
                                    };
                                    vars[case.field_base as usize] =
                                        self.nbe.alloc_nat_small(n - 1);
                                    node = &case.next;
                                }
                                continue;
                            }
                            ValTag::NatBig => {
                                if !self.nbe_has_nat() {
                                    return Ok(None);
                                }
                                let id = major.as_nat_big(&self.nbe.bump).id;
                                if self.nbe.nats.is_zero(id) {
                                    let zero = self.nbe.known_names.nat_zero();
                                    let Some(case) =
                                        cases.iter().find(|c| c.ctor == zero && c.ctor_arity == 0)
                                    else {
                                        return Ok(None);
                                    };
                                    node = &case.next;
                                } else {
                                    let succ = self.nbe.known_names.nat_succ();
                                    let Some(case) =
                                        cases.iter().find(|c| c.ctor == succ && c.ctor_arity == 1)
                                    else {
                                        return Ok(None);
                                    };
                                    let pred = self
                                        .nbe
                                        .nats
                                        .pred(id, &self.arena)
                                        .map_err(Self::v_nat_error)?;
                                    vars[case.field_base as usize] = self.v_nat_from_id(pred);
                                    node = &case.next;
                                }
                                continue;
                            }
                            _ => {}
                        }
                    }
                    if major.tag(&self.nbe.bump) != ValTag::NeuConst {
                        return Ok(None);
                    }
                    let mc = major.as_neu_const(&self.nbe.bump);
                    let Some(case) = cases.iter().find(|c| {
                        c.ctor == mc.name
                            && (c.ctor_params as usize) + (c.ctor_arity as usize)
                                == mc.len as usize
                    }) else {
                        return Ok(None);
                    };
                    let base = case.field_base as usize;
                    let cp = case.ctor_params as usize;
                    let ca = case.ctor_arity as usize;
                    if ca > 0 {
                        let (mptr, _) = major.neu_args_ptr_len(&self.nbe.bump);
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                mptr.add(cp),
                                vars.as_mut_ptr().add(base),
                                ca,
                            );
                        }
                    }
                    node = &case.next;
                }
                DTree::Return(out) => {
                    let sub = if rule.needs_sub {
                        self.v_sub_for_params(params, levels)?
                    } else {
                        0
                    };
                    let res = self.v_eval_dout(out, &vars, sub)?;
                    return Ok(Some(self.v_apply_neu_range(res, value, arity, argc)?));
                }
            }
        }
    }

    fn v_eval_dout(&mut self, out: &DOut, vars: &[VPtr; MAX_SLOTS], sub: u32) -> R<VPtr> {
        match out {
            DOut::Var(v) => Ok(vars[*v as usize]),
            DOut::Const(name, levels) => {
                let levels = self.v_subst_levels(*levels, sub);
                Ok(self.nbe.alloc_const_atom(*name, levels))
            }
            DOut::Sort(u) => {
                let u = self.v_subst_univ(*u, sub);
                Ok(self.nbe.alloc_sort(u))
            }
            DOut::Nat(n) => Ok(self.nbe.alloc_nat_small(*n)),
            DOut::ConstApp(name, levels, args) => {
                let levels = self.v_subst_levels(*levels, sub);
                let mut vals = SmallBuf::<VPtr, 16>::new();
                for a in args.iter() {
                    vals.push(self.v_eval_dout(a, vars, sub)?);
                }
                Ok(self.nbe.alloc_neu_const(
                    *name,
                    levels,
                    0,
                    (std::ptr::null(), 0),
                    vals.as_slice(),
                ))
            }
            DOut::Apply(head, args) => {
                let h = self.v_eval_dout(head, vars, sub)?;
                let mut vals = SmallBuf::<VPtr, 16>::new();
                for a in args.iter() {
                    vals.push(self.v_eval_dout(a, vars, sub)?);
                }
                self.v_apply(h, vals.as_slice())
            }
            DOut::Proj(name, idx, inner) => {
                let s = self.v_eval_dout(inner, vars, sub)?;
                Ok(self.v_neu(Head::Proj(*name, *idx, s), &[]))
            }
        }
    }

    /// The height of an unfoldable head, for lazy unfolding.
    #[inline]
    fn v_height(&self, value: VPtr) -> Option<u32> {
        match value.tag(&self.nbe.bump) {
            ValTag::NeuConst => {
                let name = value.as_neu_const(&self.nbe.bump).name;
                let fc = self.nbe_fast_const(name)?;
                (fc.flags & FLAG_HAS_VALUE != 0).then_some(fc.height)
            }
            ValTag::NeuProj => {
                let s = self.v_unwrap_forced(value.as_neu_proj(&self.nbe.bump).structure);
                match s.tag(&self.nbe.bump) {
                    ValTag::Thunk => Some(u32::MAX),
                    ValTag::NeuConst => {
                        let name = s.as_neu_const(&self.nbe.bump).name;
                        let fc = self.nbe_fast_const(name)?;
                        if (fc.flags & FLAG_HAS_VALUE) != 0 {
                            Some(fc.height)
                        } else if (fc.flags & (FLAG_RECURSOR | FLAG_QUOTIENT | FLAG_NATIVE)) != 0 {
                            Some(0)
                        } else {
                            None
                        }
                    }
                    ValTag::NeuProj => self.v_height(s),
                    ValTag::NatSmall | ValTag::NatBig | ValTag::Str => Some(0),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // A wrapper can have a lower height than the projection it forwards to.
    // Unfold it first so both sides can meet before the projection fires.
    // This only selects a side; ordinary reduction and conversion still check
    // the head, universe levels and arguments.
    fn v_forwards_to(&self, from: VPtr, to: VPtr) -> bool {
        if from.tag(&self.nbe.bump) != ValTag::NeuConst
            || to.tag(&self.nbe.bump) != ValTag::NeuConst
        {
            return false;
        }
        let c = from.as_neu_const(&self.nbe.bump);
        let target = to.as_neu_const(&self.nbe.bump).name;
        if c.name == target {
            return false;
        }
        let Some(mut body) = self.nbe_fast_const(c.name).and_then(|fc| fc.value) else {
            return false;
        };
        // Bound the lookahead even for arbitrarily long telescopes/spines.
        const LOOKAHEAD: u32 = 16;
        for _ in 0..c.len.min(LOOKAHEAD) {
            let Node::Lam(_, next) = *self.arena.get(body) else {
                break;
            };
            body = next;
        }
        for _ in 0..LOOKAHEAD {
            match *self.arena.get(body) {
                Node::App(head, _) => body = head,
                Node::Const(name, _) => return name == target,
                _ => return false,
            }
        }
        false
    }

    /// Combined unfoldability metadata in a single `fast_const` lookup:
    /// `Some((height, is_native_app, has_closed_branch_scrutinee))`.
    #[inline]
    fn v_unfold_info(&self, value: VPtr) -> Option<(u32, bool, bool)> {
        match value.tag(&self.nbe.bump) {
            ValTag::NeuConst => {
                let c = value.as_neu_const(&self.nbe.bump);
                let fc = self.nbe_fast_const(c.name)?;
                if (fc.flags & FLAG_HAS_VALUE) == 0 {
                    return None;
                }
                let is_native = c.len == 2 && c.levels.is_empty() && fc.native_op.is_some();
                let has_branch = fc.branch_arg != 0
                    && (c.len as usize) >= (fc.branch_arity as usize)
                    && {
                        let idx = (fc.branch_arg - 1) as usize;
                        idx < c.len as usize
                            && self.v_scrutinee_reduces(value.neu_arg(&self.nbe.bump, idx), 4)
                    };
                Some((fc.height, is_native, has_branch))
            }
            ValTag::NeuProj => self.v_height(value).map(|h| (h, false, false)),
            _ => None,
        }
    }

    /// A native `Nat` operation on literals (zero-allocation `u64` fast path).
    fn v_native(&mut self, value: VPtr) -> R<Option<VPtr>> {
        if value.tag(&self.nbe.bump) != ValTag::NeuConst {
            return Ok(None);
        }
        let c = value.as_neu_const(&self.nbe.bump);
        if c.len != 2 || !c.levels.is_empty() {
            return Ok(None);
        }
        let Some(fc) = self.nbe_fast_const(c.name) else {
            return Ok(None);
        };
        let Some(op) = fc.native_op else {
            return Ok(None);
        };
        let (a_arg, b_arg) = (value.neu_arg(&self.nbe.bump, 0), value.neu_arg(&self.nbe.bump, 1));
        // Cheap pre-screen: if either operand is already stuck on a local
        // variable or non-Nat value after `v_whnf_core`, skip delta-unfolding
        // the other operand in `v_nat_literal`.
        let fa = self.v_whnf_core(a_arg)?;
        if matches!(
            fa.tag(&self.nbe.bump),
            ValTag::NeuLocal | ValTag::Sort | ValTag::Pi | ValTag::Lam | ValTag::Str
        ) {
            return Ok(None);
        }
        let fb = self.v_whnf_core(b_arg)?;
        if matches!(
            fb.tag(&self.nbe.bump),
            ValTag::NeuLocal | ValTag::Sort | ValTag::Pi | ValTag::Lam | ValTag::Str
        ) {
            return Ok(None);
        }
        let (Some(a), Some(b)) = (self.v_nat_literal(fa)?, self.v_nat_literal(fb)?) else {
            return Ok(None);
        };
        if let (NatLit::Small(x), NatLit::Small(y)) = (a, b)
            && let Some(result) = arithmetic::compute_small(op, x, y)
        {
            return Ok(Some(match result {
                NatValue::Small(n) => self.nbe.alloc_nat_small(n),
                NatValue::Bool(yes) => {
                    let name = if yes {
                        self.nbe.known_names.bool_true()
                    } else {
                        self.nbe.known_names.bool_false()
                    };
                    self.nbe.alloc_const_atom(name, Levels::EMPTY)
                }
                NatValue::Big(_) => unreachable!(),
            }));
        }
        // Computed apart from the expression arena: kept once, in the store.
        let a = match a {
            NatLit::Small(n) => self.nbe.nats.small(n),
            NatLit::Big(id) => id,
        };
        let b = match b {
            NatLit::Small(n) => self.nbe.nats.small(n),
            NatLit::Big(id) => id,
        };
        let outcome = self
            .nbe
            .nats
            .compute(op, a, b, &self.arena)
            .map_err(Self::v_nat_error)?;
        Ok(Some(match outcome {
            NatOutcome::Nat(id) => self.v_nat_from_id(id),
            NatOutcome::Bool(yes) => {
                let name = if yes {
                    self.nbe.known_names.bool_true()
                } else {
                    self.nbe.known_names.bool_false()
                };
                self.nbe.alloc_const_atom(name, Levels::EMPTY)
            }
        }))
    }

    /// The number a value reduces to, through `Nat.zero` and `Nat.succ`.
    fn v_nat_literal(&mut self, value: VPtr) -> R<Option<NatLit>> {
        let mut value = self.v_whnf(value)?;
        let mut succs = 0u64;
        loop {
            match value.tag(&self.nbe.bump) {
                ValTag::NatSmall => {
                    let n = value.as_nat_small(&self.nbe.bump).n;
                    return Ok(Some(match n.checked_add(succs) {
                        Some(sum) => NatLit::Small(sum),
                        None => {
                            let id = self.nbe.nats.small(n);
                            let id = self
                                .nbe
                                .nats
                                .add_small(id, succs, &self.arena)
                                .map_err(Self::v_nat_error)?;
                            NatLit::Big(id)
                        }
                    }));
                }
                ValTag::NatBig => {
                    let id = self
                        .nbe
                        .nats
                        .add_small(value.as_nat_big(&self.nbe.bump).id, succs, &self.arena)
                        .map_err(Self::v_nat_error)?;
                    return Ok(Some(NatLit::Big(id)));
                }
                ValTag::NeuConst => {
                    let c = value.as_neu_const(&self.nbe.bump);
                    if c.len == 0 && c.name == self.nbe.known_names.nat_zero() {
                        return Ok(Some(NatLit::Small(succs)));
                    }
                    if c.len == 1
                        && c.name == self.nbe.known_names.nat_succ()
                        && succs < 1 << 16
                    {
                        succs += 1;
                        let inner = value.neu_arg(&self.nbe.bump, 0);
                        value = self.v_whnf(inner)?;
                    } else {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
            }
        }
    }

    #[inline]
    fn v_whnf(&mut self, value: VPtr) -> R<VPtr> {
        let value = self.v_force(value)?;
        if value.tag(&self.nbe.bump) == ValTag::NeuConst {
            let c = value.as_neu_const(&self.nbe.bump);
            if let Some(fc) = self.nbe_fast_const(c.name)
                && (fc.flags & (FLAG_RECURSOR | FLAG_QUOTIENT | FLAG_NATIVE | FLAG_HAS_VALUE)) == 0
            {
                return Ok(value);
            }
        }
        let Some(cell) = value.whnf_cell(&self.nbe.bump) else {
            return Ok(value);
        };
        if let Some(result) = cell.get() {
            pcount(PC::WhnfHit, 1);
            return Ok(result);
        }
        pcount(PC::WhnfMiss, 1);
        self.v_enter()?;
        let result = self.v_forcing(|this| this.v_whnf_uncached(value));
        self.v_leave();
        let result = result?;
        cell.set(Some(result));
        Ok(result)
    }

    fn v_whnf_uncached(&mut self, value: VPtr) -> R<VPtr> {
        let mut current = value;
        loop {
            self.v_step()?;
            current = self.v_whnf_core(current)?;
            if let Some(next) = self.v_native(current)? {
                current = next;
                continue;
            }
            match self.v_unfold(current)? {
                Some(next) => current = next,
                None => return Ok(current),
            }
        }
    }

    // ------------------------------------------------------------------
    // Types & cached universe helpers

    #[inline]
    fn v_succ_univ(&mut self, u: Univ) -> Univ {
        if let Some(&res) = self.nbe.succ_cache.get(&u) {
            return res;
        }
        let res = Univ::succ(u);
        self.nbe.succ_cache.insert(u, res);
        res
    }

    #[inline]
    fn v_imax_univ(&mut self, a: Univ, b: Univ) -> Univ {
        if b.is_zero() {
            return Univ::ZERO;
        }
        if a.is_zero() || a == b {
            return b;
        }
        if let Some(&res) = self.nbe.imax_cache.get(&(a, b)) {
            return res;
        }
        let res = Univ::imax(a, b);
        self.nbe.imax_cache.insert((a, b), res);
        res
    }

    #[inline]
    fn v_is_zero_univ(&mut self, u: Univ) -> R<bool> {
        if u.is_zero() {
            return Ok(true);
        }
        if let Some(&res) = self.nbe.zero_univ_cache.get(&u) {
            return Ok(res);
        }
        let res = self.level_eq(u, Univ::ZERO).map_err(|_| Bail(line!()))?;
        self.nbe.zero_univ_cache.insert(u, res);
        Ok(res)
    }

    fn v_ensure_sort(&mut self, ty: VPtr) -> R<Univ> {
        let ty = self.v_force(ty)?;
        let ty = if ty.tag(&self.nbe.bump) == ValTag::Sort {
            ty
        } else {
            self.v_whnf(ty)?
        };
        if ty.tag(&self.nbe.bump) == ValTag::Sort {
            Ok(ty.as_sort(&self.nbe.bump).univ)
        } else {
            Err(Bail(line!()))
        }
    }

    fn v_ensure_pi(&mut self, ty: VPtr) -> R<(VPtr, Clo)> {
        let ty = self.v_force(ty)?;
        let ty = if ty.tag(&self.nbe.bump) == ValTag::Pi {
            ty
        } else {
            self.v_whnf(ty)?
        };
        if ty.tag(&self.nbe.bump) == ValTag::Pi {
            Ok(ty.binder_clo(&self.nbe.bump))
        } else {
            if nbe_debug() {
                eprintln!("NOT PI {}", self.v_show(ty, 6));
            }
            Err(Bail(line!()))
        }
    }

    fn v_const_type(&mut self, name: Name, levels: Levels, check: bool) -> R<VPtr> {
        let Some(fc) = self.nbe_fast_const(name) else {
            return Err(Bail(line!()));
        };
        let params = fc.params;
        if (fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) != 0 || params.len() != levels.len() {
            return Err(Bail(line!()));
        }
        let ty = fc.ty.ok_or(Bail(line!()))?;
        if check {
            self.v_validate_levels(levels)?;
        }
        let sub = self.v_sub_for_params(params, levels)?;
        self.v_eval(ty, None, sub)
    }

    /// The type of a literal, provided the environment has the canonical
    /// one (as `Kernel::literal_type` requires), built without new nodes.
    #[inline]
    fn v_literal_type(&mut self, is_nat: bool) -> R<VPtr> {
        let name = if is_nat {
            if !self.nbe_has_nat() {
                return Err(Bail(line!()));
            }
            self.nbe.known_names.nat()
        } else {
            self.nbe.known_names.string()
        };
        if self.nbe_visible_constant(&name).is_none() {
            return Err(Bail(line!()));
        }
        Ok(self.nbe.alloc_const_atom(name, Levels::EMPTY))
    }

    /// The type of a well-typed value.
    #[inline]
    fn v_type(&mut self, value: VPtr) -> R<VPtr> {
        if let Some(cell) = value.ty_cell(&self.nbe.bump) {
            if let Some(ty) = cell.get() {
                pcount(PC::TypeHit, 1);
                return Ok(ty);
            }
            pcount(PC::TypeMiss, 1);
            self.v_enter()?;
            let result = self.v_type_uncached(value);
            self.v_leave();
            let ty = result?;
            cell.set(Some(ty));
            return Ok(ty);
        }
        pcount(PC::TypeMiss, 1);
        self.v_type_uncached(value)
    }

    fn v_type_uncached(&mut self, value: VPtr) -> R<VPtr> {
        self.v_step()?;
        match value.tag(&self.nbe.bump) {
            ValTag::Sort => {
                let univ = self.v_succ_univ(value.as_sort(&self.nbe.bump).univ);
                Ok(self.nbe.alloc_sort(univ))
            }
            ValTag::NatSmall | ValTag::NatBig => self.v_literal_type(true),
            ValTag::Str => self.v_literal_type(false),
            ValTag::Pi => {
                let (domain, clo) = value.binder_clo(&self.nbe.bump);
                let a = self.v_type(domain)?;
                let a = self.v_ensure_sort(a)?;
                let level = env_next_lvl(&self.nbe.bump, clo.env);
                let b = self.v_with_local(level, domain, |this, local| {
                    let body = this.v_inst(clo, local)?;
                    let b = this.v_type(body)?;
                    this.v_ensure_sort(b)
                })?;
                let univ = self.v_imax_univ(a, b);
                Ok(self.nbe.alloc_sort(univ))
            }
            ValTag::Lam => {
                let (domain, clo) = value.binder_clo(&self.nbe.bump);
                Ok(self.nbe.alloc_binder(
                    ValTag::Pi,
                    domain,
                    Clo::new(clo.env, clo.body, clo.sub(), true),
                ))
            }
            ValTag::Thunk => {
                let t = value.as_thunk(&self.nbe.bump);
                self.v_infer(t.term, t.env, t.sub, false)
            }
            ValTag::NeuLocal | ValTag::NeuConst | ValTag::NeuProj => {
                let (mut ty, len, mut i) = match value.tag(&self.nbe.bump) {
                    ValTag::NeuLocal => {
                        let n = value.as_neu_local(&self.nbe.bump);
                        (self.nbe.local_types[n.local as usize].0, n.len as usize, 0)
                    }
                    ValTag::NeuConst => {
                        let c = value.as_neu_const(&self.nbe.bump);
                        let len = c.len as usize;
                        if len > 0
                            && let Some(fc) = self.nbe_fast_const(c.name)
                            && (fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) == 0
                            && fc.params.len() == c.levels.len()
                            && let Some(mut body) = fc.ty
                        {
                            let params = fc.params;
                            let levels = c.levels;
                            let sub = self.v_sub_for_params(params, levels)?;
                            let mut peeled = 0usize;
                            while peeled < len
                                && let Node::Pi(_, next_body) = *self.arena.get(body)
                            {
                                body = next_body;
                                peeled += 1;
                            }
                            if peeled > 0 {
                                let (ptr, _) = value.neu_args_ptr_len(&self.nbe.bump);
                                // SAFETY: bump slices stay pinned for the entire declaration.
                                let slice = unsafe { std::slice::from_raw_parts(ptr, peeled) };
                                let ty = self.v_eval_in_frame(body, None, slice, sub)?;
                                (ty, len, peeled)
                            } else {
                                (self.v_eval(body, None, sub)?, len, 0)
                            }
                        } else {
                            (self.v_const_type(c.name, c.levels, false)?, len, 0)
                        }
                    }
                    ValTag::NeuProj => {
                        let p = value.as_neu_proj(&self.nbe.bump);
                        (
                            self.v_proj_type(p.name, p.index, p.structure)?,
                            p.len as usize,
                            0,
                        )
                    }
                    _ => unreachable!(),
                };
                while i < len {
                    let (_, clo) = self.v_ensure_pi(ty)?;
                    if !clo.typed() {
                        let mut frame = SmallBuf::<VPtr, 16>::new();
                        let mut body = clo.body;
                        let clo_sub = clo.sub();
                        loop {
                            frame.push(value.neu_arg(&self.nbe.bump, i));
                            i += 1;
                            if i < len
                                && let Node::Pi(_, next_body) = *self.arena.get(body)
                            {
                                body = next_body;
                                continue;
                            }
                            ty = self.v_eval_in_frame(body, clo.env, frame.as_slice(), clo_sub)?;
                            break;
                        }
                    } else {
                        ty = self.v_inst(clo, value.neu_arg(&self.nbe.bump, i))?;
                        i += 1;
                    }
                }
                Ok(ty)
            }
        }
    }

    /// The type of projection `index` out of a structure value.
    fn v_proj_type(&mut self, name: Name, index: u32, structure: VPtr) -> R<VPtr> {
        if self.nbe_visible_constant(&name).is_none() {
            return Err(Bail(line!()));
        }
        let Some(info) = self.structures.get(&name) else {
            return Err(Bail(line!()));
        };
        let (ctor, params, fields) = (info.ctor, info.num_params, info.fields);
        if index as usize >= fields {
            return Err(Bail(line!()));
        }
        let ty = self.v_type(structure)?;
        let ty = self.v_whnf(ty)?;
        if ty.tag(&self.nbe.bump) != ValTag::NeuConst {
            return Err(Bail(ILL_TYPED_LINE));
        }
        let c = ty.as_neu_const(&self.nbe.bump);
        if c.name != name || c.len as usize != params {
            return Err(Bail(ILL_TYPED_LINE));
        }
        let is_prop = self.v_is_prop(ty)?;
        if !is_prop
            && let Some(fc) = self.nbe_fast_const(ctor)
            && (fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) == 0
            && fc.params.len() == c.levels.len()
            && let Some(mut body) = fc.ty
        {
            let ctor_params = fc.params;
            let ctor_levels = c.levels;
            let skip = params + index as usize;
            let mut peeled = 0usize;
            while peeled < skip
                && let Node::Pi(_, next_body) = *self.arena.get(body)
            {
                body = next_body;
                peeled += 1;
            }
            if peeled == skip
                && let Node::Pi(field_dom, _) = *self.arena.get(body)
            {
                let sub = self.v_sub_for_params(ctor_params, ctor_levels)?;
                let mut frame = SmallBuf::<VPtr, 32>::new();
                for i in 0..params {
                    frame.push(ty.neu_arg(&self.nbe.bump, i));
                }
                for field in 0..index {
                    frame.push(self.v_neu(Head::Proj(name, field, structure), &[]));
                }
                return self.v_eval_in_frame(field_dom, None, frame.as_slice(), sub);
            }
        }
        let mut ctor_ty = self.v_const_type(ctor, c.levels, false)?;
        for i in 0..params {
            let (_, clo) = self.v_ensure_pi(ctor_ty)?;
            ctor_ty = self.v_inst(clo, ty.neu_arg(&self.nbe.bump, i))?;
        }
        for field in 0..index {
            let (domain, clo) = self.v_ensure_pi(ctor_ty)?;
            if is_prop && !self.v_is_prop(domain)? {
                return Err(Bail(line!()));
            }
            let projection = self.v_neu(Head::Proj(name, field, structure), &[]);
            ctor_ty = self.v_inst(clo, projection)?;
        }
        let (field_ty, _) = self.v_ensure_pi(ctor_ty)?;
        if is_prop && !self.v_is_prop(field_ty)? {
            return Err(Bail(line!()));
        }
        Ok(field_ty)
    }

    /// Whether a type is a proposition.
    fn v_is_prop(&mut self, ty: VPtr) -> R<bool> {
        if matches!(
            ty.tag(&self.nbe.bump),
            ValTag::Sort | ValTag::NatSmall | ValTag::NatBig | ValTag::Str
        ) {
            return Ok(false);
        }
        let sort = self.v_type(ty)?;
        let sort = self.v_whnf(sort)?;
        if sort.tag(&self.nbe.bump) == ValTag::Sort {
            self.v_is_zero_univ(sort.as_sort(&self.nbe.bump).univ)
        } else {
            Ok(false)
        }
    }

    // ------------------------------------------------------------------
    // Type inference

    /// The type of `term` in `env` (whose values are well typed); `check`
    /// also checks it (arguments, binder domains, `let` values, universe
    /// parameters), as for terms of the declaration.
    fn v_infer(&mut self, term: ExprId, env: Env, sub: u32, check: bool) -> R<VPtr> {
        let (node, closed, has_univ) = self.arena.node_closed_univ(term);
        let sub = if has_univ { sub } else { 0 };
        match *node {
            Node::Bvar(index) => {
                let value = self.v_lookup(env, index)?;
                return self.v_type(value);
            }
            Node::Sort(univ) if !univ.has_param() => {
                let univ = self.v_succ_univ(univ);
                return Ok(self.nbe.alloc_sort(univ));
            }
            Node::Nat(_) => return self.v_literal_type(true),
            Node::String(_) => return self.v_literal_type(false),
            _ => {}
        }
        let env = if closed { None } else { self.v_thin_env(term, env) };
        self.v_infer_thinned(term, env, closed, sub, check)
    }

    #[inline]
    fn v_get_checked_type(&self, term: ExprId, check: bool) -> Option<VPtr> {
        let (ty, scope) = self.nbe.checked_types.get(term)?;
        if !check || scope == Params::EMPTY || scope == self.nbe.cur_decl_params {
            return Some(ty);
        }
        if scope.as_slice().iter().all(|p| self.params.contains(p)) {
            return Some(ty);
        }
        None
    }

    #[inline]
    fn v_insert_checked_type(&mut self, term: ExprId, ty: VPtr) {
        let scope = if self.arena.has_univ_param(term) {
            self.nbe.cur_decl_params
        } else {
            Params::EMPTY
        };
        self.nbe.checked_types.insert(term, ty, scope);
    }

    fn v_infer_thinned(
        &mut self,
        term: ExprId,
        env: Env,
        closed: bool,
        sub: u32,
        check: bool,
    ) -> R<VPtr> {
        match *self.arena.get(term) {
            Node::Bvar(index) => {
                let value = self.v_lookup(env, index)?;
                return self.v_type(value);
            }
            Node::Sort(univ) if !univ.has_param() => {
                let univ = self.v_succ_univ(univ);
                return Ok(self.nbe.alloc_sort(univ));
            }
            Node::Nat(_) => return self.v_literal_type(true),
            Node::String(_) => return self.v_literal_type(false),
            _ => {}
        }
        if closed {
            if sub == 0 {
                if let Some(ty) = self.v_get_checked_type(term, check) {
                    pcount(PC::CheckedTyHit, 1);
                    return Ok(ty);
                }
                if check
                    && (term.raw() as usize) <= self.arena.base_len()
                    && !self.arena.has_univ_param(term)
                    && let Some(valid_from) = self
                        .shared_nbe_meta
                        .as_ref()
                        .and_then(|s| s.is_checked_closed(term, self.order_limit))
                {
                    self.nbe_record_order(valid_from - 1);
                    let ty = if let Some(ty) = self.nbe.closed_types.get(&(term, 0)) {
                        pcount(PC::ClosedTyHit, 1);
                        ty
                    } else {
                        self.v_enter()?;
                        let result = self.v_infer_uncached(term, None, 0, false);
                        self.v_leave();
                        result?
                    };
                    self.v_insert_checked_type(term, ty);
                    return Ok(ty);
                }
                pcount(PC::CheckedTyMiss, 1);
            }
            if !check {
                if let Some(ty) = self.nbe.closed_types.get(&(term, sub)) {
                    pcount(PC::ClosedTyHit, 1);
                    return Ok(ty);
                }
                pcount(PC::ClosedTyMiss, 1);
            }
        } else {
            if let Some(ty) = self.nbe.get_open_type(term, sub, env, check) {
                pcount(PC::OpenCheckedHit, 1);
                return Ok(ty);
            }
            pcount(PC::OpenCheckedMiss, 1);
        }
        self.v_enter()?;
        let result = self.v_infer_uncached(term, env, sub, check);
        self.v_leave();
        let ty = result?;
        if closed {
            if check && sub == 0 {
                self.v_insert_checked_type(term, ty);
                if (term.raw() as usize) <= self.arena.base_len()
                    && !self.arena.has_univ_param(term)
                    && !matches!(self.arena.get(term), Node::Const(..) | Node::Sort(_))
                    && let Some(shared) = &self.shared_nbe_meta
                {
                    let max_ord = self.nbe.max_const_order.get();
                    if max_ord != u32::MAX {
                        let valid_from = max_ord.saturating_add(1);
                        if self.order_limit.is_none_or(|limit| valid_from <= limit) {
                            shared.mark_checked_closed(term, valid_from);
                        }
                    }
                }
            } else if !check {
                self.nbe.closed_types.insert((term, sub), ty);
            }
        } else {
            self.nbe.insert_open_type(term, sub, env, ty, check);
        }
        Ok(ty)
    }

    fn v_infer_uncached(&mut self, term: ExprId, env: Env, sub: u32, check: bool) -> R<VPtr> {
        self.v_step()?;
        match *self.arena.get(term) {
            Node::Bvar(index) => {
                let value = self.v_lookup(env, index)?;
                self.v_type(value)
            }
            Node::Sort(univ) => {
                if check {
                    self.validate_level(univ, 0)
                        .map_err(|_| Bail(line!()))?;
                }
                let univ = self.v_subst_univ(univ, sub);
                let univ = self.v_succ_univ(univ);
                Ok(self.nbe.alloc_sort(univ))
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                self.v_const_type(name, levels, check)
            }
            Node::App(..) => {
                let mut args = SmallBuf::<ExprId, 16>::new();
                let mut head = term;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    args.push(arg);
                    head = fun;
                }
                let slice = args.as_slice();
                let mut i = slice.len();
                let mut ty = if let Node::Const(name, raw_levels) = *self.arena.get(head)
                    && let Some(fc) = self.nbe_fast_const(name)
                    && (fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) == 0
                    && fc.params.len() == raw_levels.len()
                    && let Some(const_ty) = fc.ty
                    && let Node::Pi(dom0, body0) = *self.arena.get(const_ty)
                {
                    let params = fc.params;
                    let levels = self.v_subst_levels(raw_levels, sub);
                    if check {
                        self.v_validate_levels(levels)?;
                    }
                    let clo_sub = self.v_sub_for_params(params, levels)?;
                    // Closed applications stay lazy: reflection can consume
                    // the original expression directly in the fast evaluator.
                    let reuse_spine = check && env.is_some();
                    let mut dom_expr = dom0;
                    let mut dummy_val: Option<VPtr> = None;
                    let mut frame = SmallBuf::<VPtr, 16>::new();
                    let mut body = body0;
                    loop {
                        i -= 1;
                        let arg = slice[i];
                        // A reusable spine needs every argument, including
                        // those that the codomain does not depend on.
                        let need_value = reuse_spine || (self.arena.bvar_mask(body)
                            & (1 | crate::arena::interner::BVAR_MASK_OVERFLOW)) != 0;
                        let arg_node = self.arena.get(arg);
                        let value = if !check && !need_value {
                            *dummy_val.get_or_insert_with(|| self.nbe.alloc_sort(Univ::ZERO))
                        } else if let Node::Bvar(idx) = *arg_node {
                            let v = self.v_lookup(env, idx)?;
                            if check {
                                let actual = self.v_type(v)?;
                                if !self.v_conv_expr(
                                    actual,
                                    dom_expr,
                                    None,
                                    frame.as_slice(),
                                    clo_sub,
                                )? {
                                    return Err(Bail(line!()));
                                }
                            }
                            v
                        } else {
                            let arg_is_lam = matches!(arg_node, Node::Lam(..) | Node::Let(..));
                            let arg_closed = self.arena.node_and_closed(arg).1;
                            let arg_env = if arg_closed {
                                None
                            } else {
                                self.v_thin_env(arg, env)
                            };
                            if check {
                                let ok = if arg_is_lam {
                                    let domain = self.v_eval_in_frame(
                                        dom_expr,
                                        None,
                                        frame.as_slice(),
                                        clo_sub,
                                    )?;
                                    self.v_check_lam(arg, arg_env, arg_closed, sub, domain)?
                                } else {
                                    let actual =
                                        self.v_infer_thinned(arg, arg_env, arg_closed, sub, true)?;
                                    self.v_conv_expr(
                                        actual,
                                        dom_expr,
                                        None,
                                        frame.as_slice(),
                                        clo_sub,
                                    )?
                                };
                                if !ok {
                                    return Err(Bail(line!()));
                                }
                            }
                            if need_value {
                                self.v_delay_thinned(arg, arg_env, sub)?
                            } else {
                                *dummy_val.get_or_insert_with(|| self.nbe.alloc_sort(Univ::ZERO))
                            }
                        };
                        frame.push(value);
                        if i > 0
                            && let Node::Pi(next_dom, next_body) = *self.arena.get(body)
                        {
                            dom_expr = next_dom;
                            body = next_body;
                            continue;
                        }
                        // As in v_eval_uncached, a constant with delayed arguments
                        // is a neutral. Only publish a complete spine; infer-only
                        // frames may contain dummy values and must not escape.
                        if i == 0 && reuse_spine {
                            let value = self.v_neu(Head::Const(name, levels), frame.as_slice());
                            self.nbe.insert_open_value(term, sub, env, value);
                        }
                        break self.v_eval_in_frame(body, None, frame.as_slice(), clo_sub)?;
                    }
                } else {
                    self.v_infer(head, env, sub, check)?
                };
                while i > 0 {
                    let (first_domain, clo) = self.v_ensure_pi(ty)?;
                    if !clo.typed() {
                        let mut dom_expr: Option<ExprId> = None;
                        let mut frame = SmallBuf::<VPtr, 16>::new();
                        let mut body = clo.body;
                        let clo_sub = clo.sub();
                        loop {
                            i -= 1;
                            let arg = slice[i];
                            let body_uses_arg = (self.arena.bvar_mask(body)
                                & (1 | crate::arena::interner::BVAR_MASK_OVERFLOW))
                                != 0;
                            let (arg_node, arg_closed) = self.arena.node_and_closed(arg);
                            let value = if !body_uses_arg && !check {
                                // Non-dependent binder in infer-only mode: skip arg entirely.
                                first_domain
                            } else if let Node::Bvar(idx) = *arg_node {
                                let v = self.v_lookup(env, idx)?;
                                if check {
                                    let actual = self.v_type(v)?;
                                    let ok = match dom_expr {
                                        Some(de) => self.v_conv_expr(
                                            actual,
                                            de,
                                            clo.env,
                                            frame.as_slice(),
                                            clo_sub,
                                        )?,
                                        None => {
                                            actual == first_domain
                                                || self.v_conv(actual, first_domain)?
                                        }
                                    };
                                    if !ok {
                                        return Err(Bail(line!()));
                                    }
                                }
                                v
                            } else {
                                let arg_is_lam = matches!(arg_node, Node::Lam(..) | Node::Let(..));
                                let arg_env = if arg_closed {
                                    None
                                } else {
                                    self.v_thin_env(arg, env)
                                };
                                if check {
                                    let ok = if arg_is_lam {
                                        let domain = match dom_expr {
                                            Some(de) => self.v_eval_in_frame(
                                                de,
                                                clo.env,
                                                frame.as_slice(),
                                                clo_sub,
                                            )?,
                                            None => first_domain,
                                        };
                                        self.v_check_lam(arg, arg_env, arg_closed, sub, domain)?
                                    } else {
                                        let actual =
                                            self.v_infer_thinned(arg, arg_env, arg_closed, sub, true)?;
                                        match dom_expr {
                                            Some(de) => self.v_conv_expr(
                                                actual,
                                                de,
                                                clo.env,
                                                frame.as_slice(),
                                                clo_sub,
                                            )?,
                                            None => {
                                                actual == first_domain
                                                    || self.v_conv(actual, first_domain)?
                                            }
                                        }
                                    };
                                    if !ok {
                                        return Err(Bail(line!()));
                                    }
                                }
                                if body_uses_arg {
                                    self.v_delay_thinned(arg, arg_env, sub)?
                                } else {
                                    first_domain
                                }
                            };
                            frame.push(value);
                            if i > 0
                                && let Node::Pi(next_dom, next_body) = *self.arena.get(body)
                            {
                                dom_expr = Some(next_dom);
                                body = next_body;
                                continue;
                            }
                            ty = self.v_eval_in_frame(body, clo.env, frame.as_slice(), clo_sub)?;
                            break;
                        }
                    } else {
                        i -= 1;
                        let arg = slice[i];
                        if check {
                            let actual = self.v_infer(arg, env, sub, true)?;
                            if actual != first_domain && !self.v_conv(actual, first_domain)? {
                                if nbe_debug() {
                                    let a = self.v_whnf(actual)?;
                                    let d = self.v_whnf(first_domain)?;
                                    eprintln!(
                                        "MISMATCH\n  actual {}\n  domain {}",
                                        self.v_show(a, 4),
                                        self.v_show(d, 4)
                                    );
                                }
                                return Err(Bail(line!()));
                            }
                        }
                        let value = self.v_delay(arg, env, sub)?;
                        ty = self.v_inst(clo, value)?;
                    }
                }
                Ok(ty)
            }
            Node::Lam(domain, body) => {
                let (_, dom_closed) = self.arena.node_and_closed(domain);
                let dom_env = if dom_closed {
                    None
                } else {
                    self.v_thin_env(domain, env)
                };
                if check {
                    let sort = self.v_infer_thinned(domain, dom_env, dom_closed, sub, true)?;
                    self.v_ensure_sort(sort)?;
                }
                let domain_value = self.v_delay_thinned(domain, dom_env, sub)?;
                if check {
                    let level = env_next_lvl(&self.nbe.bump, env);
                    self.v_with_local(level, domain_value, |this, local| {
                        let inner = this.v_push(env, local);
                        this.v_infer(body, inner, sub, true).map(|_| ())
                    })?;
                }
                Ok(self
                    .nbe
                    .alloc_binder(ValTag::Pi, domain_value, Clo::new(env, body, sub, true)))
            }
            Node::Pi(domain, body) => {
                let (_, dom_closed) = self.arena.node_and_closed(domain);
                let dom_env = if dom_closed {
                    None
                } else {
                    self.v_thin_env(domain, env)
                };
                let a = self.v_infer_thinned(domain, dom_env, dom_closed, sub, check)?;
                let a = self.v_ensure_sort(a)?;
                let body_mask = self.arena.bvar_mask(body);
                let body_uses_0 =
                    (body_mask & (1 | crate::arena::interner::BVAR_MASK_OVERFLOW)) != 0;
                let b = if !body_uses_0 {
                    let b = if body_mask == 0 {
                        self.v_infer_thinned(body, None, true, sub, check)?
                    } else {
                        let dummy = self.nbe.alloc_sort(Univ::ZERO);
                        let inner = self.v_push(env, dummy);
                        self.v_infer(body, inner, sub, check)?
                    };
                    self.v_ensure_sort(b)?
                } else {
                    let domain_value = self.v_delay_thinned(domain, dom_env, sub)?;
                    let level = env_next_lvl(&self.nbe.bump, env);
                    self.v_with_local(level, domain_value, |this, local| {
                        let inner = this.v_push(env, local);
                        let b = this.v_infer(body, inner, sub, check)?;
                        this.v_ensure_sort(b)
                    })?
                };
                let univ = self.v_imax_univ(a, b);
                Ok(self.nbe.alloc_sort(univ))
            }
            Node::Let(ty, value, body) => {
                let (_, val_closed) = self.arena.node_and_closed(value);
                let val_env = if val_closed {
                    None
                } else {
                    self.v_thin_env(value, env)
                };
                if check {
                    let (_, ty_closed) = self.arena.node_and_closed(ty);
                    let ty_env = if ty_closed {
                        None
                    } else {
                        self.v_thin_env(ty, env)
                    };
                    let sort = self.v_infer_thinned(ty, ty_env, ty_closed, sub, true)?;
                    self.v_ensure_sort(sort)?;
                    let expected = self.v_eval_thinned(ty, ty_env, ty_closed, sub)?;
                    let actual = self.v_infer_thinned(value, val_env, val_closed, sub, true)?;
                    if !self.v_conv(actual, expected)? {
                        return Err(Bail(line!()));
                    }
                }
                let value = self.v_delay_thinned(value, val_env, sub)?;
                let inner = self.v_push(env, value);
                self.v_infer(body, inner, sub, check)
            }
            Node::Proj(name, index, structure) => {
                let (_, s_closed) = self.arena.node_and_closed(structure);
                let s_env = if s_closed {
                    None
                } else {
                    self.v_thin_env(structure, env)
                };
                let inferred = if check {
                    Some(self.v_infer_thinned(structure, s_env, s_closed, sub, true)?)
                } else {
                    None
                };
                let structure_term = structure;
                let structure = self.v_delay_thinned(structure, s_env, sub)?;
                let r = self.v_proj_type(name, index, structure);
                if r.is_err() && nbe_debug() {
                    eprintln!("PROJTERM {}", self.render_bounded(term, 60));
                    eprintln!("  STRUCTTERM {} closed {s_closed}", self.render_bounded(structure_term, 60));
                    if let Some(i) = inferred {
                        eprintln!("  INFERRED {}", self.v_show(i, 5));
                    }
                }
                r
            }
            Node::Nat(_) => self.v_literal_type(true),
            Node::String(_) => self.v_literal_type(false),
            Node::Local(_) | Node::ErasedProof => Err(Bail(line!())),
        }
    }

    // ------------------------------------------------------------------
    // Conversion

    #[inline]
    fn v_unwrap_forced(&self, mut v: VPtr) -> VPtr {
        while v.tag(&self.nbe.bump) == ValTag::Thunk
            && let Some(f) = v.as_thunk(&self.nbe.bump).force.get()
        {
            v = f;
        }
        v
    }

    /// Compare `actual` against `eval(expr, base + frame, sub)` without
    /// allocating NbE `VPtr`s for `expr` whenever `expr`'s syntax matches
    /// `actual` directly (falls back to `v_eval_in_frame` + `v_conv` on miss).
    #[inline]
    fn v_conv_expr(
        &mut self,
        actual: VPtr,
        expr: ExprId,
        base: Env,
        frame: &[VPtr],
        sub: u32,
    ) -> R<bool> {
        if let Some(eq) = self.v_match_expr(actual, expr, base, frame, sub, 0)? {
            return Ok(eq);
        }
        let dom = self.v_eval_in_frame(expr, base, frame, sub)?;
        if actual == dom {
            pcount(PC::ConvSameFast, 1);
            return Ok(true);
        }
        self.v_conv(actual, dom)
    }

    fn v_match_expr(
        &mut self,
        actual: VPtr,
        expr: ExprId,
        base: Env,
        frame: &[VPtr],
        sub: u32,
        depth: u8,
    ) -> R<Option<bool>> {
        if depth > 32 {
            return Ok(None);
        }
        // Substitution helpers already bypass parameter-free universes.
        // Matching syntax alone needs no metadata lookup or normalized key.
        match *self.arena.get(expr) {
            Node::Bvar(idx) => {
                let dom = self.v_frame_lookup(base, frame, idx)?;
                if actual == dom {
                    pcount(PC::ConvSameFast, 1);
                    return Ok(Some(true));
                }
                Ok(Some(self.v_conv(actual, dom)?))
            }
            Node::Sort(u) => {
                let a = self.v_unwrap_forced(actual);
                if a.tag(&self.nbe.bump) == ValTag::Sort {
                    let u = self.v_subst_univ(u, sub);
                    let au = a.as_sort(&self.nbe.bump).univ;
                    if au == u || self.v_level_eq(au, u)? {
                        pcount(PC::ConvSameFast, 1);
                        return Ok(Some(true));
                    }
                    return Ok(Some(false));
                }
                Ok(None)
            }
            Node::Const(name, levels) => {
                let a = self.v_unwrap_forced(actual);
                if a.tag(&self.nbe.bump) == ValTag::NeuConst {
                    let ca = a.as_neu_const(&self.nbe.bump);
                    if ca.len == 0 && ca.name == name {
                        let levels = self.v_subst_levels(levels, sub);
                        if ca.levels == levels || self.v_levels_eq(ca.levels, levels)? {
                            pcount(PC::ConvSameFast, 1);
                            return Ok(Some(true));
                        }
                    }
                }
                Ok(None)
            }
            Node::Nat(lit) => {
                let a = self.v_unwrap_forced(actual);
                if a.tag(&self.nbe.bump) == ValTag::NatSmall
                    && lit.to_u64() == Some(a.as_nat_small(&self.nbe.bump).n)
                {
                    pcount(PC::ConvSameFast, 1);
                    return Ok(Some(true));
                }
                Ok(None)
            }
            Node::App(..) => {
                let mut a = self.v_unwrap_forced(actual);
                if depth == 0 && a.tag(&self.nbe.bump) == ValTag::Thunk {
                    a = self.v_force(a)?;
                }
                if a.tag(&self.nbe.bump) != ValTag::NeuConst {
                    return Ok(None);
                }
                let mut args_rev = SmallBuf::<ExprId, 16>::new();
                let mut head = expr;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    args_rev.push(arg);
                    head = fun;
                }
                let Node::Const(name, levels) = *self.arena.get(head) else {
                    return Ok(None);
                };
                let n = args_rev.as_slice().len();
                let (ca_name, ca_levels, ca_len) = {
                    let ca = a.as_neu_const(&self.nbe.bump);
                    (ca.name, ca.levels, ca.len as usize)
                };
                if ca_name != name || ca_len != n {
                    return Ok(None);
                }
                let levels = self.v_subst_levels(levels, sub);
                if ca_levels != levels && !self.v_levels_eq(ca_levels, levels)? {
                    return Ok(None);
                }
                let Some((flags, proj_arg, branch_arg)) = self
                    .nbe_fast_const(name)
                    .map(|fc| (fc.flags, fc.proj_arg, fc.branch_arg))
                else {
                    return Ok(None);
                };
                if (flags & (FLAG_RECURSOR | FLAG_QUOTIENT)) != 0
                    || proj_arg != 0
                    || branch_arg != 0
                {
                    return Ok(None);
                }
                let is_inductive = (flags & super::FLAG_INDUCTIVE) != 0;
                let proof_mask = if n <= 63 {
                    self.v_proof_args_63_readonly(name)
                } else {
                    0
                };
                let args_slice = args_rev.as_slice();
                for i in 0..n {
                    if proof_mask != 0 && (proof_mask & (1u64 << i)) != 0 {
                        continue;
                    }
                    let ai = a.neu_arg(&self.nbe.bump, i);
                    let ei = args_slice[n - 1 - i];
                    match self.v_match_expr(ai, ei, base, frame, sub, depth + 1)? {
                        Some(true) => continue,
                        Some(false) => {
                            return Ok(if is_inductive { Some(false) } else { None });
                        }
                        None => {
                            let di = self.v_eval_in_frame(ei, base, frame, sub)?;
                            if ai != di && !self.v_conv(ai, di)? {
                                return Ok(if is_inductive { Some(false) } else { None });
                            }
                        }
                    }
                }
                Ok(Some(true))
            }
            _ => Ok(None),
        }
    }

    fn v_conv(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        if a == b {
            pcount(PC::ConvSameFast, 1);
            return Ok(true);
        }
        let soft_before = self.nbe.soft_bails;
        let fb_before = self.nbe.fast_bool_uses;
        let a = self.v_unwrap_forced(a);
        let b = self.v_unwrap_forced(b);
        if a == b {
            pcount(PC::ConvSameFast, 1);
            return Ok(true);
        }
        let mut fuel = 4;
        if self.v_same(a, b, &mut fuel) {
            pcount(PC::ConvSameFast, 1);
            return Ok(true);
        }
        if let Some(result) = self.nbe.conv_cache.get(a, b) {
            pcount(PC::ConvHit, 1);
            return Ok(result);
        }
        if fuel == 0 && self.v_same(a, b, &mut 64) {
            pcount(PC::ConvSameFast, 1);
            return Ok(true);
        }
        pcount(PC::ConvMiss, 1);
        self.v_enter()?;
        let result = self.v_conv_uncached(a, b);
        self.v_leave();
        let result = match result {
            // Not shown equal, and never cached: a taint like a soft bail.
            Err(Bail(ILL_TYPED_LINE)) => {
                self.nbe.soft_bails += 1;
                return Ok(false);
            }
            result => result?,
        };
        // Negative results are only cached when this computation stayed
        // within the full budget and never took a fast-bool shortcut: a
        // `false` produced under a lowered soft cap (or by the fast-bool
        // evaluator) can mean "not proven equal here" rather than a
        // definitive mismatch, and caching it poisons later comparisons
        // of the same pair in other contexts (observed on CategoryTheory
        // eta/comp lemmas and `Units.ext`).
        let untainted = self.nbe.soft_bails == soft_before && self.nbe.fast_bool_uses == fb_before;
        if result || untainted {
            self.nbe.conv_cache.insert(a, b, result);
        }
        let fa = self.v_unwrap_forced(a);
        let fb = self.v_unwrap_forced(b);
        if (result || untainted) && (fa != a || fb != b) && fa != fb {
            self.nbe.conv_cache.insert(fa, fb, result);
        }
        Ok(result)
    }

    #[inline(always)]
    fn v_bool_const(&self, v: VPtr) -> Option<bool> {
        if Some(v) == self.nbe.bool_true_val {
            Some(true)
        } else if Some(v) == self.nbe.bool_false_val {
            Some(false)
        } else {
            None
        }
    }

    #[inline(always)]
    fn v_has_bool_atom(&self, a: VPtr, b: VPtr) -> bool {
        let t = self.nbe.bool_true_val;
        let f = self.nbe.bool_false_val;
        (t.is_some() && (Some(a) == t || Some(b) == t))
            || (f.is_some() && (Some(a) == f || Some(b) == f))
    }

    /// Whether a constant applied at `levels` can be handed to `fast_eval` by
    /// name. Evaluation never depends on universe levels: the evaluator's
    /// compiler maps `Const(name, levels)` to the same definition for any
    /// levels, refusing only a level count that differs from the constant's
    /// parameter count, and so does this.
    fn fast_eval_levels_fit(&self, name: Name, levels: Levels) -> bool {
        self.nbe_visible_constant(&name)
            .is_some_and(|constant| constant.params.len() == levels.len())
    }

    fn v_as_fast_arg(
        &self,
        v: VPtr,
        depth: u32,
        remaining: &mut u32,
    ) -> Option<super::fast_eval::FastArg> {
        use super::fast_eval::FastArg;
        if depth == 0 || *remaining == 0 {
            return None;
        }
        *remaining -= 1;
        match v.tag(&self.nbe.bump) {
            ValTag::Thunk => {
                let t = v.as_thunk(&self.nbe.bump);
                if t.env.is_none() && t.sub == 0 {
                    return Some(FastArg::Expr(t.term));
                }
                if let Some(forced) = t.force.get() {
                    return self.v_as_fast_arg(forced, depth - 1, remaining);
                }
                None
            }
            ValTag::NatSmall => Some(FastArg::Nat(v.as_nat_small(&self.nbe.bump).n)),
            ValTag::NeuConst => {
                let c = v.as_neu_const(&self.nbe.bump);
                if c.len > *remaining || !self.fast_eval_levels_fit(c.name, c.levels) {
                    return None;
                }
                if c.len == 0 {
                    return Some(FastArg::Const0(c.name));
                }
                let mut args = Vec::with_capacity(c.len as usize);
                for i in 0..c.len as usize {
                    args.push(self.v_as_fast_arg(v.neu_arg(&self.nbe.bump, i), depth - 1, remaining)?);
                }
                Some(FastArg::App(c.name, args))
            }
            _ => None,
        }
    }

    /// Recover closed source terms without traversing or expanding a shared
    /// value graph. Do not drop universe substitutions or applied arguments.
    fn v_closed_expr(&mut self, v: VPtr) -> Option<ExprId> {
        match v.tag(&self.nbe.bump) {
            ValTag::Thunk => {
                let t = v.as_thunk(&self.nbe.bump);
                if t.sub == 0
                    && self.arena.highest_bvar(t.term).is_none()
                    && self.arena.highest_local(t.term).is_none()
                {
                    return Some(t.term);
                }
                None
            }
            ValTag::NeuConst => {
                let c = v.as_neu_const(&self.nbe.bump);
                if !c.levels.is_empty() || c.len != 0 {
                    return None;
                }
                Some(self.intern(Node::Const(c.name, Levels::empty())))
            }
            _ => None,
        }
    }

    /// Try to refute a conversion between two closed values with the fast
    /// evaluator, which shows them different only when they reduce to
    /// different constructors or literals of a type outside `Prop` at the
    /// same data position (so the kernel would find them different too).
    ///
    /// A first attempt has a small budget. If it is inconclusive and no
    /// other conversion is being raced, this one is: as it keeps unfolding,
    /// `v_race_tick` retries with budgets at least four times the last,
    /// paid from an allowance of `DISPROVE_RATIO` fast steps per NbE step
    /// of the declaration, so an inconclusive race costs a bounded multiple
    /// of the NbE work it races. A refutation is also recorded for the
    /// kernel's fallback of the declaration (`Kernel::known_refuted_closed`).
    fn v_race_disprove(&mut self, a: VPtr, b: VPtr) -> bool {
        const FIRST_BUDGET: u64 = 200_000;
        let Some(ta) = self.v_closed_expr(a) else {
            return false;
        };
        let Some(tb) = self.v_closed_expr(b) else {
            return false;
        };
        let (refuted, used) = self.fast_eval_disprove_closed_metered(ta, tb, FIRST_BUDGET);
        self.nbe.spec_fast_steps = self.nbe.spec_fast_steps.saturating_add(used);
        if !refuted && used >= FIRST_BUDGET && self.nbe.race.is_none() {
            self.nbe.race = Some(DisproveRace {
                a: ta,
                b: tb,
                last_budget: FIRST_BUDGET,
                refuted: false,
            });
        }
        refuted
    }

    /// A later attempt of the active race, when its allowance has grown
    /// enough; unwinds to the raced conversion (`RACE_BAIL_LINE`) once the
    /// two sides are refuted.
    #[cold]
    #[inline(never)]
    fn v_race_tick(&mut self) -> R<()> {
        let Some(race) = self.nbe.race else {
            return Ok(());
        };
        if race.refuted {
            self.nbe.soft_bails += 1;
            return Err(Bail(RACE_BAIL_LINE));
        }
        let allowance = DISPROVE_RATIO
            .saturating_mul(self.nbe.steps)
            .saturating_sub(self.nbe.spec_fast_steps);
        if allowance < race.last_budget.saturating_mul(4) {
            return Ok(());
        }
        let (refuted, used) = self.fast_eval_disprove_closed_metered(race.a, race.b, allowance);
        self.nbe.spec_fast_steps = self.nbe.spec_fast_steps.saturating_add(used);
        self.nbe.race = Some(DisproveRace {
            last_budget: allowance,
            refuted,
            ..race
        });
        if refuted {
            // Results of conversions cut short on the way out (here or at
            // a later tick, if a probe absorbs this one) are not
            // definitive: keep them out of the caches.
            self.nbe.soft_bails += 1;
            return Err(Bail(RACE_BAIL_LINE));
        }
        Ok(())
    }

    /// Fast closed-Boolean evaluation shortcut for `decide ... = true/false`
    /// comparisons, using the copying-GC IR evaluator (`fast_eval`).
    fn v_try_fast_bool(&mut self, a: VPtr, b: VPtr, forced: bool) -> Option<bool> {
        let fa = self.v_unwrap_forced(a);
        let fb = self.v_unwrap_forced(b);
        let (target, other) = match (self.v_bool_const(fa), self.v_bool_const(fb)) {
            (Some(t), None) => (t, b),
            (None, Some(t)) => (t, a),
            _ => return None,
        };
        // Trigger immediately on `Decidable.decide` (closed reflection proofs),
        // when `forced` (after spending steps inside `v_conv_uncached`), or
        // once NbE has already spent significant steps on a closed Bool term.
        if other.tag(&self.nbe.bump) == ValTag::Thunk {
            let t = other.as_thunk(&self.nbe.bump);
            if t.env.is_none() && t.sub == 0 {
                if !forced && self.nbe.steps < 50_000 {
                    let (head, _) = self.arena.application_shape(t.term);
                    let is_decide = matches!(
                        self.arena.get(head),
                        Node::Const(name, _) if *name == self.nbe.known_names.decide()
                    );
                    if !is_decide {
                        return None;
                    }
                }
                let res = self.fast_eval_bool_expr(t.term)?;
                self.nbe.fast_bool_uses += 1;
                self.nbe_record_order(self.order_limit.map_or(u32::MAX, |l| l.saturating_sub(1)));
                return Some(res == target);
            }
        }
        let other = self.v_unwrap_forced(other);
        if other.tag(&self.nbe.bump) == ValTag::NeuConst {
            let c = other.as_neu_const(&self.nbe.bump);
            if !forced && c.name != self.nbe.known_names.decide() && self.nbe.steps < 50_000 {
                return None;
            }
            // FastArg is a tree. Bound the total expansion of shared values,
            // not just the depth; on exhaustion continue ordinary conversion.
            let mut remaining = 4096;
            if c.len > remaining || !self.fast_eval_levels_fit(c.name, c.levels) {
                return None;
            }
            let mut args = Vec::with_capacity(c.len as usize);
            for i in 0..c.len as usize {
                args.push(self.v_as_fast_arg(other.neu_arg(&self.nbe.bump, i), 64, &mut remaining)?);
            }
            let res = self.fast_eval_bool_app(c.name, &args)?;
            self.nbe.fast_bool_uses += 1;
            self.nbe_record_order(self.order_limit.map_or(u32::MAX, |l| l.saturating_sub(1)));
            return Some(res == target);
        }
        None
    }

    /// Whether two values share the same non-constructor head (so comparing
    /// projection arguments directly can succeed without unfolding).
    fn v_same_non_ctor_head(&mut self, s1: VPtr, s2: VPtr, ctor: Option<Name>) -> R<bool> {
        let s1 = self.v_force(s1)?;
        let s2 = self.v_force(s2)?;
        if s1 == s2 {
            return Ok(true);
        }
        match (s1.tag(&self.nbe.bump), s2.tag(&self.nbe.bump)) {
            (ValTag::NeuConst, ValTag::NeuConst) => {
                let (c1, c2) = (s1.as_neu_const(&self.nbe.bump), s2.as_neu_const(&self.nbe.bump));
                Ok(c1.name == c2.name && Some(c1.name) != ctor)
            }
            (ValTag::NeuLocal, ValTag::NeuLocal) => {
                Ok(s1.as_neu_local(&self.nbe.bump).local == s2.as_neu_local(&self.nbe.bump).local)
            }
            (ValTag::NeuProj, ValTag::NeuProj) => {
                let (p1, p2) = (s1.as_neu_proj(&self.nbe.bump), s2.as_neu_proj(&self.nbe.bump));
                Ok(p1.name == p2.name && p1.index == p2.index)
            }
            _ => Ok(false),
        }
    }

    /// Whether `expr` is closed or is a nested branch-eliminator application
    /// whose own scrutinee is closed (up to `depth` levels).
    fn expr_scrutinee_reduces(&self, mut expr: ExprId, mut depth: u8) -> bool {
        loop {
            let (node, closed) = self.arena.node_and_closed(expr);
            if closed {
                return true;
            }
            if depth == 0 {
                return false;
            }
            if !matches!(*node, Node::App(..)) {
                return false;
            }
            let mut args_rev = [expr; 16];
            let mut argc = 0usize;
            let mut head = expr;
            while let Node::App(fun, arg) = *self.arena.get(head) {
                if argc < args_rev.len() {
                    args_rev[argc] = arg;
                }
                argc += 1;
                head = fun;
            }
            if argc > args_rev.len() {
                return false;
            }
            let Node::Const(name, _) = *self.arena.get(head) else {
                return false;
            };
            let Some(fc) = self.fast_const(name) else {
                return false;
            };
            if fc.branch_arg == 0 || argc < fc.branch_arity as usize {
                return false;
            }
            let idx = (fc.branch_arg - 1) as usize;
            if idx >= argc {
                return false;
            }
            expr = args_rev[argc - 1 - idx];
            depth -= 1;
        }
    }

    /// Whether a branch scrutinee value is closed or is a nested branch
    /// eliminator whose own scrutinee is closed (up to `depth` levels).
    fn v_scrutinee_reduces(&self, v: VPtr, depth: u8) -> bool {
        let v = self.v_unwrap_forced(v);
        if v.next_lvl(&self.nbe.bump) == 0 {
            return true;
        }
        if depth == 0 {
            return false;
        }
        match v.tag(&self.nbe.bump) {
            ValTag::NeuConst => {
                let c = v.as_neu_const(&self.nbe.bump);
                let Some(fc) = self.fast_const(c.name) else {
                    return false;
                };
                if fc.branch_arg == 0 || (c.len as usize) < (fc.branch_arity as usize) {
                    return false;
                }
                let idx = (fc.branch_arg - 1) as usize;
                idx < c.len as usize && self.v_scrutinee_reduces(v.neu_arg(&self.nbe.bump, idx), depth - 1)
            }
            ValTag::Thunk => self.expr_scrutinee_reduces(v.as_thunk(&self.nbe.bump).term, depth),
            _ => false,
        }
    }

    /// Whether `(a, b)` compares a closed `Bool` value against `Bool.true` /
    /// `Bool.false` and is eligible for the `fast_eval` shortcut on budget hit.
    fn v_is_fast_bool_candidate(&self, a: VPtr, b: VPtr) -> bool {
        let fa = self.v_unwrap_forced(a);
        let fb = self.v_unwrap_forced(b);
        let other = match (self.v_bool_const(fa), self.v_bool_const(fb)) {
            (Some(_), None) => b,
            (None, Some(_)) => a,
            _ => return false,
        };
        if other.tag(&self.nbe.bump) == ValTag::Thunk {
            let t = other.as_thunk(&self.nbe.bump);
            if t.env.is_none() && t.sub == 0 {
                return true;
            }
        }
        let other = self.v_unwrap_forced(other);
        other.tag(&self.nbe.bump) == ValTag::NeuConst
            && other.as_neu_const(&self.nbe.bump).levels.is_empty()
            && other.next_lvl(&self.nbe.bump) == 0
    }

    fn v_conv_uncached(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        let saved_hard = self.nbe.hard_step_limit;
        let saved_cap = self.nbe.step_cap;
        if self.nbe.conv_depth == 0 {
            let conv_limit = saved_hard.min(self.nbe.steps.saturating_add(CONV_STEP_LIMIT));
            self.nbe.hard_step_limit = conv_limit;
            self.nbe.step_cap = saved_cap.min(conv_limit);
        }
        self.nbe.conv_depth += 1;
        let res = self.v_conv_uncached_inner(a, b);
        self.nbe.conv_depth -= 1;
        if self.nbe.conv_depth == 0 {
            self.nbe.hard_step_limit = saved_hard;
            self.nbe.step_cap = saved_cap;
        }
        res
    }

    fn v_conv_uncached_inner(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        if self.v_has_bool_atom(a, b) {
            if let Some(equal) = self.v_try_fast_bool(a, b, false) {
                return Ok(equal);
            }
            if self.nbe.step_cap == self.nbe.hard_step_limit && self.v_is_fast_bool_candidate(a, b)
            {
                let old_cap = self.nbe.step_cap;
                self.nbe.step_cap = old_cap.min(self.nbe.steps.saturating_add(2_000));
                let res = self.v_conv_uncached_body(a, b);
                self.nbe.step_cap = old_cap;
                match res {
                    Err(Bail(SOFT_BAIL_LINE)) => {
                        if let Some(equal) = self.v_try_fast_bool(a, b, true) {
                            return Ok(equal);
                        }
                        return self.v_conv_uncached_body(a, b);
                    }
                    other => return other,
                }
            }
        }
        self.v_conv_uncached_body(a, b)
    }

    fn v_conv_uncached_body(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        if self.nbe.race.is_some() {
            return self.v_conv_uncached_body_inner(a, b);
        }
        let result = self.v_conv_uncached_body_inner(a, b);
        // A race started by this conversion ends with it.
        match (self.nbe.race.take(), result) {
            (Some(race), Err(Bail(RACE_BAIL_LINE))) if race.refuted => {
                self.nbe_record_order(self.order_limit.map_or(u32::MAX, |l| l.saturating_sub(1)));
                Ok(false)
            }
            (_, result) => result,
        }
    }

    fn v_conv_uncached_body_inner(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        let (orig_a, orig_b) = (a, b);
        let start_steps = self.v_conversion_steps();
        let mut tried_fast_bool = false;
        let (fa, fb) = (self.v_force(a)?, self.v_force(b)?);
        if fa == fb {
            return Ok(true);
        }
        let (a, b) = (fa, fb);
        if a != orig_a || b != orig_b {
            if let Some(result) = self.nbe.conv_cache.get(a, b) {
                pcount(PC::ConvHit, 1);
                return Ok(result);
            }
            if self.v_same(a, b, &mut 64) {
                pcount(PC::ConvSameFast, 1);
                return Ok(true);
            }
            if self.v_has_bool_atom(a, b)
                && let Some(equal) = self.v_try_fast_bool(a, b, false)
            {
                return Ok(equal);
            }
        }
        self.v_step()?;
        let (ta, tb) = (a.tag(&self.nbe.bump), b.tag(&self.nbe.bump));
        if ta == ValTag::Sort && tb == ValTag::Sort {
            return self.v_level_eq(a.as_sort(&self.nbe.bump).univ, b.as_sort(&self.nbe.bump).univ);
        }
        // Ultra-fast path for same-head non-recursor `NeuConst` pairs (covers
        // ~90% of post-force `v_conv_uncached` calls): skips redundant
        // `v_whnf_core`, `v_proof_irrelevance`, `v_same_head`, and 5 extra
        // `fast_const` lookups when the head is known not-a-proof and has no
        // special projection/branch dispatch.
        if ta == ValTag::NeuConst && tb == ValTag::NeuConst {
            let (ca, cb) = (a.as_neu_const(&self.nbe.bump), b.as_neu_const(&self.nbe.bump));
            if ca.name == cb.name && ca.len == cb.len && ca.levels == cb.levels {
                let (cname, clen) = (ca.name, ca.len);
                if let Some((flags, proj_arg, branch_arg)) = self
                    .nbe_fast_const(cname)
                    .map(|fc| (fc.flags, fc.proj_arg, fc.branch_arg))
                    && (flags & (FLAG_RECURSOR | FLAG_QUOTIENT)) == 0
                    && proj_arg == 0
                    && branch_arg == 0
                    && self.v_not_proof_const_fast(cname, clen)
                {
                    let unfoldable = (flags & FLAG_HAS_VALUE) != 0;
                    if self.v_args_eq_const(a, b, cname, clen as usize, unfoldable)? {
                        return Ok(true);
                    }
                    if (flags & super::FLAG_INDUCTIVE) != 0 {
                        return Ok(false);
                    }
                }
            }
        }
        let mut a = self.v_whnf_core(a)?;
        let mut b = self.v_whnf_core(b)?;
        if a == b {
            return Ok(true);
        }
        if let Some(result) = self.v_proof_irrelevance(a, b)? {
            return Ok(result);
        }
        let mut a_stuck = false;
        let mut b_stuck = false;
        loop {
            self.v_step()?;
            // `decide (b = true)` reduces to `b` itself: rewrite eagerly so
            // the unfolding order below cannot dive into evaluating `b`
            // (e.g. unfolding `Nat.allTR.loop`) before the syntactic match.
            if a.tag(&self.nbe.bump) == ValTag::NeuConst
                && a.as_neu_const(&self.nbe.bump).name == self.nbe.known_names.decide()
                && let Some(bv) = self.v_decide_eq_bool_arg(a)?
            {
                a = self.v_whnf_core(bv)?;
                a_stuck = false;
                if a == b {
                    return Ok(true);
                }
            }
            if b.tag(&self.nbe.bump) == ValTag::NeuConst
                && b.as_neu_const(&self.nbe.bump).name == self.nbe.known_names.decide()
                && let Some(bv) = self.v_decide_eq_bool_arg(b)?
            {
                b = self.v_whnf_core(bv)?;
                b_stuck = false;
                if a == b {
                    return Ok(true);
                }
            }
            if !tried_fast_bool && self.v_conversion_steps() - start_steps >= 4_000 {
                tried_fast_bool = true;
                if let Some(equal) = self
                    .v_try_fast_bool(orig_a, orig_b, true)
                    .or_else(|| self.v_try_fast_bool(a, b, true))
                {
                    return Ok(equal);
                }
                if orig_a.tag(&self.nbe.bump) == ValTag::Thunk
                    && orig_b.tag(&self.nbe.bump) == ValTag::Thunk
                {
                    let ta = orig_a.as_thunk(&self.nbe.bump);
                    let tb = orig_b.as_thunk(&self.nbe.bump);
                    // Closed terms may sit in captured-env thunks; the fast
                    // evaluator re-checks closedness on the terms themselves.
                    if ta.sub == 0
                        && tb.sub == 0
                        && let Some(true) =
                            self.fast_eval_nat_eq_closed(ta.term, tb.term, 200_000)
                    {
                        self.nbe_record_order(
                            self.order_limit.map_or(u32::MAX, |l| l.saturating_sub(1)),
                        );
                        return Ok(true);
                    }
                }
                if self.v_race_disprove(orig_a, orig_b) {
                    self.nbe_record_order(
                        self.order_limit.map_or(u32::MAX, |l| l.saturating_sub(1)),
                    );
                    return Ok(false);
                }
            }
            if let Some(result) = self.v_conv_structural(a, b)? {
                return Ok(result);
            }
            let ua = if a_stuck { None } else { self.v_unfold_info(a) };
            let ub = if b_stuck { None } else { self.v_unfold_info(b) };
            // Like Lean's try_unfold_proj_app, expose a projected field
            // before unfolding the opposite definition. Otherwise we can
            // unroll a recursive tail past the point where both sides match.
            let projection = match (a.tag(&self.nbe.bump), b.tag(&self.nbe.bump)) {
                (ValTag::NeuProj, ValTag::NeuConst) if !a_stuck && ub.is_some() => Some(&mut a),
                (ValTag::NeuConst, ValTag::NeuProj) if !b_stuck && ua.is_some() => Some(&mut b),
                _ => None,
            };
            if let Some(proj) = projection
                && let Some(reduced) = self.v_proj_extract(*proj)?
            {
                *proj = self.v_whnf_core(reduced)?;
                if a == b {
                    return Ok(true);
                }
                continue;
            }
            match (ua, ub) {
                (None, None) => return self.v_conv_stuck(a, b),
                (Some((x, a_nat, ba)), Some((y, b_nat, bb))) => {
                    // When a symbolic native `Nat` op cannot evaluate natively,
                    // prefer unfolding the other side first rather than expanding
                    // `Nat.add`/`Nat.sub`/`Nat.ble` in unary.
                    let forward_a = !a_nat && !b_nat && x < y && self.v_forwards_to(a, b);
                    let forward_b = !a_nat && !b_nat && y < x && self.v_forwards_to(b, a);
                    if (a_nat && !b_nat) || forward_b {
                        match self.v_try_unfold_core(b)? {
                            Some(next) => {
                                b = next;
                                b_stuck = false;
                            }
                            None => b_stuck = true,
                        }
                    } else if (b_nat && !a_nat) || forward_a {
                        match self.v_try_unfold_core(a)? {
                            Some(next) => {
                                a = next;
                                a_stuck = false;
                            }
                            None => a_stuck = true,
                        }
                    } else if ba && !bb {
                        match self.v_try_unfold_core(a)? {
                            Some(next) => {
                                a = next;
                                a_stuck = false;
                            }
                            None => a_stuck = true,
                        }
                    } else if bb && !ba {
                        match self.v_try_unfold_core(b)? {
                            Some(next) => {
                                b = next;
                                b_stuck = false;
                            }
                            None => b_stuck = true,
                        }
                    } else if x == y {
                        // `v_conv_structural` above already checked `v_same_head && v_args_eq`.
                        if self.v_same_head(a, b)? {
                            match self.v_try_unfold_core(a)? {
                                Some(next) => {
                                    a = next;
                                    a_stuck = false;
                                }
                                None => a_stuck = true,
                            }
                            match self.v_try_unfold_core(b)? {
                                Some(next) => {
                                    b = next;
                                    b_stuck = false;
                                }
                                None => b_stuck = true,
                            }
                        } else {
                            let a1 = self.v_try_unfold_core(a)?;
                            match a1 {
                                Some(a1) => {
                                    if a1 == b || self.v_same_head(a1, b)? {
                                        a = a1;
                                        a_stuck = false;
                                    } else {
                                        match self.v_try_unfold_core(b)? {
                                            Some(b1) => {
                                                if a == b1 || self.v_same_head(a, b1)? {
                                                    b = b1;
                                                    b_stuck = false;
                                                } else {
                                                    a = a1;
                                                    a_stuck = false;
                                                    b = b1;
                                                    b_stuck = false;
                                                }
                                            }
                                            None => {
                                                a = a1;
                                                a_stuck = false;
                                                b_stuck = true;
                                            }
                                        }
                                    }
                                }
                                None => {
                                    a_stuck = true;
                                }
                            }
                        }
                    } else if x > y {
                        match self.v_try_unfold_core(a)? {
                            Some(next) => {
                                a = next;
                                a_stuck = false;
                            }
                            None => a_stuck = true,
                        }
                    } else {
                        match self.v_try_unfold_core(b)? {
                            Some(next) => {
                                b = next;
                                b_stuck = false;
                            }
                            None => b_stuck = true,
                        }
                    }
                }
                (Some(_), None) => match self.v_try_unfold_core(a)? {
                    Some(next) => {
                        a = next;
                        a_stuck = false;
                    }
                    None => a_stuck = true,
                },
                (None, Some(_)) => match self.v_try_unfold_core(b)? {
                    Some(next) => {
                        b = next;
                        b_stuck = false;
                    }
                    None => b_stuck = true,
                },
            }
            if a == b {
                return Ok(true);
            }
        }
    }

    fn v_try_unfold_core(&mut self, value: VPtr) -> R<Option<VPtr>> {
        if let Some(next) = self.v_native(value)? {
            return Ok(Some(self.v_whnf_core(next)?));
        }
        let Some(unfolded) = self.v_unfold(value)? else {
            return Ok(None);
        };
        Ok(Some(self.v_whnf_core(unfolded)?))
    }

    fn v_level_eq(&mut self, a: Univ, b: Univ) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if let Some(&res) = self.nbe.univ_eq_cache.get(&(a, b)) {
            return Ok(res);
        }
        let res = self
            .level_eq(a, b)
            .map_err(|_| Bail(line!()))?;
        self.nbe.univ_eq_cache.insert((a, b), res);
        Ok(res)
    }

    fn v_levels_eq(&mut self, a: Levels, b: Levels) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if a.len() != b.len() {
            return Ok(false);
        }
        let key = if a.raw() <= b.raw() { (a, b) } else { (b, a) };
        if let Some(&res) = self.nbe.levels_eq_cache.get(&key) {
            return Ok(res);
        }
        let mut res = true;
        for (x, y) in a.iter().zip(b.iter()) {
            if !self.level_eq(*x, *y).map_err(|_| Bail(line!()))? {
                res = false;
                break;
            }
        }
        self.nbe.levels_eq_cache.insert(key, res);
        Ok(res)
    }

    /// Whether two neutral values have the same head (not comparing their
    /// arguments).
    fn v_same_head(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        let (Some((ha, _, na)), Some((hb, _, nb))) = (a.neu_parts(&self.nbe.bump), b.neu_parts(&self.nbe.bump)) else {
            return Ok(false);
        };
        if na != nb {
            return Ok(false);
        }
        match (ha, hb) {
            (Head::Local(i), Head::Local(j)) => Ok(i == j),
            (Head::Const(f, us), Head::Const(g, vs)) => Ok(f == g && self.v_levels_eq(us, vs)?),
            (Head::Proj(f, i, s), Head::Proj(g, j, t)) => {
                Ok(f == g && i == j && self.v_conv(s, t)?)
            }
            _ => Ok(false),
        }
    }

    #[inline]
    fn v_not_proof_const_fast(&self, name: Name, len: u32) -> bool {
        if let Some(shared) = &self.shared_nbe_meta
            && let Some(slot) = shared.not_proof_arity.get(name.raw() as usize)
        {
            let tag = slot.load(std::sync::atomic::Ordering::Relaxed);
            return tag >= 2 && len <= (tag - 2) as u32;
        }
        false
    }

    /// Arguments of a fully-applied constant whose peeled body never
    /// references them (bit `i` set = argument `i` can be skipped when
    /// comparing applications, since both sides reduce to bodies that do
    /// not depend on it).
    fn v_discarded_args(&mut self, name: Name, n: usize) -> u64 {
        if n >= 63 {
            return 0;
        }
        let Some(mut body) = self.nbe_fast_const(name).and_then(|fc| fc.value) else {
            return 0;
        };
        let mut peeled = 0usize;
        while peeled < n && let Node::Lam(_, next) = *self.arena.get(body) {
            body = next;
            peeled += 1;
        }
        if peeled != n {
            return 0;
        }
        let m = self.v_free_bvars(body);
        if (m & (1u64 << 63)) != 0 {
            return 0;
        }
        let mut used = 0u64;
        let mut rem = m;
        while rem != 0 {
            let k = rem.trailing_zeros() as usize;
            if k < n {
                used |= 1u64 << (n - 1 - k);
            }
            rem &= rem - 1;
        }
        (!used) & ((1u64 << n) - 1)
    }

    fn v_args_eq_const(
        &mut self,
        a: VPtr,
        b: VPtr,
        name: Name,
        n: usize,
        unfoldable: bool,
    ) -> R<bool> {
        let (a_ptr, _) = a.neu_args_ptr_len(&self.nbe.bump);
        let (b_ptr, _) = b.neu_args_ptr_len(&self.nbe.bump);
        let proofs = self.proof_args(name, n as u32);
        let discarded = if unfoldable {
            self.v_discarded_args(name, n)
        } else {
            0
        };
        let skip = |i: usize| arg_skipped(Some(&proofs), discarded, i);
        let mut checked_from = n;
        // Also probe stuck constructor heads (e.g. `Prod.mk`): a cheap
        // later field mismatch then refutes without evaluating earlier
        // expensive fields, and `false` here is only conclusive for
        // inductive heads in the caller (injectivity), inconclusive
        // otherwise.
        if n >= 2 && (unfoldable || self.ctor_structures.contains_key(&name)) {
            let Some(end) = self.v_probe_suffix(a, b, Some(&proofs), discarded) else {
                return Ok(false);
            };
            checked_from = end;
        }
        for i in 0..checked_from {
            if skip(i) {
                continue;
            }
            let (ai, bi) = unsafe { (*a_ptr.add(i), *b_ptr.add(i)) };
            if ai == bi {
                continue;
            }
            if !self.v_conv(ai, bi)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether one of the first `n` compared argument pairs is already known
    /// (from an untainted, hence definitive, cached `v_conv`) to differ. The
    /// pairwise comparison is a conjunction, so such a pair refutes it without
    /// first comparing the pairs before it, which for stuck recursors are
    /// their (possibly deep) branches. The first differing pair is compared
    /// first anyway, so only the later ones are looked up.
    fn v_args_known_unequal(
        &self,
        a: VPtr,
        b: VPtr,
        n: usize,
        skip: impl Fn(usize) -> bool,
    ) -> bool {
        let (_, a_len) = a.neu_args_ptr_len(&self.nbe.bump);
        let (_, b_len) = b.neu_args_ptr_len(&self.nbe.bump);
        let mut first = true;
        for i in 0..n.min(a_len).min(b_len) {
            let (ai, bi) = (a.neu_arg(&self.nbe.bump, i), b.neu_arg(&self.nbe.bump, i));
            if ai == bi || skip(i) {
                continue;
            }
            if first {
                first = false;
                continue;
            }
            let (ai, bi) = (self.v_unwrap_forced(ai), self.v_unwrap_forced(bi));
            if ai != bi && self.nbe.conv_cache.get(ai, bi) == Some(false) {
                return true;
            }
        }
        false
    }

    /// The head of `value` when comparing it needs no reduction, for argument
    /// probes: a constant (not a definition still to unfold), a literal or a
    /// sort, already a value or a delayed atom whose forcing is immediate.
    fn v_rigid_head(&self, value: VPtr) -> Option<RigidHead> {
        match value.tag(&self.nbe.bump) {
            ValTag::Thunk => match *self.arena.get(value.as_thunk(&self.nbe.bump).term) {
                Node::Const(name, _) if self.v_const_rigid(name) => Some(RigidHead::Const(name, 0)),
                Node::Nat(n) => n.to_u64().map(RigidHead::Nat),
                Node::String(_) => Some(RigidHead::Str(value.as_thunk(&self.nbe.bump).term)),
                Node::Sort(_) => Some(RigidHead::Sort),
                _ => None,
            },
            ValTag::NeuConst => {
                let c = value.as_neu_const(&self.nbe.bump);
                self.v_const_rigid(c.name).then_some(RigidHead::Const(c.name, c.len))
            }
            ValTag::NatSmall => Some(RigidHead::Nat(value.as_nat_small(&self.nbe.bump).n)),
            ValTag::Str => Some(RigidHead::Str(value.as_str(&self.nbe.bump).term)),
            ValTag::Sort => Some(RigidHead::Sort),
            _ => None,
        }
    }

    /// Whether a constant has no definition to unfold.
    fn v_const_rigid(&self, name: Name) -> bool {
        self.nbe_fast_const(name).is_some_and(|fc| (fc.flags & FLAG_HAS_VALUE) == 0)
    }

    /// Whether an argument probe compares `a` and `b`, which can show a
    /// mismatch without reducing both sides: one side is a rigid atom (a
    /// constant without arguments, a literal or a sort) and the other is not
    /// rigid, or both are rigid and differ. Pairs that would unfold on both
    /// sides, and rigid pairs with one head, are left to the forward
    /// comparison.
    fn v_probe_refutable(&self, a: VPtr, b: VPtr) -> bool {
        // The same constant on both sides is never a pair with differing
        // heads, nor a rigid atom against a reducible side: no lookups.
        let (ua, ub) = (self.v_unwrap_forced(a), self.v_unwrap_forced(b));
        if ua.tag(&self.nbe.bump) == ValTag::NeuConst
            && ub.tag(&self.nbe.bump) == ValTag::NeuConst
            && ua.as_neu_const(&self.nbe.bump).name == ub.as_neu_const(&self.nbe.bump).name
        {
            return false;
        }
        match (self.v_rigid_head(ua), self.v_rigid_head(ub)) {
            (Some(x), Some(y)) => x != y,
            (Some(x), None) | (None, Some(x)) => !matches!(x, RigidHead::Const(_, n) if n > 0),
            (None, None) => false,
        }
    }

    /// None refutes the arguments; otherwise the forward pass must check
    /// the returned prefix. Only a contiguous, proven suffix may be omitted.
    fn v_probe_suffix(
        &mut self,
        a: VPtr,
        b: VPtr,
        proofs: Option<&ProofMask>,
        discarded: u64,
    ) -> Option<usize> {
        let (ap, n) = a.neu_args_ptr_len(&self.nbe.bump);
        let (bp, m) = b.neu_args_ptr_len(&self.nbe.bump);
        if m != n {
            return None;
        }
        // The forward pass already starts with the first unequal pair.
        // Probing it cannot avoid any earlier work, and may time out only
        // to repeat the same comparison under the original budget.
        let first = (0..n).find(|&i| {
            // SAFETY: both spines have n entries and stay pinned until reset.
            unsafe { *ap.add(i) != *bp.add(i) && !arg_skipped(proofs, discarded, i) }
        });
        let Some(first) = first else { return Some(0) };
        let saved_cap = self.nbe.step_cap;
        let saved_soft = self.nbe.soft_bails;
        self.nbe.step_cap = self.nbe.steps.saturating_add(128).min(saved_cap);
        let mut end = n;
        let mut refuted = false;
        for i in (first + 1..n).rev() {
            // SAFETY: both spines have n entries and stay pinned until reset.
            let (x, y) = unsafe { (*ap.add(i), *bp.add(i)) };
            if x != y && !arg_skipped(proofs, discarded, i) {
                if !self.v_probe_refutable(x, y) {
                    continue;
                }
                match self.v_conv(x, y) {
                    Ok(true) => (),
                    Ok(false) if self.nbe.soft_bails == saved_soft => {
                        refuted = true;
                        break;
                    }
                    _ => break,
                }
            }
            if end == i + 1 {
                end = i;
            }
        }
        self.nbe.step_cap = saved_cap;
        self.nbe.soft_bails = saved_soft;
        (!refuted).then_some(end)
    }

    fn v_args_eq(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        let (Some((ha, a_ptr, n)), Some((_, b_ptr, m))) =
            (a.neu_parts(&self.nbe.bump), b.neu_parts(&self.nbe.bump))
        else {
            return Ok(false);
        };
        if n != m {
            return Ok(false);
        }
        let proofs = match ha {
            Head::Const(name, _) => Some(self.proof_args(name, n as u32)),
            _ => None,
        };
        let discarded = match ha {
            Head::Const(name, _) => self.v_discarded_args(name, n),
            _ => 0,
        };
        let skip = |i: usize| arg_skipped(proofs.as_ref(), discarded, i);
        // For unfoldable heads with multiple args, quickly test later
        // non-proof value arguments first with a tiny soft budget so obvious
        // value mismatches fail before comparing large leading typeclass
        // instances; track `checked_from` so arguments already proved equal
        // in reverse are never re-checked in the forward pass.
        let mut checked_from = n;
        if n >= 2
            && (self.v_height(a).is_some()
                || matches!(ha, Head::Const(nm, _) if self.ctor_structures.contains_key(&nm)))
        {
            let Some(end) = self.v_probe_suffix(a, b, proofs.as_ref(), discarded) else {
                return Ok(false);
            };
            checked_from = end;
        }
        // A stuck recursor application lists its minor premises (branches)
        // before its major premise and indices, so the forward pass below
        // would compare the branches first.
        let recursor = matches!(ha, Head::Const(name, _)
            if self.fast_const(name).is_some_and(|fc| fc.flags & FLAG_RECURSOR != 0));
        if recursor && self.v_args_known_unequal(a, b, checked_from, skip) {
            return Ok(false);
        }
        for i in 0..checked_from {
            if skip(i) {
                continue;
            }
            // SAFETY: bump chunks stay pinned for the entire declaration.
            let (ai, bi) = unsafe { (*a_ptr.add(i), *b_ptr.add(i)) };
            if ai == bi {
                continue;
            }
            if !self.v_conv(ai, bi)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Bounded structural equality, without reduction: `false` when unknown.
    fn v_same(&self, a: VPtr, b: VPtr, fuel: &mut u32) -> bool {
        let a = self.v_unwrap_forced(a);
        let b = self.v_unwrap_forced(b);
        if a == b {
            return true;
        }
        if *fuel == 0 {
            return false;
        }
        let ta = a.tag(&self.nbe.bump);
        if ta != b.tag(&self.nbe.bump) {
            return false;
        }
        *fuel -= 1;
        match ta {
            ValTag::Sort => a.as_sort(&self.nbe.bump).univ == b.as_sort(&self.nbe.bump).univ,
            ValTag::NatSmall => a.as_nat_small(&self.nbe.bump).n == b.as_nat_small(&self.nbe.bump).n,
            ValTag::NatBig => a.as_nat_big(&self.nbe.bump).id == b.as_nat_big(&self.nbe.bump).id,
            ValTag::Str => a.as_str(&self.nbe.bump).term == b.as_str(&self.nbe.bump).term,
            ValTag::Thunk => {
                let (x, y) = (a.as_thunk(&self.nbe.bump), b.as_thunk(&self.nbe.bump));
                x.term == y.term && x.sub == y.sub && x.env == y.env
            }
            ValTag::Pi | ValTag::Lam => {
                let (x, y) = (a.as_binder(&self.nbe.bump), b.as_binder(&self.nbe.bump));
                x.body == y.body
                    && x.sub_typed == y.sub_typed
                    && x.env == y.env
                    && self.v_same(x.domain, y.domain, fuel)
            }
            ValTag::NeuLocal => {
                let (x, y) = (a.as_neu_local(&self.nbe.bump), b.as_neu_local(&self.nbe.bump));
                if x.local != y.local || x.len != y.len {
                    return false;
                }
                let n = x.len as usize;
                let a_args = unsafe {
                    (x as *const NeuLocalVal as *const u8).add(std::mem::size_of::<NeuLocalVal>())
                        as *const VPtr
                };
                let b_args = unsafe {
                    (y as *const NeuLocalVal as *const u8).add(std::mem::size_of::<NeuLocalVal>())
                        as *const VPtr
                };
                for i in (0..n).rev() {
                    if !self.v_same(unsafe { *a_args.add(i) }, unsafe { *b_args.add(i) }, fuel) {
                        return false;
                    }
                }
                true
            }
            ValTag::NeuConst => {
                let (x, y) = (a.as_neu_const(&self.nbe.bump), b.as_neu_const(&self.nbe.bump));
                if x.name != y.name || x.levels != y.levels || x.len != y.len {
                    return false;
                }
                let n = x.len as usize;
                let proof_mask = if n > 0 && n <= 63 {
                    self.v_proof_args_63_readonly(x.name)
                } else {
                    0
                };
                let a_args = unsafe {
                    (x as *const NeuConstVal as *const u8).add(std::mem::size_of::<NeuConstVal>())
                        as *const VPtr
                };
                let b_args = unsafe {
                    (y as *const NeuConstVal as *const u8).add(std::mem::size_of::<NeuConstVal>())
                        as *const VPtr
                };
                for i in (0..n).rev() {
                    if proof_mask != 0 && (proof_mask & (1u64 << i)) != 0 {
                        continue;
                    }
                    if !self.v_same(unsafe { *a_args.add(i) }, unsafe { *b_args.add(i) }, fuel) {
                        return false;
                    }
                }
                true
            }
            ValTag::NeuProj => {
                let (x, y) = (a.as_neu_proj(&self.nbe.bump), b.as_neu_proj(&self.nbe.bump));
                if x.name != y.name
                    || x.index != y.index
                    || x.len != y.len
                    || !self.v_same(x.structure, y.structure, fuel)
                {
                    return false;
                }
                let n = x.len as usize;
                let a_args = unsafe {
                    (x as *const NeuProjVal as *const u8).add(std::mem::size_of::<NeuProjVal>())
                        as *const VPtr
                };
                let b_args = unsafe {
                    (y as *const NeuProjVal as *const u8).add(std::mem::size_of::<NeuProjVal>())
                        as *const VPtr
                };
                for i in (0..n).rev() {
                    if !self.v_same(unsafe { *a_args.add(i) }, unsafe { *b_args.add(i) }, fuel) {
                        return false;
                    }
                }
                true
            }
        }
    }

    /// The type of a constant's value after some arguments, syntactically.
    fn strip_pis(&self, mut ty: ExprId, count: usize) -> Option<ExprId> {
        for _ in 0..count {
            match *self.arena.get(ty) {
                Node::Pi(_, body) => ty = body,
                _ => return None,
            }
        }
        Some(ty)
    }

    /// Whether `name` applied to `count` arguments is a type of a sort
    /// that is never `Prop`.
    fn family_not_prop(&self, name: Name, count: usize) -> bool {
        fn positive(level: Univ) -> bool {
            match level.node() {
                LevelNode::Succ(_) => true,
                LevelNode::Max(a, b) => positive(a) || positive(b),
                LevelNode::Imax(_, b) => positive(b),
                _ => false,
            }
        }
        if let Some(shared) = &self.shared_nbe_meta
            && let Some(fc) = self.nbe_fast_const(name)
            && let Some(slot) = shared.pos_sort_arity.get(name.raw() as usize)
        {
            let tag = slot.load(std::sync::atomic::Ordering::Relaxed);
            if tag != 0 {
                return tag >= 2 && (tag - 2) as usize == count;
            }
            let Some(mut ty) = fc.ty else {
                slot.store(1, std::sync::atomic::Ordering::Relaxed);
                return false;
            };
            let mut pis = 0usize;
            while let Node::Pi(_, body) = *self.arena.get(ty) {
                ty = body;
                pis += 1;
            }
            let is_pos = matches!(*self.arena.get(ty), Node::Sort(level) if positive(level));
            if is_pos && pis <= 253 {
                slot.store((pis + 2) as u8, std::sync::atomic::Ordering::Relaxed);
                return pis == count;
            }
            if !is_pos {
                slot.store(1, std::sync::atomic::Ordering::Relaxed);
                return false;
            }
            return pis == count;
        }
        let Some(constant) = self.nbe_visible_constant(&name) else {
            return false;
        };
        self.strip_pis(constant.ty, count).is_some_and(|ty| {
            matches!(*self.arena.get(ty), Node::Sort(level) if positive(level))
        })
    }

    /// Compute `family_not_prop(family, count)` strictly for constants declared
    /// before `order_bound` (pure function of `family`, safe for shared caching).
    fn family_not_prop_before(&self, family: Name, count: usize, order_bound: u32) -> bool {
        fn positive(level: Univ) -> bool {
            match level.node() {
                LevelNode::Succ(_) => true,
                LevelNode::Max(a, b) => positive(a) || positive(b),
                LevelNode::Imax(_, b) => positive(b),
                _ => false,
            }
        }
        let Some(fast_consts) = self.fast_consts.as_deref() else {
            return false;
        };
        let Some(fc) = fast_consts.get(family.raw() as usize) else {
            return false;
        };
        if fc.ty.is_none() || fc.order >= order_bound {
            return false;
        }
        if let Some(shared) = &self.shared_nbe_meta
            && let Some(slot) = shared.pos_sort_arity.get(family.raw() as usize)
        {
            let tag = slot.load(std::sync::atomic::Ordering::Relaxed);
            if tag != 0 {
                return tag >= 2 && (tag - 2) as usize == count;
            }
            let mut ty = fc.ty.unwrap();
            let mut pis = 0usize;
            while let Node::Pi(_, body) = *self.arena.get(ty) {
                ty = body;
                pis += 1;
            }
            let is_pos = matches!(*self.arena.get(ty), Node::Sort(level) if positive(level));
            if is_pos && pis <= 253 {
                slot.store((pis + 2) as u8, std::sync::atomic::Ordering::Relaxed);
                return pis == count;
            }
            if !is_pos {
                slot.store(1, std::sync::atomic::Ordering::Relaxed);
                return false;
            }
            return pis == count;
        }
        false
    }

    /// Whether a value is never a proof, by the shape of its type.
    fn v_not_proof(&mut self, value: VPtr) -> bool {
        match value.tag(&self.nbe.bump) {
            ValTag::Sort | ValTag::Pi | ValTag::NatSmall | ValTag::NatBig | ValTag::Str => true,
            ValTag::Lam => false,
            ValTag::NeuConst => {
                let c = value.as_neu_const(&self.nbe.bump);
                let (name, len) = (c.name, c.len);
                if let Some(shared) = &self.shared_nbe_meta
                    && let Some(fc) = self.nbe_fast_const(name)
                    && let Some(slot) = shared.not_proof_arity.get(name.raw() as usize)
                {
                    let tag = slot.load(std::sync::atomic::Ordering::Relaxed);
                    if tag != 0 {
                        return tag >= 2 && len <= (tag - 2) as u32;
                    }
                    let c_order = fc.order;
                    let Some(mut ty) = fc.ty else {
                        slot.store(1, std::sync::atomic::Ordering::Relaxed);
                        return false;
                    };
                    let mut pis = 0usize;
                    while let Node::Pi(_, body) = *self.arena.get(ty) {
                        ty = body;
                        pis += 1;
                    }
                    let is_not_proof = if matches!(*self.arena.get(ty), Node::Sort(_)) {
                        true
                    } else {
                        let (head, count) = self.arena.application_shape(ty);
                        matches!(*self.arena.get(head), Node::Const(family, _)
                            if self.family_not_prop_before(family, count, c_order))
                    };
                    if is_not_proof && pis <= 253 {
                        slot.store((pis + 2) as u8, std::sync::atomic::Ordering::Relaxed);
                        return pis as u32 == len;
                    }
                    if !is_not_proof {
                        slot.store(1, std::sync::atomic::Ordering::Relaxed);
                        return false;
                    }
                    return pis as u32 == len;
                }
                if let Some(known) = self.nbe.not_proof_fast.get(&(name, len)) {
                    return known;
                }
                if let Some(&known) = self.nbe.not_proof.get(&(name, len)) {
                    self.nbe.not_proof_fast.insert((name, len), known);
                    return known;
                }
                let known = self
                    .nbe_fast_const(name)
                    .and_then(|fc| fc.ty)
                    .is_some_and(|const_ty| {
                        self.strip_pis(const_ty, len as usize).is_some_and(|ty| {
                            if matches!(self.arena.get(ty), Node::Sort(_)) {
                                return true;
                            }
                            let (head, count) = self.arena.application_shape(ty);
                            matches!(self.arena.get(head), Node::Const(family, _)
                                if self.family_not_prop(*family, count))
                        })
                    });
                self.nbe.not_proof.insert((name, len), known);
                self.nbe.not_proof_fast.insert((name, len), known);
                known
            }
            ValTag::NeuLocal => {
                let l = value.as_neu_local(&self.nbe.bump);
                if l.len != 0 {
                    return false;
                }
                let ty = self.nbe.local_types[l.local as usize].0;
                match ty.tag(&self.nbe.bump) {
                    ValTag::Sort => true,
                    ValTag::NeuConst => {
                        let c = ty.as_neu_const(&self.nbe.bump);
                        self.family_not_prop(c.name, c.len as usize)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    #[inline(always)]
    fn v_proof_args_63_readonly(&self, name: Name) -> u64 {
        const READY_BIT: u64 = 1u64 << 63;
        if let Some(shared) = &self.shared_nbe_meta
            && let Some(slot) = shared.proof_args_63.get(name.raw() as usize)
        {
            let cached = slot.load(std::sync::atomic::Ordering::Relaxed);
            if (cached & READY_BIT) != 0 {
                return cached & !READY_BIT;
            }
            return self.v_proof_args_63_compute(name, slot);
        }
        0
    }

    #[cold]
    fn v_proof_args_63_compute(&self, name: Name, slot: &std::sync::atomic::AtomicU64) -> u64 {
        const READY_BIT: u64 = 1u64 << 63;
        if let Some(fc) = self.nbe_fast_const(name) {
            let c_order = fc.order;
            let mut domains = SmallBuf::<ExprId, 64>::new();
            let mut bits = 0u64;
            if let Some(mut ty) = fc.ty {
                for i in 0..63u32 {
                    let Node::Pi(domain, body) = *self.arena.get(ty) else {
                        break;
                    };
                    if self.is_prop_in_telescope_before(domain, domains.as_slice(), c_order) {
                        bits |= 1u64 << i;
                    }
                    domains.push(domain);
                    ty = body;
                }
            }
            slot.store(bits | READY_BIT, std::sync::atomic::Ordering::Relaxed);
            return bits;
        }
        0
    }

    /// Which of the first `count` arguments of `name` are proofs: those
    /// whose declared type is a proposition, by its syntactic telescope shape
    /// (including dependent predicates `p val : Prop` like `Subtype.mk`).
    fn proof_args(&mut self, name: Name, count: u32) -> ProofMask {
        const READY_BIT: u64 = 1u64 << 63;
        if count <= 63
            && let Some(shared) = &self.shared_nbe_meta
            && let Some(fc) = self.nbe_fast_const(name)
            && let Some(slot) = shared.proof_args_63.get(name.raw() as usize)
        {
            let cached = slot.load(std::sync::atomic::Ordering::Relaxed);
            if (cached & READY_BIT) != 0 {
                return ProofMask::Bits(cached & !READY_BIT);
            }
            let c_order = fc.order;
            let mut domains = SmallBuf::<ExprId, 64>::new();
            let mut bits = 0u64;
            if let Some(mut ty) = fc.ty {
                for i in 0..63u32 {
                    let Node::Pi(domain, body) = *self.arena.get(ty) else {
                        break;
                    };
                    if self.is_prop_in_telescope_before(domain, domains.as_slice(), c_order) {
                        bits |= 1u64 << i;
                    }
                    domains.push(domain);
                    ty = body;
                }
            }
            slot.store(bits | READY_BIT, std::sync::atomic::Ordering::Relaxed);
            return ProofMask::Bits(bits);
        }
        if count <= 64 {
            if let Some(bits) = self.nbe.proof_args_64_fast.get(&name) {
                return ProofMask::Bits(bits);
            }
            if let Some(&bits) = self.nbe.proof_args_64.get(&name) {
                self.nbe.proof_args_64_fast.insert(name, bits);
                return ProofMask::Bits(bits);
            }
            let mut domains = SmallBuf::<ExprId, 64>::new();
            let mut bits = 0u64;
            if let Some(ty) = self
                .nbe_fast_const(name)
                .and_then(|fc| fc.ty)
                .or_else(|| self.nbe_visible_constant(&name).map(|c| c.ty))
            {
                let mut ty = ty;
                for i in 0..64u32 {
                    let Node::Pi(domain, body) = *self.arena.get(ty) else {
                        break;
                    };
                    if self.is_prop_in_telescope(domain, domains.as_slice()) {
                        bits |= 1u64 << i;
                    }
                    domains.push(domain);
                    ty = body;
                }
            }
            self.nbe.proof_args_64.insert(name, bits);
            self.nbe.proof_args_64_fast.insert(name, bits);
            return ProofMask::Bits(bits);
        }
        if let Some(mask) = self.nbe.proof_args.get(&(name, count)) {
            return mask.clone();
        }
        let mut domains = SmallBuf::<ExprId, 64>::new();
        let mut vec = vec![false; count as usize];
        if let Some(constant) = self.nbe_visible_constant(&name) {
            let mut ty = constant.ty;
            for slot in &mut vec {
                let Node::Pi(domain, body) = *self.arena.get(ty) else {
                    break;
                };
                *slot = self.is_prop_in_telescope(domain, domains.as_slice());
                domains.push(domain);
                ty = body;
            }
        }
        let mask = ProofMask::Large(vec.into());
        self.nbe.proof_args.insert((name, count), mask.clone());
        mask
    }

    fn is_prop_in_telescope_before(
        &self,
        mut ty: ExprId,
        domains: &[ExprId],
        order_bound: u32,
    ) -> bool {
        let mut extra_pis = 0usize;
        while let Node::Pi(_, body) = *self.arena.get(ty) {
            ty = body;
            extra_pis += 1;
        }
        let (head, count) = self.arena.application_shape(ty);
        match *self.arena.get(head) {
            Node::Const(family, _) => self
                .fast_consts
                .as_deref()
                .and_then(|t| t.get(family.raw() as usize))
                .is_some_and(|fc| {
                    fc.order < order_bound
                        && fc.ty.is_some_and(|fty| {
                            self.strip_pis(fty, count).is_some_and(|t| {
                                matches!(self.arena.get(t), Node::Sort(level) if level.is_zero())
                            })
                        })
                }),
            Node::Bvar(idx) => {
                let idx = idx as usize;
                if idx >= extra_pis {
                    let rel = idx - extra_pis;
                    if rel < domains.len() {
                        let param_idx = domains.len() - 1 - rel;
                        return self.strip_pis(domains[param_idx], count).is_some_and(|t| {
                            matches!(self.arena.get(t), Node::Sort(level) if level.is_zero())
                        });
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// Whether a parameter's type is guaranteed to be a proposition (`: Prop`)
    /// in the telescope `domains` (outermost to innermost): a Pi-telescope
    /// ending in either a constant family whose codomain is `Prop`, or an
    /// earlier parameter `Bvar` whose declared type ends in `Prop` (e.g.
    /// `p : α → Prop` applied to `val` in `Subtype.mk`).
    fn is_prop_in_telescope(&self, mut ty: ExprId, domains: &[ExprId]) -> bool {
        let mut extra_pis = 0usize;
        while let Node::Pi(_, body) = *self.arena.get(ty) {
            ty = body;
            extra_pis += 1;
        }
        let (head, count) = self.arena.application_shape(ty);
        match *self.arena.get(head) {
            Node::Const(family, _) => self.nbe_visible_constant(&family).is_some_and(|constant| {
                self.strip_pis(constant.ty, count).is_some_and(|t| {
                    matches!(self.arena.get(t), Node::Sort(level) if level.is_zero())
                })
            }),
            Node::Bvar(idx) => {
                let idx = idx as usize;
                if idx >= extra_pis {
                    let rel = idx - extra_pis;
                    if rel < domains.len() {
                        let param_idx = domains.len() - 1 - rel;
                        return self.strip_pis(domains[param_idx], count).is_some_and(|t| {
                            matches!(self.arena.get(t), Node::Sort(level) if level.is_zero())
                        });
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// Comparisons decided by the shapes of the values in weak head normal
    /// form (without unfolding): `Some` if decided.
    fn v_conv_structural(&mut self, a: VPtr, b: VPtr) -> R<Option<bool>> {
        match (a.tag(&self.nbe.bump), b.tag(&self.nbe.bump)) {
            (ValTag::Sort, ValTag::Sort) => {
                Ok(Some(self.v_level_eq(a.as_sort(&self.nbe.bump).univ, b.as_sort(&self.nbe.bump).univ)?))
            }
            (ValTag::Pi, ValTag::Pi) | (ValTag::Lam, ValTag::Lam) => {
                let is_pi = a.tag(&self.nbe.bump) == ValTag::Pi;
                let ((mut da, ca), (mut db, cb)) =
                    (a.binder_clo(&self.nbe.bump), b.binder_clo(&self.nbe.bump));
                if da != db && !self.v_conv(da, db)? {
                    return Ok(Some(false));
                }
                if !ca.typed() && !cb.typed() {
                    let mut frame = SmallBuf::<VPtr, 16>::new();
                    let mut ba = ca.body;
                    let mut bb = cb.body;
                    let (sub_a, sub_b) = (ca.sub(), cb.sub());
                    let mut min_level = a.next_lvl(&self.nbe.bump).max(b.next_lvl(&self.nbe.bump));
                    loop {
                        let da_f = self.v_unwrap_forced(da);
                        let level = min_level.max(da_f.next_lvl(&self.nbe.bump));
                        if level == u16::MAX {
                            return Err(Bail(line!()));
                        }
                        let local = self.intern_local(level, da_f);
                        min_level = level + 1;
                        frame.push(local);
                        let next_pair = match (*self.arena.get(ba), *self.arena.get(bb)) {
                            (Node::Pi(nda, nba), Node::Pi(ndb, nbb)) if is_pi => {
                                Some((nda, nba, ndb, nbb))
                            }
                            (Node::Lam(nda, nba), Node::Lam(ndb, nbb)) if !is_pi => {
                                Some((nda, nba, ndb, nbb))
                            }
                            _ => None,
                        };
                        if let Some((nda, nba, ndb, nbb)) = next_pair {
                            self.v_step()?;
                            da = self.v_eval_in_frame(nda, ca.env, frame.as_slice(), sub_a)?;
                            db = self.v_eval_in_frame(ndb, cb.env, frame.as_slice(), sub_b)?;
                            if da != db && !self.v_conv(da, db)? {
                                return Ok(Some(false));
                            }
                            ba = nba;
                            bb = nbb;
                            continue;
                        }
                        let x = self.v_eval_in_frame(ba, ca.env, frame.as_slice(), sub_a)?;
                        let y = self.v_eval_in_frame(bb, cb.env, frame.as_slice(), sub_b)?;
                        return Ok(Some(if x == y { true } else { self.v_conv(x, y)? }));
                    }
                }
                let level = a.next_lvl(&self.nbe.bump).max(b.next_lvl(&self.nbe.bump));
                let eq = self.v_with_local(level, da, |this, local| {
                    let (x, y) = (this.v_inst(ca, local)?, this.v_inst(cb, local)?);
                    this.v_conv(x, y)
                })?;
                Ok(Some(eq))
            }
            (ValTag::Lam, _) => {
                let (domain, clo) = a.binder_clo(&self.nbe.bump);
                let level = a.next_lvl(&self.nbe.bump).max(b.next_lvl(&self.nbe.bump));
                let eq = self.v_with_local(level, domain, |this, local| {
                    let x = this.v_inst(clo, local)?;
                    let y = this.v_apply(b, &[local])?;
                    this.v_conv(x, y)
                })?;
                Ok(Some(eq))
            }
            (_, ValTag::Lam) => {
                let (domain, clo) = b.binder_clo(&self.nbe.bump);
                let level = a.next_lvl(&self.nbe.bump).max(b.next_lvl(&self.nbe.bump));
                let eq = self.v_with_local(level, domain, |this, local| {
                    let x = this.v_apply(a, &[local])?;
                    let y = this.v_inst(clo, local)?;
                    this.v_conv(x, y)
                })?;
                Ok(Some(eq))
            }
            (ValTag::NatSmall, ValTag::NatSmall) => {
                Ok(Some(a.as_nat_small(&self.nbe.bump).n == b.as_nat_small(&self.nbe.bump).n))
            }
            (ValTag::NatBig, ValTag::NatBig) => Ok(Some(
                self.nbe
                    .nats
                    .equal(a.as_nat_big(&self.nbe.bump).id, b.as_nat_big(&self.nbe.bump).id, &self.arena)
                    .map_err(Self::v_nat_error)?,
            )),
            (ValTag::NatSmall, ValTag::NatBig) | (ValTag::NatBig, ValTag::NatSmall) => {
                // A big number is usually above 2^64, but a lazily recorded
                // predecessor (`nats.pred` of 2^64) is not known to be small
                // until it is computed: compare by value.
                let (small, big) = if a.tag(&self.nbe.bump) == ValTag::NatSmall { (a, b) } else { (b, a) };
                let n = small.as_nat_small(&self.nbe.bump).n;
                let id = big.as_nat_big(&self.nbe.bump).id;
                self.nbe.nats.ensure(id, &self.arena).map_err(Self::v_nat_error)?;
                Ok(Some(self.nbe.nats.as_small(id) == Some(n)))
            }
            (ValTag::Str, ValTag::Str) => {
                let (at, bt) = (a.as_str(&self.nbe.bump).term, b.as_str(&self.nbe.bump).term);
                Ok(Some(at == bt || self.arena.get(at) == self.arena.get(bt)))
            }
            (ValTag::NeuProj, ValTag::NeuProj) => {
                let (pa, pb) = (a.as_neu_proj(&self.nbe.bump), b.as_neu_proj(&self.nbe.bump));
                if pa.name != pb.name || pa.index != pb.index {
                    return Ok(None);
                }
                let sa = self.v_unwrap_forced(pa.structure);
                let sb = self.v_unwrap_forced(pb.structure);
                // Trailing arguments applied after the projection must also
                // match: same structure projected and applied differently is
                // not the same value.
                let trailing_eq = pa.len == pb.len
                    && (0..pa.len as usize).all(|i| {
                        a.neu_arg(&self.nbe.bump, i) == b.neu_arg(&self.nbe.bump, i)
                    });
                if sa == sb && trailing_eq {
                    return Ok(Some(true));
                }
                // Congruence shortcut for (syntactically) equal structures
                // applied to identical trailing arguments: their projections
                // are equal without evaluating any field.
                let mut fuel = 64;
                if trailing_eq && self.v_same(sa, sb, &mut fuel) {
                    return Ok(Some(true));
                }
                // One-step unfold congruence: unfolding an alias structure
                // (`gC' s c := gC s c`) makes the sides syntactically equal
                // without evaluating either structure to a constructor
                // (which would decide e.g. `slowA = c` at great cost). Try
                // the higher-height side first (the alias).
                if trailing_eq {
                    let (first, second) = if self.v_height(sb) >= self.v_height(sa) {
                        (sb, sa)
                    } else {
                        (sa, sb)
                    };
                    if let Some(u) = self.v_try_unfold_core(first)? {
                        let mut fuel = 64;
                        if self.v_same(u, second, &mut fuel) {
                            return Ok(Some(true));
                        }
                    }
                    let mut fuel = 64;
                    if let Some(u) = self.v_try_unfold_core(second)?
                        && self.v_same(u, first, &mut fuel)
                    {
                        return Ok(Some(true));
                    }
                }
                // Lazy projection comparison (official kernel strategy):
                // unfold each structure only until its head is known, extract
                // the projected field, and compare just that field. Comparing
                // the full structures first would force every other field
                // (e.g. `(P (slow n)).fst` vs `(Q (slow m)).fst` would evaluate
                // both `slow` calls only to compare the unused second fields).
                if let (Some(fa), Some(fb)) = (self.v_proj_extract(a)?, self.v_proj_extract(b)?) {
                    return Ok(Some(self.v_conv(fa, fb)?));
                }
                // Fall back to the generic congruence path below (same-head
                // structures plus equal trailing arguments): extraction can
                // fail on stuck-neutral structures (e.g. projections of a
                // local) whose congruence is still provable this way, and
                // returning `None` here would lose that and end in the stuck
                // path returning `false`.
                if self.v_same_head(a, b)? && self.v_args_eq(a, b)? {
                    return Ok(Some(true));
                }
                Ok(None)
            }
            (
                ValTag::NeuLocal | ValTag::NeuConst | ValTag::NeuProj,
                ValTag::NeuLocal | ValTag::NeuConst | ValTag::NeuProj,
            ) => {
                if self.v_same_head(a, b)? {
                    if a.tag(&self.nbe.bump) == ValTag::NeuConst {
                        let c = a.as_neu_const(&self.nbe.bump);
                        if c.len == 1
                            && c.levels.is_empty()
                            && c.name == self.nbe.known_names.nat_succ()
                        {
                            // Peel deep `Nat.succ` towers iteratively to stay O(1) in stack depth.
                            let succ_name = c.name;
                            let mut la = a;
                            let mut lb = b;
                            loop {
                                self.v_step()?;
                                la = self.v_whnf_core(la.neu_arg(&self.nbe.bump, 0))?;
                                lb = self.v_whnf_core(lb.neu_arg(&self.nbe.bump, 0))?;
                                if la == lb {
                                    return Ok(Some(true));
                                }
                                let both_succ = la.tag(&self.nbe.bump) == ValTag::NeuConst
                                    && lb.tag(&self.nbe.bump) == ValTag::NeuConst
                                    && {
                                        let ca = la.as_neu_const(&self.nbe.bump);
                                        let cb = lb.as_neu_const(&self.nbe.bump);
                                        ca.name == succ_name
                                            && cb.name == succ_name
                                            && ca.len == 1
                                            && cb.len == 1
                                            && ca.levels.is_empty()
                                            && cb.levels.is_empty()
                                    };
                                if !both_succ {
                                    return Ok(Some(self.v_conv(la, lb)?));
                                }
                            }
                        }
                        let mut is_inductive = false;
                        if let Some((flags, proj_arg, proj_ctor, branch_arg, branch_arity)) =
                            self.nbe_fast_const(c.name).map(|fc| {
                                (
                                    fc.flags,
                                    fc.proj_arg,
                                    fc.proj_ctor,
                                    fc.branch_arg,
                                    fc.branch_arity,
                                )
                            })
                        {
                            let clen = c.len as usize;
                            is_inductive = (flags & super::FLAG_INDUCTIVE) != 0;
                            if proj_arg != 0 && clen >= (proj_arg as usize) {
                                let idx = (proj_arg - 1) as usize;
                                if !self.v_same_non_ctor_head(
                                    a.neu_arg(&self.nbe.bump, idx),
                                    b.neu_arg(&self.nbe.bump, idx),
                                    Some(proj_ctor),
                                )? {
                                    return Ok(None);
                                }
                            }
                            if branch_arg != 0 && clen >= (branch_arity as usize) {
                                let idx = (branch_arg - 1) as usize;
                                if idx < clen
                                    && (self.v_scrutinee_reduces(a.neu_arg(&self.nbe.bump, idx), 4)
                                        || self
                                            .v_scrutinee_reduces(b.neu_arg(&self.nbe.bump, idx), 4))
                                {
                                    return Ok(None);
                                }
                            }
                        }
                        let (name, len) = (c.name, c.len as usize);
                        let (soft_before, fast_bool_before) =
                            (self.nbe.soft_bails, self.nbe.fast_bool_uses);
                        if self.v_args_eq(a, b)? {
                            return Ok(Some(true));
                        }
                        if is_inductive {
                            return Ok(Some(false));
                        }
                        // Constructor injectivity: two saturated applications
                        // of the same constructor that are not proofs are
                        // equal exactly when their arguments are, so a
                        // definitive argument mismatch decides them. Structure
                        // eta (`v_conv_stuck`) would otherwise compare the
                        // fields again in declaration order, evaluating an
                        // expensive field that `v_args_eq` skipped because a
                        // cheap one already refuted. A `false` under a lowered
                        // soft cap or from the fast-bool evaluator is not
                        // definitive and keeps the general path.
                        if self.nbe.soft_bails == soft_before
                            && self.nbe.fast_bool_uses == fast_bool_before
                            && self.v_saturated_constructor_not_proof(a, name, len)
                        {
                            return Ok(Some(false));
                        }
                        return Ok(None);
                    }
                    if a.tag(&self.nbe.bump) == ValTag::NeuLocal && !self.nbe.spine_fallback {
                        if self.v_local_spine_tail_eq(a, b)? {
                            return Ok(Some(true));
                        }
                        // Not shown: compare argument by argument as before,
                        // without walking the rest of the chain again at
                        // every level below.
                        self.nbe.spine_fallback = true;
                        let equal = self.v_args_eq(a, b);
                        self.nbe.spine_fallback = false;
                        return Ok(equal?.then_some(true));
                    }
                    if self.v_args_eq(a, b)? {
                        return Ok(Some(true));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Congruence for two applications of the same local, iterating (not
    /// recursing) on the last argument while it is again an application of
    /// one local on both sides: `s (s (... x))` against `s (s (... y))`, as
    /// in normal forms of Church numerals, compares in constant stack depth
    /// instead of one conversion frame per application. The other arguments
    /// and the innermost pair are compared by `v_conv`.
    ///
    /// Only `true` is a result (every argument pair is convertible, so the
    /// applications are); `false` means "not shown", and the caller's
    /// argument-by-argument comparison decides as before.
    fn v_local_spine_tail_eq(&mut self, mut a: VPtr, mut b: VPtr) -> R<bool> {
        loop {
            let (Some((Head::Local(i), _, n)), Some((Head::Local(j), _, m))) =
                (a.neu_parts(&self.nbe.bump), b.neu_parts(&self.nbe.bump))
            else {
                return Ok(false);
            };
            if i != j || n != m {
                return Ok(false);
            }
            if n == 0 {
                return Ok(true);
            }
            for k in 0..n - 1 {
                let ak = a.neu_arg(&self.nbe.bump, k);
                let bk = b.neu_arg(&self.nbe.bump, k);
                if ak != bk && !self.v_conv(ak, bk)? {
                    return Ok(false);
                }
            }
            self.v_step()?;
            let la = a.neu_arg(&self.nbe.bump, n - 1);
            let lb = b.neu_arg(&self.nbe.bump, n - 1);
            if la == lb {
                return Ok(true);
            }
            let la = self.v_whnf_core(la)?;
            let lb = self.v_whnf_core(lb)?;
            if la == lb {
                return Ok(true);
            }
            if la.tag(&self.nbe.bump) == ValTag::NeuLocal
                && lb.tag(&self.nbe.bump) == ValTag::NeuLocal
            {
                a = la;
                b = lb;
                continue;
            }
            return self.v_conv(la, lb);
        }
    }

    /// Neither side unfolds: literals against constructors, structure eta.
    fn v_conv_stuck(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        let a_tag = a.tag(&self.nbe.bump);
        let b_tag = b.tag(&self.nbe.bump);
        let is_nat = |t: ValTag| matches!(t, ValTag::NatSmall | ValTag::NatBig);
        if a_tag == ValTag::NatSmall && b_tag == ValTag::NeuConst {
            let succ_name = self.nbe.known_names.nat_succ();
            let mut n = a.as_nat_small(&self.nbe.bump).n;
            let mut cur = b;
            let mut peeled = false;
            while n > 0
                && cur.tag(&self.nbe.bump) == ValTag::NeuConst
                && {
                    let c = cur.as_neu_const(&self.nbe.bump);
                    c.len == 1 && c.levels.is_empty() && c.name == succ_name
                }
            {
                if !self.nbe_has_nat() {
                    return Err(Bail(line!()));
                }
                self.v_step()?;
                n -= 1;
                let inner = cur.neu_arg(&self.nbe.bump, 0);
                cur = self.v_whnf_core(inner)?;
                peeled = true;
            }
            if peeled {
                let rem = self.nbe.alloc_nat_small(n);
                return self.v_conv(rem, cur);
            }
        }
        if b_tag == ValTag::NatSmall && a_tag == ValTag::NeuConst {
            let succ_name = self.nbe.known_names.nat_succ();
            let mut n = b.as_nat_small(&self.nbe.bump).n;
            let mut cur = a;
            let mut peeled = false;
            while n > 0
                && cur.tag(&self.nbe.bump) == ValTag::NeuConst
                && {
                    let c = cur.as_neu_const(&self.nbe.bump);
                    c.len == 1 && c.levels.is_empty() && c.name == succ_name
                }
            {
                if !self.nbe_has_nat() {
                    return Err(Bail(line!()));
                }
                self.v_step()?;
                n -= 1;
                let inner = cur.neu_arg(&self.nbe.bump, 0);
                cur = self.v_whnf_core(inner)?;
                peeled = true;
            }
            if peeled {
                let rem = self.nbe.alloc_nat_small(n);
                return self.v_conv(cur, rem);
            }
        }
        if is_nat(a_tag) && !is_nat(b_tag) {
            let a = self.v_nat_ctor(a)?;
            return self.v_conv(a, b);
        }
        if is_nat(b_tag) && !is_nat(a_tag) {
            let b = self.v_nat_ctor(b)?;
            return self.v_conv(a, b);
        }
        if a_tag == ValTag::Str && b_tag != ValTag::Str {
            let a = self.v_str_ctor(a)?;
            return self.v_conv(a, b);
        }
        if b_tag == ValTag::Str && a_tag != ValTag::Str {
            let b = self.v_str_ctor(b)?;
            return self.v_conv(a, b);
        }
        // Zero-field structures: any two inhabitants of the same non-Prop
        // 0-field eta structure are definitionally equal, including neutrals.
        // Skip inductive families (whose type is `Sort u` / `Pi ... Sort u`,
        // never a structure inhabitant or structure constructor).
        let is_inductive_head = |v: VPtr| {
            v.tag(&self.nbe.bump) == ValTag::NeuConst
                && self
                    .nbe_fast_const(v.as_neu_const(&self.nbe.bump).name)
                    .is_some_and(|fc| (fc.flags & FLAG_INDUCTIVE) != 0 && (fc.flags & FLAG_HAS_VALUE) == 0)
        };
        if is_inductive_head(a) || is_inductive_head(b) {
            return Ok(false);
        }
        if !matches!(
            a_tag,
            ValTag::Sort | ValTag::Pi | ValTag::Lam | ValTag::NatSmall | ValTag::NatBig | ValTag::Str
        ) && !matches!(
            b_tag,
            ValTag::Sort | ValTag::Pi | ValTag::Lam | ValTag::NatSmall | ValTag::NatBig | ValTag::Str
        ) {
            let ta = self.v_type(a)?;
            let head = self.v_whnf(ta)?;
            if head.tag(&self.nbe.bump) == ValTag::NeuConst {
                let type_name = head.as_neu_const(&self.nbe.bump).name;
                if self
                    .structures
                    .get(&type_name)
                    .is_some_and(|s| s.fields == 0 && s.eta)
                    && self.nbe_visible_constant(&type_name).is_some()
                    && !self.v_is_prop(ta)?
                {
                    let tb = self.v_type(b)?;
                    if self.v_conv(ta, tb)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(self.v_struct_eta(a, b)? || self.v_struct_eta(b, a)?)
    }

    /// Whether `value`, an application of `name` to `len` arguments, is a
    /// constructor applied to all its parameters and fields and statically
    /// known not to be a proof (its inductive type never lives in `Prop`).
    fn v_saturated_constructor_not_proof(&mut self, value: VPtr, name: Name, len: usize) -> bool {
        if !self.is_constructor(&name) {
            return false;
        }
        let Some((params, fields, never_prop)) = self.constructor_info(&name) else {
            return false;
        };
        len == params + fields && (never_prop || self.v_not_proof(value))
    }

    /// Structure eta: `a` a constructor application of a structure, each of
    /// whose fields equals the projection of `b`.
    fn v_struct_eta(&mut self, a: VPtr, b: VPtr) -> R<bool> {
        if a.tag(&self.nbe.bump) != ValTag::NeuConst {
            return Ok(false);
        }
        let c = a.as_neu_const(&self.nbe.bump);
        let Some(&(name, params, fields)) = self.ctor_structures.get(&c.name) else {
            return Ok(false);
        };
        if self.nbe_visible_constant(&name).is_none() {
            return Ok(false);
        }
        if c.len as usize != params + fields {
            return Ok(false);
        }
        // Both sides must have the same type for eta to apply.
        let (ta, tb) = (self.v_type(a)?, self.v_type(b)?);
        if !self.v_conv(ta, tb)? {
            return Ok(false);
        }
        let proofs = self.proof_args(c.name, (params + fields) as u32);
        for field in 0..fields {
            if proofs.is_proof(params + field) {
                continue;
            }
            let x = a.neu_arg(&self.nbe.bump, params + field);
            let y = self.v_neu(Head::Proj(name, field as u32, b), &[]);
            if !self.v_conv(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Proofs of the same proposition are equal: `Some` if `a` is a proof.
    fn v_proof_irrelevance(&mut self, a: VPtr, b: VPtr) -> R<Option<bool>> {
        if self.v_not_proof(a) || self.v_not_proof(b) {
            return Ok(None);
        }
        let ta = self.v_type(a)?;
        if !self.v_is_prop(ta)? {
            return Ok(None);
        }
        let tb = self.v_type(b)?;
        Ok(Some(self.v_conv(ta, tb)?))
    }

    fn v_show(&mut self, v: VPtr, depth: u32) -> String {
        if depth == 0 {
            return "…".into();
        }
        let v = match self.v_whnf(v) {
            Ok(w) => w,
            Err(Bail(l)) => return format!("<bail {l}>"),
        };
        match v.tag(&self.nbe.bump) {
            ValTag::Sort => format!("Sort({:?})", v.as_sort(&self.nbe.bump).univ),
            ValTag::NatSmall => format!("{}", v.as_nat_small(&self.nbe.bump).n),
            ValTag::NatBig => self.nbe.nats.display(v.as_nat_big(&self.nbe.bump).id, &self.arena),
            ValTag::Str => "str".into(),
            ValTag::Thunk => {
                let t = v.as_thunk(&self.nbe.bump);
                format!("thunk(s{},#{:?})", t.sub, t.term)
            }
            ValTag::Pi | ValTag::Lam => {
                let (d, c) = v.binder_clo(&self.nbe.bump);
                let kind = if v.tag(&self.nbe.bump) == ValTag::Pi { "Pi" } else { "Lam" };
                format!("{kind}({}, clo #{:?})", self.v_show(d, depth - 1), c.body)
            }
            ValTag::NeuLocal | ValTag::NeuConst | ValTag::NeuProj => {
                let Some((h, _, len)) = v.neu_parts(&self.nbe.bump) else {
                    return "?".into();
                };
                let head = match h {
                    Head::Local(i) => format!("x{i}"),
                    Head::Const(n, _) => n.as_str().to_string(),
                    Head::Proj(n, i, s) => {
                        let inner = self.v_show(s, depth - 1);
                        format!("{}.{i}[{}]", n.as_str(), inner)
                    }
                };
                let args: Vec<String> = (0..len)
                    .map(|i| self.v_show(v.neu_arg(&self.nbe.bump, i), depth - 1))
                    .collect();
                format!("({head} {})", args.join(" "))
            }
        }
    }
}

thread_local! {
    static DEBUG_UNFOLDS: std::cell::RefCell<Option<std::collections::HashMap<String, u64>>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constant-headed neutral applications are hash-consed per session:
    /// equal heads, universe levels and argument values give one value (and
    /// one set of memos), anything else a distinct one, and a session reset
    /// forgets them with the values they point to.
    #[test]
    fn neutral_applications_are_shared_within_a_session() {
        let mut nbe = Nbe::default();
        nbe.reset(false, true);
        let f = Name::new("s1:f");
        let g = Name::new("s1:g");
        let (a, b) = (nbe.alloc_nat_small(1000), nbe.alloc_nat_small(1001));
        let none = (std::ptr::null(), 0);
        let fab = nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a, b]);
        assert_eq!(nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a, b]), fab);
        // The same spine built by extending a shorter one.
        let fa = nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a]);
        let (fa_args, fa_len) = fa.neu_args_ptr_len(&nbe.bump);
        assert_eq!(nbe.alloc_neu_const(f, Levels::EMPTY, 0, (fa_args, fa_len), &[b]), fab);
        // Memos are those of the shared value.
        fab.as_neu_const(&nbe.bump).whnf.set(Some(a));
        let again = nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a, b]);
        assert_eq!(again.as_neu_const(&nbe.bump).whnf.get(), Some(a));
        // Force a full collision (slot and fingerprint) with the same head
        // and arity but unequal arguments.
        let (key, _) = neu_key(&nbe.bump, f, Levels::EMPTY, 0, &[], &[a, a]);
        nbe.neu_intern.fill(NeuInternSlot { fingerprint: key as u32, value: Some(fab) });
        assert_ne!(nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a, a]), fab);
        // Anything different is a different value.
        assert_ne!(nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[b, a]), fab);
        assert_ne!(nbe.alloc_neu_const(g, Levels::EMPTY, 0, none, &[a, b]), fab);
        assert_ne!(nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a, b, a]), fab);
        let u = Levels::from_univs(&[Univ::ZERO]);
        assert_ne!(nbe.alloc_neu_const(f, u, 0, none, &[a, b]), fab);
        // A reset forgets the table along with the bump memory it points into.
        nbe.reset(false, true);
        assert!(nbe.neu_intern.iter().all(|s| *s == NeuInternSlot::EMPTY));
        let (a2, b2) = (nbe.alloc_nat_small(1000), nbe.alloc_nat_small(1001));
        let fresh = nbe.alloc_neu_const(f, Levels::EMPTY, 0, none, &[a2, b2]);
        assert_eq!(fresh.as_neu_const(&nbe.bump).whnf.get(), None);
    }

    #[test]
    fn bump_alloc_and_reset_preserves_alignment() {
        let mut bump = Bump::default();
        for i in 0..5000u64 {
            let id = bump.alloc_val(NatSmallVal {
                tag: ValTag::NatSmall,
                _pad: 0,
                next_lvl: 0,
                n: i,
            });
            let p = bump.ptr(id).cast::<NatSmallVal>();
            assert_eq!(p.as_ptr() as usize % 8, 0);
            assert_eq!(unsafe { (*p.as_ptr()).n }, i);
        }
        assert!(bump.total_bytes >= 5000 * 16);
        bump.reset();
        assert_eq!(bump.total_bytes, 0);
        let id = bump.alloc_val(NatSmallVal {
            tag: ValTag::NatSmall,
            _pad: 0,
            next_lvl: 0,
            n: 42,
        });
        let p = bump.ptr(id).cast::<NatSmallVal>();
        assert_eq!(unsafe { (*p.as_ptr()).n }, 42);
    }

    #[test]
    fn bump_handles_survive_large_allocations_and_reuse() {
        let mut bump = Bump::default();
        let block = 256 * 1024;
        for round in 0..2 {
            let mut ids = Vec::new();
            for i in 0..(RETAIN_BYTES / block) + 2 {
                let (id, ptr) = bump.alloc_raw(block - 8);
                assert_eq!(bump.ptr(id), ptr);
                let last = bump.alloc_val((round + i) as u64);
                assert_eq!(bump.ptr(last).as_ptr(), ptr.as_ptr().wrapping_add(block - 8));
                ids.push(last);
            }
            for (i, id) in ids.into_iter().enumerate() {
                // SAFETY: each handle names the u64 written in this round.
                assert_eq!(unsafe { *bump.ptr(id).cast::<u64>().as_ptr() }, (round + i) as u64);
            }
            bump.reset();
            assert_eq!(bump.total_bytes, 0);
            assert_eq!(bump.high_id, 1 + (RETAIN_BYTES >> 3) as u64);
        }
    }

    #[test]
    fn small_buf_inline_and_overflow() {
        let mut buf = SmallBuf::<u32, 4>::new();
        for i in 0..10 {
            buf.push(i);
        }
        assert_eq!(buf.as_slice(), &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    }

    #[test]
    fn large_session_reuses_storage_not_cached_handles() {
        let mut nbe = Nbe::default();
        nbe.reset(false, true);
        let value = nbe.alloc_nat_small(1);
        let mut arena = crate::arena::interner::Arena::default();
        for i in 0..12_000 {
            let term = arena.intern(Node::Bvar(i));
            nbe.open_values.insert(term, 0, None, value);
            nbe.open_types.insert(term, 0, None, value, 1);
        }
        let term = arena.intern(Node::Bvar(42));
        assert_eq!(nbe.open_values.get(term, 0, None), Some(value));
        assert_eq!(nbe.open_types.get(term, 0, None), Some((value, 1)));
        nbe.reset(false, false);
        assert!(nbe.open_values.slots.len() > 16_384);
        assert!(nbe.open_types.slots.len() > 16_384);
        assert_eq!(nbe.open_values.get(term, 0, None), None);
        assert_eq!(nbe.open_types.get(term, 0, None), None);
        nbe.reset(false, true);
        assert!(nbe.open_values.slots.is_empty());
        assert!(nbe.open_types.slots.is_empty());
    }

    #[test]
    fn lossy_cache_insert_get_and_epoch_clear() {
        let mut cache: Lossy<u32, u64, 8> = Lossy::default();
        assert_eq!(cache.get(&1), None);
        cache.insert(1, 100);
        assert_eq!(cache.get(&1), Some(100));
        cache.clear();
        assert_eq!(cache.get(&1), None);
        cache.insert(1, 200);
        assert_eq!(cache.get(&1), Some(200));
    }

    #[test]
    fn environment_depth_counts_sparse_tails_and_wrapped_cons_lengths() {
        let mut k = Kernel::default();
        k.nbe.start_declaration(0, None, Params::EMPTY);
        let v = k.nbe.alloc_nat_small(0);
        let tail = k.nbe.intern_single_var_env(1 << 5, v);
        let mut env = Some(tail);
        for _ in 0..255 {
            env = k.nbe.push_env(env, v);
        }
        assert!(!k.env_depth_exceeds(env.unwrap(), 256));
        env = k.nbe.push_env(env, v);
        assert!(k.env_depth_exceeds(env.unwrap(), 256));
        for _ in 256..=u16::MAX {
            env = k.nbe.push_env(env, v);
        }
        let head = env.unwrap();
        assert_eq!(head.as_cons(&k.nbe.bump).cons_len, 0);
        assert!(k.env_depth_exceeds(head, 256));
    }

    #[test]
    fn string_expansions_share_only_visible_session_values() {
        let mut k = Kernel::default();
        k.refuel();
        // Only expansion is tested; the head need not reduce.
        let ty = k.intern(Node::Sort(Univ::ONE));
        let name = Name::new("s6:Strings6:ofList");
        let order = k.register(name, Params::EMPTY, ty, None, false, false);
        let full = k.intern(Node::String(StrLit::new("é€😀")));
        let short = k.intern(Node::String(StrLit::new("é€")));
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let first = k.nbe.alloc_str(full);
        let expanded = k.v_str_ctor(first).unwrap();
        let other = k.nbe.alloc_str(short);
        assert!(k.v_str_ctor(other).unwrap() != expanded);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let again = k.nbe.alloc_str(full);
        assert!(k.v_str_ctor(again).unwrap() == expanded);
        // Even a cache hit must not bypass the order check.
        k.order_limit = Some(order);
        assert!(k.v_str_ctor(again).is_err());
        k.nbe.invalidate();
        assert!(k.nbe.str_ctors.is_empty());
    }

    #[test]
    fn local_application_chains_compare_in_constant_depth() {
        // Checker threads have large stacks (`scheduler::WORKER_STACK`): the
        // refuted case below still recurses up to `DEPTH_LIMIT`.
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(local_application_chains_body)
            .unwrap()
            .join()
            .unwrap();
    }

    fn local_application_chains_body() {
        // With `s : T -> T`, compare `s (s (... A1))` against `s (s (... A2))`,
        // deeper than the NbE recursion limit, where `A1 := o` and `A2 := o`
        // are different definitions of one value: congruence must not need
        // a frame per application.
        let mut k = Kernel::default();
        k.refuel();
        let sort = k.intern(Node::Sort(Univ::ONE));
        let t = Name::new("s1:T");
        k.register(t, Params::EMPTY, sort, None, false, false);
        let t = k.intern(Node::Const(t, Levels::empty()));
        let fun_ty = k.intern(Node::Pi(t, t));
        let leaf = |k: &mut Kernel, name: &str, value: Option<ExprId>| {
            let name = Name::new(name);
            k.register(name, Params::EMPTY, t, value, value.is_some(), false);
            k.set_height(name, 2);
            name
        };
        let o = leaf(&mut k, "s1:o", None);
        let o = k.intern(Node::Const(o, Levels::empty()));
        let (a1, a2) = (leaf(&mut k, "s2:A1", Some(o)), leaf(&mut k, "s2:A2", Some(o)));
        let (o1, o2) = (leaf(&mut k, "s2:O1", None), leaf(&mut k, "s2:O2", None));
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let fun_ty = k.v_eval(fun_ty, None, 0).unwrap();
        let s = k.v_with_local(0, fun_ty, |_, s| Ok(s)).unwrap();
        let local = s.as_neu_local(&k.nbe.bump).local;
        let chain = |k: &mut Kernel, bottom: Name| {
            let mut v = k.v_neu(Head::Const(bottom, Levels::empty()), &[]);
            for _ in 0..5 * DEPTH_LIMIT {
                v = k.v_neu(Head::Local(local), &[v]);
            }
            v
        };
        let (a, b) = (chain(&mut k, a1), chain(&mut k, a2));
        assert!(k.v_conv(a, b).unwrap());
        // Different opaque bottoms are never shown equal.
        let (c, d) = (chain(&mut k, o1), chain(&mut k, o2));
        assert!(!matches!(k.v_conv(c, d), Ok(true)));
    }

    #[test]
    fn projection_meets_definition_before_unfolding_its_body() {
        // Box stores a type. Comparing boxed.field with that very type should
        // expose the field, not traverse the chain of aliases on either side.
        for reverse in [false, true] {
            let mut k = Kernel::default();
            k.refuel();
            let ty = k.intern(Node::Sort(Univ::ONE));
            let mut field = k.intern(Node::Sort(Univ::ZERO));
            let mut alias = Name::new("s1:A");
            for i in 0..128 {
                alias = Name::new(&format!("s4:A{i:03}"));
                k.register(alias, Params::EMPTY, ty, Some(field), true, false);
                k.set_height(alias, i + 2);
                field = k.intern(Node::Const(alias, Levels::empty()));
            }
            let name = Name::new("s3:Box");
            let ctor = Name::new("s3:Boxs2:mk");
            let boxed = Name::new("s5:boxed");
            let sort = k.intern(Node::Sort(Univ::succ(Univ::ONE)));
            k.register(name, Params::EMPTY, sort, None, false, false);
            let box_ty = k.intern(Node::Const(name, Levels::empty()));
            let ctor_ty = k.intern(Node::Pi(ty, box_ty));
            k.register(ctor, Params::EMPTY, ctor_ty, None, false, false);
            std::sync::Arc::make_mut(&mut k.structures).insert(
                name,
                crate::kernel::projection::Structure { ctor, num_params: 0, fields: 1, eta: true },
            );
            let mk = k.intern(Node::Const(ctor, Levels::empty()));
            let value = k.intern(Node::App(mk, field));
            k.register(boxed, Params::EMPTY, box_ty, Some(value), true, false);
            k.set_height(boxed, 1);
            k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
            k.nbe.step_cap = 128;
            let s = k.v_neu(Head::Const(boxed, Levels::empty()), &[]);
            let proj = k.v_neu(Head::Proj(name, 0, s), &[]);
            let rhs = k.v_neu(Head::Const(alias, Levels::empty()), &[]);
            let (a, b) = if reverse { (rhs, proj) } else { (proj, rhs) };
            assert!(k.v_conv(a, b).unwrap());
        }
    }

    /// The predecessor of 2^64 is recorded lazily, as a big number, but
    /// equals the machine-word literal 2^64 - 1 (and only that one).
    #[test]
    fn lazy_big_predecessor_equals_small_literal() {
        let mut k = Kernel::default();
        k.refuel();
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let two64 = num_bigint::BigUint::from(1u8) << 64u32;
        for (big, small, equal) in [(two64.clone(), u64::MAX, true), (two64 + 1u8, u64::MAX, false)] {
            let lit = k.intern(Node::Nat(crate::arena::lit::NatLit::from_big(big)));
            let big = k.v_eval_atom(lit).unwrap();
            assert_eq!(big.tag(&k.nbe.bump), ValTag::NatBig);
            let id = big.as_nat_big(&k.nbe.bump).id;
            let pred = k.nbe.nats.pred(id, &k.arena).unwrap();
            let pred = k.v_nat_from_id(pred);
            let small = k.nbe.alloc_nat_small(small);
            assert_eq!(k.v_conv(pred, small).unwrap(), equal);
            assert_eq!(k.v_conv(small, pred).unwrap(), equal);
        }
    }

    #[test]
    fn checked_spine_preserves_non_dependent_arguments() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 0);
        let levels = Levels::empty();
        let t = k.intern(Node::Const(fx.ty, levels));
        let unary = k.intern(Node::Pi(t, t));
        let binary = k.intern(Node::Pi(t, unary));
        let f = Name::new("s1:f");
        k.register(f, Params::EMPTY, binary, None, false, false);
        let head = k.intern(Node::Const(f, levels));
        let arg = k.intern(Node::Const(fx.other, levels));
        let partial = k.intern(Node::App(head, arg));
        let var = k.intern(Node::Bvar(0));
        let open = k.intern(Node::App(partial, var));
        let closed = k.intern(Node::App(partial, arg));
        let bad = k.intern(Node::App(partial, t));
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let ty = k.v_eval(t, None, 0).unwrap();
        let v = k.v_eval(arg, None, 0).unwrap();
        let local = k.intern_local(0, ty);
        let env = k.v_push(None, local);
        for (term, env, last) in [(open, env, local), (closed, None, v)] {
            let env = k.v_thin_env(term, env);
            k.v_infer(term, env, 0, false).unwrap();
            assert_eq!(k.v_infer(term, env, 0, true).unwrap(), ty);
            let value = k.v_delay_thinned(term, env, 0).unwrap();
            if env.is_none() {
                assert_eq!(value.tag(&k.nbe.bump), ValTag::Thunk);
            } else {
                assert_eq!(value.tag(&k.nbe.bump), ValTag::NeuConst);
            }
            let value = k.v_force(value).unwrap();
            assert_eq!(value.neu_arg(&k.nbe.bump, 0), v);
            assert_eq!(value.neu_arg(&k.nbe.bump, 1), last);
        }
        assert!(k.v_infer(bad, None, 0, true).is_err());
    }

    #[test]
    fn delta_memo_is_per_application_and_respects_visibility() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 1);
        let ty = k.intern(Node::Const(fx.ty, Levels::empty()));
        let unary = k.intern(Node::Pi(ty, ty));
        let g = Name::new("s1:g");
        k.register(g, Params::EMPTY, unary, None, false, false);
        let head = k.intern(Node::Const(g, Levels::empty()));
        let x = k.intern(Node::Bvar(0));
        let app = k.intern(Node::App(head, x));
        let body = k.intern(Node::Lam(ty, app));
        let f = Name::new("s1:f");
        let order = k.register(f, Params::EMPTY, unary, Some(body), true, false);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        for arg in [fx.chain_end, fx.other] {
            let v = k.v_neu(Head::Const(arg, Levels::empty()), &[]);
            let fv = k.v_neu(Head::Const(f, Levels::empty()), &[v]);
            let once = k.v_unfold(fv).unwrap().unwrap();
            assert_eq!(once.as_neu_const(&k.nbe.bump).name, g);
            assert!(once.neu_arg(&k.nbe.bump, 0) == v);
            assert!(k.v_unfold(fv).unwrap() == Some(once));
        }
        k.order_limit = Some(order);
        k.nbe.start_declaration(k.arena.checkpoint(), k.order_limit, Params::EMPTY);
        let hidden = k.v_neu(Head::Const(f, Levels::empty()), &[]);
        assert!(k.v_unfold(hidden).is_err());
    }

    #[test]
    fn shared_whnf_work_does_not_trigger_speculation() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 4096);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let shared = k.v_neu(Head::Const(fx.chain_end, Levels::empty()), &[]);
        let start = k.v_conversion_steps();
        let reduced = k.v_whnf(shared).unwrap();
        let spent = k.nbe.steps;
        assert!(spent >= 4_000);
        assert_eq!(k.v_conversion_steps(), start);
        assert!(k.v_whnf(shared).unwrap() == reduced);
        assert_eq!(k.nbe.steps, spent);
    }

    #[test]
    fn forcing_steps_count_nested_and_failed_forcing_once() {
        let mut k = Kernel::default();
        k.refuel();
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let outer: R<()> = k.v_forcing(|k| {
            k.nbe.steps += 5;
            k.v_forcing(|k| {
                k.nbe.steps += 3;
                Ok(())
            })?;
            k.nbe.steps += 2;
            Ok(())
        });
        assert!(outer.is_ok());
        assert_eq!(k.nbe.forcing_steps, 10);
        // Work outside forcing is a conversion's own.
        k.nbe.steps += 7;
        assert_eq!(k.nbe.forcing_steps, 10);
        // A forcing that bails still counts the steps it spent.
        let failed: R<()> = k.v_forcing(|k| {
            k.nbe.steps += 4;
            Err(Bail(line!()))
        });
        assert!(failed.is_err());
        assert_eq!(k.nbe.forcing_steps, 14);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        assert_eq!(k.nbe.forcing_steps, 0);
    }

    /// `le x y := P0 x y`, `Pi x y := P(i+1) x y`, ..., `P(n-1) x y := Q x y`,
    /// `ge x y := le y x` has a lower height than `le`. Unfolding `ge`
    /// first avoids walking either side of the chain down to `Q`.
    #[test]
    fn conversion_unfolds_forwarder_before_taller_head() {
        let n = 200;
        let mut k = Kernel::default();
        k.refuel();
        let ty = k.intern(Node::Sort(Univ::ONE));
        let prop = k.intern(Node::Sort(Univ::ZERO));
        let t = Name::new("s1:T");
        k.register(t, Params::EMPTY, ty, None, false, false);
        let t_ty = k.intern(Node::Const(t, Levels::empty()));
        let rel_ty = k.intern(Node::Pi(t_ty, prop));
        let rel_ty = k.intern(Node::Pi(t_ty, rel_ty));
        let (x0, x1) = (k.intern(Node::Bvar(0)), k.intern(Node::Bvar(1)));
        // `fun x y => f a b` for the given argument order.
        let lam2 = |k: &mut Kernel, f: Name, swap: bool| {
            let f = k.intern(Node::Const(f, Levels::empty()));
            let (p, q) = if swap { (x0, x1) } else { (x1, x0) };
            let app = k.intern(Node::App(f, p));
            let app = k.intern(Node::App(app, q));
            let body = k.intern(Node::Lam(t_ty, app));
            k.intern(Node::Lam(t_ty, body))
        };
        let q = Name::new("s1:Q");
        k.register(q, Params::EMPTY, rel_ty, None, false, false);
        let mut next = q;
        for i in (0..n).rev() {
            let digits = i.to_string();
            let p = Name::new(&format!("s{}:P{digits}", digits.len() + 1));
            let value = lam2(&mut k, next, false);
            k.register(p, Params::EMPTY, rel_ty, Some(value), true, false);
            k.set_height(p, (n - i) as u64);
            next = p;
        }
        let (le, ge) = (Name::new("s2:le"), Name::new("s2:ge"));
        let le_value = lam2(&mut k, next, false);
        k.register(le, Params::EMPTY, rel_ty, Some(le_value), true, false);
        k.set_height(le, n as u64 + 100);
        let ge_value = lam2(&mut k, le, true);
        k.register(ge, Params::EMPTY, rel_ty, Some(ge_value), true, false);
        k.set_height(ge, 1);
        let (a, b) = (Name::new("s1:a"), Name::new("s1:b"));
        k.register(a, Params::EMPTY, t_ty, None, false, false);
        k.register(b, Params::EMPTY, t_ty, None, false, false);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let (va, vb) = (
            k.v_neu(Head::Const(a, Levels::empty()), &[]),
            k.v_neu(Head::Const(b, Levels::empty()), &[]),
        );
        let lhs = k.v_neu(Head::Const(le, Levels::empty()), &[va, vb]);
        let rhs = k.v_neu(Head::Const(ge, Levels::empty()), &[vb, va]);
        for (left, right) in [(lhs, rhs), (rhs, lhs)] {
            let before = k.nbe.steps;
            assert!(matches!(k.v_conv(left, right), Ok(true)));
            assert!(k.nbe.steps - before < 32);
        }
        let wrong = k.v_neu(Head::Const(ge, Levels::empty()), &[va, vb]);
        assert!(matches!(k.v_conv(lhs, wrong), Ok(false)));
    }

    #[test]
    fn argument_probes_skip_pairs_that_reduce_on_both_sides() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 2);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let mut c = |name| k.v_neu(Head::Const(name, Levels::empty()), &[]);
        let (x, y, b, t) = (c(fx.cheap_ctors[0]), c(fx.cheap_ctors[1]), c(fx.other), c(fx.ty));
        let (d2, d1) = (c(fx.chain_end), c(Name::new("s2:d1")));
        let pair = k.v_neu(Head::Const(fx.mk, Levels::empty()), &[t, b, x]);
        // Distinct rigid atoms, and an atom against a definition: probed.
        assert!(k.v_probe_refutable(x, y));
        assert!(k.v_probe_refutable(d2, b));
        assert!(k.v_probe_refutable(b, d2));
        // The same head, two definitions, or a rigid application against a
        // definition: left to the forward comparison.
        assert!(!k.v_probe_refutable(x, x));
        assert!(!k.v_probe_refutable(d2, d1));
        assert!(!k.v_probe_refutable(pair, d2));
        // A probe still refutes distinct constructors.
        assert!(matches!(k.v_conv(x, y), Ok(false)));
    }

    #[test]
    fn closed_refutation_needs_a_decisive_result() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 0);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let [x, y] = fx.cheap_ctors.map(|name| k.v_neu(Head::Const(name, Levels::empty()), &[]));
        let applied = k.v_neu(Head::Const(fx.mk, Levels::empty()), &[x]);
        assert!(k.v_closed_expr(applied).is_none());
        let a = k.v_closed_expr(x).unwrap();
        let b = k.v_closed_expr(y).unwrap();
        assert!(!k.fast_eval_disprove_closed_metered(a, b, 0).0);
        assert!(!k.known_refuted_closed(a, b));
        assert!(!k.v_race_disprove(x, x));
        assert!(k.nbe.race.is_none());
        k.nbe.race = Some(DisproveRace { a, b, last_budget: 200_000, refuted: false });
        k.v_race_tick().unwrap();
        assert!(!k.known_refuted_closed(b, a));
        k.nbe.steps = 32_768;
        assert!(matches!(k.v_race_tick(), Err(Bail(RACE_BAIL_LINE))));
        assert!(k.known_refuted_closed(b, a));
        assert_eq!(k.nbe.soft_bails, 1);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        assert!(k.nbe.race.is_none());
        assert_eq!(k.nbe.spec_fast_steps, 0);
    }

    #[test]
    fn constructor_mismatch_decides_before_structure_eta() {
        // `S.mk T d4096 E.x` against `S.mk T b E.y`: the cheap `E` field
        // refutes the arguments; structure eta must not then compare the
        // fields again in order, unfolding the whole definition chain.
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 4096);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        k.nbe.step_cap = 512;
        let mut c = |name| k.v_neu(Head::Const(name, Levels::empty()), &[]);
        let (t, x, y) = (c(fx.ty), c(fx.cheap_ctors[0]), c(fx.cheap_ctors[1]));
        let (expensive, other) = (c(fx.chain_end), c(fx.other));
        let lhs = k.v_neu(Head::Const(fx.mk, Levels::empty()), &[t, expensive, x]);
        let rhs = k.v_neu(Head::Const(fx.mk, Levels::empty()), &[t, other, y]);
        assert!(matches!(k.v_conv(lhs, rhs), Ok(false)));
    }

    #[test]
    fn nested_matcher_dispatches_both_arguments_or_falls_back() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = crate::kernel::defeq::constructor_fixture(&mut k, 0);
        let levels = Levels::empty();
        let e = k.intern(Node::Const(Name::new("s1:E"), levels));
        let rec = Name::new("s1:Es3:rec");
        let cases = Name::new("s5:cases");
        let matcher = Name::new("s5:match");
        let f = Name::new("s1:f");
        let x = k.intern(Node::Const(fx.cheap_ctors[0], levels));
        let y = k.intern(Node::Const(fx.cheap_ctors[1], levels));
        let a = k.intern(Node::Bvar(0));
        let b = k.intern(Node::Bvar(1));
        let c = k.intern(Node::Bvar(2));
        let lam = |k: &mut Kernel, n: usize, body| {
            (0..n).fold(body, |body, _| k.intern(Node::Lam(e, body)))
        };
        let app = |k: &mut Kernel, name, args: &[ExprId]| {
            let head = k.intern(Node::Const(name, levels));
            args.iter().fold(head, |h, &arg| k.intern(Node::App(h, arg)))
        };
        // Give the fixture's two nullary constructors actual iota rules.
        let rules = [lam(&mut k, 3, b), lam(&mut k, 3, a)];
        let r = std::sync::Arc::make_mut(&mut k.recursors).get_mut(&rec).unwrap();
        for (rule, rhs) in r.rules.iter_mut().zip(rules) {
            rule.1 = rhs;
        }
        k.register(rec, Params::EMPTY, e, None, false, false);
        let body = app(&mut k, rec, &[e, b, a, c]);
        let body = lam(&mut k, 3, body);
        k.register(cases, Params::EMPTY, e, Some(body), true, false);
        // match u v := cases u (cases v x y) (cases v y x)
        let left = app(&mut k, cases, &[a, x, y]);
        let right = app(&mut k, cases, &[a, y, x]);
        let body = app(&mut k, cases, &[b, left, right]);
        let body = lam(&mut k, 2, body);
        k.register(matcher, Params::EMPTY, e, Some(body), true, false);
        let body = app(&mut k, matcher, &[b, a]);
        let body = lam(&mut k, 2, body);
        let order = k.register(f, Params::EMPTY, e, Some(body), true, false);
        let names = &k.nbe.known_names;
        let rule = derive_rule(&k, body, order, names.nat_rec(), names.nat_zero(), names.nat_succ()).unwrap();
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let [x, y] = fx.cheap_ctors.map(|n| k.v_neu(Head::Const(n, levels), &[]));
        let dom = k.v_eval(e, None, 0).unwrap();
        let local = k.intern_local(0, dom);
        for (u, v, expected) in [
            (x, x, Some(x)), (x, y, Some(y)), (y, x, Some(y)), (y, y, Some(x)),
            (local, x, None), (x, local, None),
        ] {
            let value = k.v_neu(Head::Const(f, levels), &[u, v]);
            assert_eq!(k.v_fire_rule(&rule, levels, Params::EMPTY, value, 2).unwrap(), expected);
        }
    }

    #[test]
    fn closed_bool_with_universe_polymorphic_argument_uses_fast_eval() {
        // `pick (id.{1} Bool true)` against `true`, with `pick b := b`: the
        // argument applies a universe-polymorphic constant, which the fast
        // evaluator runs like any closed term since levels never affect
        // evaluation.
        let mut k = Kernel::default();
        k.refuel();
        let ty = k.intern(Node::Sort(Univ::ONE));
        let bool_name = Name::new("s4:Bool");
        let (false_name, true_name) = (Name::new("s4:Bools5:false"), Name::new("s4:Bools4:true"));
        k.register(bool_name, Params::EMPTY, ty, None, false, false);
        let bool_ty = k.intern(Node::Const(bool_name, Levels::empty()));
        for ctor in [false_name, true_name] {
            k.register(ctor, Params::EMPTY, bool_ty, None, false, false);
        }
        std::sync::Arc::make_mut(&mut k.recursors).insert(
            Name::new("s4:Bools3:rec"),
            crate::kernel::recursor::Recursor {
                structure: None,
                structure_sort: None,
                major_sort_check: false,
                // Never applied: the rules only list the constructors.
                rules: vec![(false_name, ty, 0), (true_name, ty, 0)],
                params: Vec::new(),
                num_params: 0,
                constructor_params: 0,
                num_motives: 1,
                num_minors: 2,
                num_indices: 0,
                is_recursive: false,
                k_indices: None,
            },
        );
        std::sync::Arc::make_mut(&mut k.inductives).insert(bool_name);
        assert!(k.is_canonical_bool());
        // `id.{u} : {α : Sort u} → α → α := fun α x => x`.
        let u = Name::new("s1:u");
        let sort_u = k.intern(Node::Sort(Univ::param(u)));
        let (x0, x1) = (k.intern(Node::Bvar(0)), k.intern(Node::Bvar(1)));
        let id_ty = k.intern(Node::Pi(x0, x1));
        let id_ty = k.intern(Node::Pi(sort_u, id_ty));
        let id_value = k.intern(Node::Lam(x0, x0));
        let id_value = k.intern(Node::Lam(sort_u, id_value));
        let id = Name::new("s2:id");
        k.register(id, Params::from_names(&[u]), id_ty, Some(id_value), true, false);
        let pick = Name::new("s4:pick");
        let pick_ty = k.intern(Node::Pi(bool_ty, bool_ty));
        let pick_value = k.intern(Node::Lam(bool_ty, x0));
        k.register(pick, Params::EMPTY, pick_ty, Some(pick_value), true, false);
        k.nbe.start_declaration(k.arena.checkpoint(), None, Params::EMPTY);
        let bool_val = k.v_neu(Head::Const(bool_name, Levels::empty()), &[]);
        let true_val = k.v_neu(Head::Const(true_name, Levels::empty()), &[]);
        let one = Levels::from_univs(&[Univ::ONE]);
        let arg = k.v_neu(Head::Const(id, one), &[bool_val, true_val]);
        let picked = k.v_neu(Head::Const(pick, Levels::empty()), &[arg]);
        assert_eq!(k.v_try_fast_bool(picked, true_val, true), Some(true));
        // A level count that does not match the constant's parameters is
        // refused, as the evaluator's compiler refuses it.
        let two = Levels::from_univs(&[Univ::ONE, Univ::ONE]);
        for levels in [Levels::empty(), two] {
            let bad = k.v_neu(Head::Const(id, levels), &[bool_val, true_val]);
            let picked = k.v_neu(Head::Const(pick, Levels::empty()), &[bad]);
            assert_eq!(k.v_try_fast_bool(picked, true_val, true), None);
        }
        assert_eq!(k.v_try_fast_bool(arg, true_val, true), Some(true));
        assert!(k.v_as_fast_arg(arg, 64, &mut 2).is_none());
        assert!(k.v_as_fast_arg(arg, 64, &mut 3).is_some());
    }

    #[test]
    fn argument_masks_handle_wide_applications() {
        assert!(mask_bit(1 << 63, 63));
        assert!(!mask_bit(u64::MAX, 64));
        assert!(!mask_bit(u64::MAX, usize::MAX));
        let bits = ProofMask::Bits(u64::MAX);
        assert!(bits.is_proof(0) && bits.is_proof(63) && !bits.is_proof(64));
        let large = ProofMask::Large(vec![false, true].into());
        assert!(!large.is_proof(0) && large.is_proof(1) && !large.is_proof(2));
        // Recursors with more than 64 arguments: no argument past the masks
        // is skipped, and no shift overflows.
        for i in 0..200 {
            let skipped = arg_skipped(Some(&bits), 0, i);
            assert_eq!(skipped, i < 64);
            assert_eq!(arg_skipped(None, u64::MAX, i), i < 64);
            assert!(!arg_skipped(Some(&large), 0, i + 2));
        }
    }
}
