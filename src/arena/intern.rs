//! Interning of names and universe levels behind 32-bit handles.
//!
//! Expression nodes store these handles instead of owned strings and level
//! vectors, which keeps every node at 16 bytes. Interned values live for the
//! rest of the process: the kernel never forgets a name or level it has seen,
//! and the number of distinct ones is small compared with the number of
//! expressions. Tables are per thread, so handles must not cross threads,
//! except through a frozen table (`freeze`) that other threads layer their
//! own over (`adopt`): handles of the frozen table mean the same everywhere.

use crate::hash::HashMap;
use std::{cell::RefCell, hash::Hash, sync::Arc};

const STR_SLAB_CHUNK: usize = 1 << 20;
pub(crate) const STR_SHARDS: usize = 32;

/// Deterministic fast shard selector in `0..STR_SHARDS`. Mixes the tail of the
/// string (Lean hierarchical names share long prefixes like `s7:Mathlib...`)
/// with its length so shards stay uniformly balanced.
#[inline(always)]
pub(crate) fn str_shard(s: &str) -> usize {
    let b = s.as_bytes();
    let len = b.len();
    if len == 0 {
        return 0;
    }
    let tail = if len >= 8 {
        u64::from_le_bytes(b[len - 8..].try_into().unwrap())
    } else {
        let mut h = len as u64;
        for &c in b {
            h = h.wrapping_mul(0x517c_c1b7_2722_0a95) ^ u64::from(c);
        }
        h
    };
    let mixed = (tail ^ (len as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    ((mixed >> 59) as usize) & (STR_SHARDS - 1)
}

/// Owned immutable byte slabs backing `&'static str` slices built in parallel
/// on worker threads before being adopted into [`StrInterner`].
pub(crate) struct StrSlabOwner {
    pub(crate) chunks: Vec<Vec<u8>>,
}

// SAFETY: `chunks` are plain owned `Vec<u8>` buffers.
unsafe impl Send for StrSlabOwner {}

pub(crate) struct StrInterner {
    base: Option<Arc<StrInterner>>,
    base_len: u32,
    shards: Box<[HashMap<&'static str, u32>; STR_SHARDS]>,
    values: Vec<&'static str>,
    /// Owned immutable byte chunks backing every `&'static str` in `values`.
    chunks: Vec<Vec<u8>>,
    cur: Vec<u8>,
    /// The pages of `chunks` and `values` that [`Self::text_to_file`] moved.
    text_pages: std::sync::OnceLock<super::interner::FilePages>,
    /// On a frozen table: the entries every thread adds over it.
    layer: Option<Arc<SharedLayer<&'static str>>>,
    /// On a layer over such a table: where entries go (`shards` caches
    /// them).
    shared: Option<Arc<SharedLayer<&'static str>>>,
}

// SAFETY: Every `&'static str` in `shards`/`values` points into immutable bytes
// owned by `chunks`/`cur` (or `base`), which are never mutated or reallocated
// once stored, and `StrInterner` is only shared across threads behind `Arc`.
unsafe impl Send for StrInterner {}
unsafe impl Sync for StrInterner {}

impl StrInterner {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            base_len: 0,
            shards: Box::new(std::array::from_fn(|_| HashMap::default())),
            values: Vec::new(),
            chunks: Vec::new(),
            cur: Vec::new(),
            text_pages: Default::default(),
            layer: None,
            shared: None,
        }
    }

    fn overlay(base: Arc<StrInterner>) -> Self {
        Self {
            base_len: base.len(),
            shared: base.layer.clone(),
            base: Some(base),
            shards: Box::new(std::array::from_fn(|_| HashMap::default())),
            values: Vec::new(),
            chunks: Vec::new(),
            cur: Vec::new(),
            text_pages: Default::default(),
            layer: None,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> u32 {
        self.base_len + self.values.len() as u32
    }

    pub(crate) fn is_fresh(&self) -> bool {
        self.base.is_none() && self.values.is_empty()
    }

    /// Release the reverse string->id hash shards on a large base table before
    /// freezing, keeping only the specified IDs indexed (e.g. special kernel
    /// constants and recursor/inductive names) while preserving `values` and
    /// backing byte slabs intact for O(1) `Name::as_str()`.
    pub(crate) fn prune_index(&mut self, keep_ids: &[u32]) {
        if self.base.is_some() || self.values.len() < 16_384 {
            return;
        }
        for s in self.shards.iter_mut() {
            *s = HashMap::default();
        }
        for &id in keep_ids {
            if let Some(&s) = self.values.get(id as usize) {
                self.shards[str_shard(s)].insert(s, id);
            }
        }
    }

    /// Move the text of the names of a table to freeze out of memory:
    /// checking compares their ids and reads the text of a few.
    pub(crate) fn text_to_file(&self) {
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        {
            let mut full: Vec<*const [u8]> =
                self.chunks.iter().map(|chunk| &raw const chunk[..]).collect();
            full.push(std::ptr::slice_from_raw_parts(
                self.values.as_ptr().cast(),
                std::mem::size_of_val(&self.values[..]),
            ));
            // SAFETY: only `cur` is ever written, never `chunks`, and a frozen
            // table gets no more `values`.
            let _ = self.text_pages.set(unsafe { super::interner::move_to_file(&full) });
        }
    }

    /// Drop the text that was read since [`Self::text_to_file`].
    pub(crate) fn evict_text(&self) {
        // SAFETY: `chunks` and `values` live as long as `self`, which is
        // frozen: nothing writes them.
        if let Some(pages) = self.text_pages.get() {
            unsafe { pages.evict() };
        }
    }

    #[inline]
    pub(crate) fn flat_base_values(&self) -> (*const &'static str, u32) {
        if self.base.is_none() {
            (self.values.as_ptr(), self.values.len() as u32)
        } else {
            (std::ptr::null(), 0)
        }
    }

    pub(crate) fn reserve(&mut self, extra: usize) {
        let per = (extra / STR_SHARDS).max(16);
        for s in self.shards.iter_mut() {
            s.reserve(per);
        }
        self.values.reserve(extra);
    }

    #[inline]
    fn find_in_shard(&self, value: &str, shard: usize) -> Option<u32> {
        if let Some(base) = &self.base
            && let Some(id) = base.find_in_shard(value, shard)
        {
            return Some(id);
        }
        self.shards[shard].get(value).copied()
    }

    #[cold]
    fn grow_cur(&mut self) {
        if !self.cur.is_empty() {
            let full = std::mem::replace(&mut self.cur, Vec::with_capacity(STR_SLAB_CHUNK));
            // Keep as `Vec<u8>` (never shrink/reallocate!) so pointers stay valid.
            self.chunks.push(full);
        } else {
            self.cur = Vec::with_capacity(STR_SLAB_CHUNK);
        }
    }

    #[inline]
    fn alloc_str(&mut self, s: &str) -> &'static str {
        if s.is_empty() {
            return "";
        }
        let bytes = s.as_bytes();
        if bytes.len() > STR_SLAB_CHUNK / 2 {
            let owned = bytes.to_vec();
            let ptr = owned.as_ptr();
            let len = owned.len();
            self.chunks.push(owned);
            return unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len)) };
        }
        if self.cur.len() + bytes.len() > self.cur.capacity() {
            self.grow_cur();
        }
        let start = self.cur.len();
        self.cur.extend_from_slice(bytes);
        let ptr = unsafe { self.cur.as_ptr().add(start) };
        unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, bytes.len())) }
    }

    #[inline]
    pub(crate) fn intern(&mut self, value: &str) -> u32 {
        let shard = str_shard(value);
        if let Some(base) = &self.base
            && let Some(id) = base.find_in_shard(value, shard)
        {
            return id;
        }
        if let Some(shared) = &self.shared {
            if let Some(&id) = self.shards[shard].get(value) {
                return id;
            }
            // Shared entries live as long as the process.
            let id = shared.intern(value, || &*Box::leak(value.to_owned().into_boxed_str()));
            self.shards[shard].insert(shared.get(id), id);
            return id;
        }
        let bytes = value.as_bytes();
        if !bytes.is_empty() && bytes.len() <= STR_SLAB_CHUNK / 2 {
            if self.cur.len() + bytes.len() > self.cur.capacity() {
                self.grow_cur();
            }
            let start = self.cur.len();
            self.cur.extend_from_slice(bytes);
            let ptr = unsafe { self.cur.as_ptr().add(start) };
            // SAFETY: `bytes` came from `&str` and `self.cur` never reallocates
            // once `candidate` is committed (on `Occupied` we immediately drop
            // `candidate` and rewind `self.cur`).
            let candidate = unsafe {
                std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, bytes.len()))
            };
            let next_id = self.len();
            match self.shards[shard].entry(candidate) {
                std::collections::hash_map::Entry::Occupied(e) => {
                    self.cur.truncate(start);
                    return *e.get();
                }
                std::collections::hash_map::Entry::Vacant(e) => {
                    crate::diag::count(crate::diag::Counter::LevelsCreated);
                    self.values.push(candidate);
                    e.insert(next_id);
                    return next_id;
                }
            }
        }
        if let Some(id) = self.shards[shard].get(value).copied() {
            return id;
        }
        crate::diag::count(crate::diag::Counter::LevelsCreated);
        let id = self.len();
        let leaked = self.alloc_str(value);
        self.values.push(leaked);
        self.shards[shard].insert(leaked, id);
        id
    }

    /// Install pre-built sharded tables constructed in parallel on worker
    /// threads into a fresh base interner (`self.is_fresh()`).
    pub(crate) fn install_parallel_shards(
        &mut self,
        shards: Box<[HashMap<&'static str, u32>; STR_SHARDS]>,
        values: Vec<&'static str>,
        slabs: Vec<StrSlabOwner>,
    ) {
        assert!(self.is_fresh());
        self.shards = shards;
        self.values = values;
        for owner in slabs {
            self.chunks.extend(owner.chunks);
        }
    }

    #[inline]
    pub(crate) fn get(&self, id: u32) -> &'static str {
        match &self.base {
            Some(base) if id < self.base_len => base.get(id),
            _ => match &self.shared {
                Some(shared) => shared.get(id),
                None => self.values[(id - self.base_len) as usize],
            },
        }
    }
}

macro_rules! with_str_interner {
    ($table:ident) => {
        thread_local! {
            static $table: std::cell::RefCell<$crate::arena::intern::StrInterner> =
                std::cell::RefCell::new($crate::arena::intern::StrInterner::new());
        }
    };
}
pub(crate) use with_str_interner;

#[inline]
pub(crate) fn update_str<R>(
    table: &'static std::thread::LocalKey<RefCell<StrInterner>>,
    f: impl FnOnce(&mut StrInterner) -> R,
) -> R {
    table.with(|table| f(&mut table.borrow_mut()))
}

#[inline]
pub(crate) fn lookup_str(
    table: &'static std::thread::LocalKey<RefCell<StrInterner>>,
    id: u32,
) -> &'static str {
    table.with(|table| table.borrow().get(id))
}

pub(crate) fn freeze_str(
    table: &'static std::thread::LocalKey<RefCell<StrInterner>>,
) -> Arc<StrInterner> {
    table.with(|table| {
        let mut table = table.borrow_mut();
        if table.shared.is_some()
            && let Some(base) = table.base.clone()
        {
            // Already a layer every thread shares.
            return base;
        }
        let mut frozen = std::mem::replace(&mut *table, StrInterner::new());
        frozen.layer = Some(Arc::new(SharedLayer::new(frozen.len())));
        let frozen = Arc::new(frozen);
        *table = StrInterner::overlay(frozen.clone());
        frozen
    })
}

pub(crate) fn adopt_str(
    table: &'static std::thread::LocalKey<RefCell<StrInterner>>,
    base: Arc<StrInterner>,
) {
    table.with(|table| *table.borrow_mut() = StrInterner::overlay(base));
}

pub(crate) struct Interner<T: ?Sized + 'static> {
    /// A frozen table shared with other threads, holding handles below
    /// `base_len`.
    base: Option<Arc<Interner<T>>>,
    base_len: u32,
    ids: HashMap<&'static T, u32>,
    values: Vec<&'static T>,
    /// On a frozen table: the entries every thread adds over it.
    layer: Option<Arc<SharedLayer<&'static T>>>,
    /// On a layer over such a table: where entries go (`ids` caches them).
    shared: Option<Arc<SharedLayer<&'static T>>>,
}

impl<T: ?Sized + Eq + Hash + 'static> Interner<T> {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            base_len: 0,
            ids: HashMap::default(),
            values: Vec::new(),
            layer: None,
            shared: None,
        }
    }

    fn overlay(base: Arc<Interner<T>>) -> Self {
        Self {
            base_len: base.len(),
            shared: base.layer.clone(),
            base: Some(base),
            ids: HashMap::default(),
            values: Vec::new(),
            layer: None,
        }
    }

    fn len(&self) -> u32 {
        self.base_len + self.values.len() as u32
    }

    fn find(&self, value: &T) -> Option<u32> {
        if let Some(base) = &self.base
            && let Some(id) = base.find(value)
        {
            return Some(id);
        }
        self.ids.get(value).copied()
    }

    pub(crate) fn intern(&mut self, value: &T, leak: impl FnOnce(&T) -> &'static T) -> u32 {
        if let Some(id) = self.find(value) {
            return id;
        }
        if let Some(shared) = &self.shared {
            // Shared entries live as long as the process: not in `values`,
            // which `drop` frees.
            let id = shared.intern(value, || leak(value));
            self.ids.insert(shared.get(id), id);
            return id;
        }
        crate::diag::count(crate::diag::Counter::LevelsCreated);
        let id = self.len();
        let value = leak(value);
        self.values.push(value);
        self.ids.insert(value, id);
        id
    }

    pub(crate) fn get(&self, id: u32) -> &'static T {
        match &self.base {
            Some(base) if id < self.base_len => base.get(id),
            _ => match &self.shared {
                Some(shared) => shared.get(id),
                None => self.values[(id - self.base_len) as usize],
            },
        }
    }
}

impl<T: ?Sized + 'static> Drop for Interner<T> {
    /// Free the values this table added (`intern` leaks each one): a table is
    /// dropped only when nothing uses its handles any more, as when a worker
    /// thread adopts a fresh layer (`adopt`) after dropping its kernel.
    fn drop(&mut self) {
        self.ids.clear();
        for value in self.values.drain(..) {
            // SAFETY: each value was leaked from a box by `intern`'s caller
            // and is referenced only through this table.
            drop(unsafe { Box::from_raw(value as *const T as *mut T) });
        }
    }
}

/// Run `f` with the thread's interner for `T`.
macro_rules! with_interner {
    ($table:ident, $ty:ty) => {
        thread_local! {
            static $table: std::cell::RefCell<$crate::arena::intern::Interner<$ty>> =
                std::cell::RefCell::new($crate::arena::intern::Interner::new());
        }
    };
}
pub(crate) use with_interner;

/// Borrow an interner table mutably.
pub(crate) fn update<T: ?Sized + 'static, R>(
    table: &'static std::thread::LocalKey<RefCell<Interner<T>>>,
    f: impl FnOnce(&mut Interner<T>) -> R,
) -> R {
    table.with(|table| f(&mut table.borrow_mut()))
}

/// Read a value from an interner table.
pub(crate) fn lookup<T: ?Sized + Eq + Hash + 'static>(
    table: &'static std::thread::LocalKey<RefCell<Interner<T>>>,
    id: u32,
) -> &'static T {
    table.with(|table| table.borrow().get(id))
}

/// Freeze this thread's table for sharing: it becomes the base of a new,
/// empty table on this thread, so its handles stay valid here.
pub(crate) fn freeze<T: ?Sized + Eq + Hash + 'static>(
    table: &'static std::thread::LocalKey<RefCell<Interner<T>>>,
) -> Arc<Interner<T>> {
    table.with(|table| {
        let mut table = table.borrow_mut();
        if table.shared.is_some()
            && let Some(base) = table.base.clone()
        {
            // Already a layer every thread shares.
            return base;
        }
        let mut frozen = std::mem::replace(&mut *table, Interner::new());
        frozen.layer = Some(Arc::new(SharedLayer::new(frozen.len())));
        let frozen = Arc::new(frozen);
        *table = Interner::overlay(frozen.clone());
        frozen
    })
}

/// Make this thread's table a layer over a frozen one.
pub(crate) fn adopt<T: ?Sized + Eq + Hash + 'static>(
    table: &'static std::thread::LocalKey<RefCell<Interner<T>>>,
    base: Arc<Interner<T>>,
) {
    table.with(|table| *table.borrow_mut() = Interner::overlay(base));
}

// ---------------------------------------------------------------------------
// Tables shared by every thread over a frozen base

/// The first chunk of a [`SharedLayer`] has 2^12 entries.
const LAYER_CHUNK_BITS: u32 = 12;
/// Chunks of a [`SharedLayer`], each twice the one before: room for more than
/// 2^26 entries.
const LAYER_CHUNKS: usize = 15;

/// The chunk of entry `index` of a [`SharedLayer`] and its place there.
#[inline(always)]
fn layer_place(index: usize) -> (usize, usize) {
    let at = index + (1 << LAYER_CHUNK_BITS);
    let top = at.ilog2();
    ((top - LAYER_CHUNK_BITS) as usize, at - (1 << top))
}

/// The entries every thread adds over a frozen table, so that a handle
/// one thread makes means the same to all: a value of the hash-consed
/// checker may then be shared between them. Lookups by handle take no
/// lock; adding an entry does.
pub(crate) struct SharedLayer<S> {
    base_len: u32,
    chunks: [std::sync::atomic::AtomicPtr<S>; LAYER_CHUNKS],
    inner: std::sync::Mutex<LayerInner<S>>,
}

struct LayerInner<S> {
    ids: HashMap<S, u32>,
    len: u32,
}

// SAFETY: entries are `Copy` handles written once, before their index is
// published under the lock; chunks are never freed or moved.
unsafe impl<S: Send> Send for SharedLayer<S> {}
unsafe impl<S: Send + Sync> Sync for SharedLayer<S> {}

impl<S: Copy + Eq + Hash> SharedLayer<S> {
    pub(crate) fn new(base_len: u32) -> Self {
        Self {
            base_len,
            chunks: [const { std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()) }; LAYER_CHUNKS],
            inner: std::sync::Mutex::new(LayerInner {
                // Growing to this size step by step costs more than all
                // the insertions; unused, it is not touched.
                ids: HashMap::with_capacity_and_hasher(1 << 10, Default::default()),
                len: 0,
            }),
        }
    }

    /// The handle of `probe`, adding the entry `make` builds if no thread
    /// has yet.
    pub(crate) fn intern<Q: ?Sized + Eq + Hash>(&self, probe: &Q, make: impl FnOnce() -> S) -> u32
    where
        S: std::borrow::Borrow<Q>,
    {
        self.intern_new(probe, make).0
    }

    /// [`Self::intern`], and whether this call added the entry.
    pub(crate) fn intern_new<Q: ?Sized + Eq + Hash>(
        &self,
        probe: &Q,
        make: impl FnOnce() -> S,
    ) -> (u32, bool)
    where
        S: std::borrow::Borrow<Q>,
    {
        let mut inner = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&id) = inner.ids.get(probe) {
            return (id, false);
        }
        let (chunk, place) = layer_place(inner.len as usize);
        assert!(chunk < LAYER_CHUNKS, "shared table overflow");
        let mut ptr = self.chunks[chunk].load(std::sync::atomic::Ordering::Acquire);
        if ptr.is_null() {
            let fresh: Box<[std::mem::MaybeUninit<S>]> =
                Box::new_uninit_slice(1 << (LAYER_CHUNK_BITS as usize + chunk));
            ptr = Box::leak(fresh).as_mut_ptr().cast::<S>();
            self.chunks[chunk].store(ptr, std::sync::atomic::Ordering::Release);
        }
        let value = make();
        // SAFETY: the slot is inside the chunk and no handle to it exists yet.
        unsafe { ptr.add(place).write(value) };
        let id = self.base_len + inner.len;
        inner.len += 1;
        inner.ids.insert(value, id);
        crate::diag::count(crate::diag::Counter::LevelsCreated);
        (id, true)
    }

    /// The entry of a handle this layer gave out.
    #[inline]
    pub(crate) fn get(&self, id: u32) -> S {
        let (chunk, place) = layer_place((id - self.base_len) as usize);
        let ptr = self.chunks[chunk].load(std::sync::atomic::Ordering::Acquire);
        debug_assert!(!ptr.is_null());
        // SAFETY: `id` was given out after its entry was written, and the
        // handle reached this thread through a synchronizing publication.
        unsafe { *ptr.add(place) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shared_layer_keeps_every_entry() {
        assert_eq!(layer_place(0), (0, 0));
        assert_eq!(layer_place(4095), (0, 4095));
        assert_eq!(layer_place(4096), (1, 0));
        assert_eq!(layer_place(12_287), (1, 8191));
        assert_eq!(layer_place(12_288), (2, 0));
        assert!(layer_place(1 << 26).0 < LAYER_CHUNKS);
        let layer = SharedLayer::<u64>::new(100);
        for n in 0..40_000u64 {
            assert_eq!(layer.intern_new(&(n * 7), || n * 7), (100 + n as u32, true));
        }
        for n in 0..40_000u64 {
            assert_eq!(layer.intern_new(&(n * 7), || unreachable!()), (100 + n as u32, false));
            assert_eq!(layer.get(100 + n as u32), n * 7);
        }
    }
}
