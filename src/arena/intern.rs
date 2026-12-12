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
        }
    }

    fn overlay(base: Arc<StrInterner>) -> Self {
        Self {
            base_len: base.len(),
            base: Some(base),
            shards: Box::new(std::array::from_fn(|_| HashMap::default())),
            values: Vec::new(),
            chunks: Vec::new(),
            cur: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> u32 {
        self.base_len + self.values.len() as u32
    }

    pub(crate) fn is_fresh(&self) -> bool {
        self.base.is_none() && self.values.is_empty()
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
            _ => self.values[(id - self.base_len) as usize],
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
        let frozen = Arc::new(std::mem::replace(&mut *table, StrInterner::new()));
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
}

impl<T: ?Sized + Eq + Hash + 'static> Interner<T> {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            base_len: 0,
            ids: HashMap::default(),
            values: Vec::new(),
        }
    }

    fn overlay(base: Arc<Interner<T>>) -> Self {
        Self {
            base_len: base.len(),
            base: Some(base),
            ids: HashMap::default(),
            values: Vec::new(),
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
            _ => self.values[(id - self.base_len) as usize],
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
        let frozen = Arc::new(std::mem::replace(&mut *table, Interner::new()));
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
