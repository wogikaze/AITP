//! The index and cache tables of a heap. Those of a worker on a large input
//! share one 2 MiB huge page: they are read at random, and in 4 KiB pages
//! they would take a quarter of the TLB that two workers have together.

use std::alloc::Layout;
use std::cell::{Cell, RefCell};
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, Mutex};

const POOL_BYTES: usize = 2 << 20;
/// Smaller tables stay out of the pool.
const POOLED_BYTES: usize = 64 << 10;

/// One huge page, handed out in parts.
struct Pool {
    base: *mut u8,
    /// The free parts: offset and size in bytes.
    free: Mutex<Vec<(usize, usize)>>,
}

// SAFETY: `base` is only used for the parts handed out, each to one table.
unsafe impl Send for Pool {}
// SAFETY: as above, and `free` is locked.
unsafe impl Sync for Pool {}

impl Pool {
    const LAYOUT: Layout = match Layout::from_size_align(POOL_BYTES, POOL_BYTES) {
        Ok(layout) => layout,
        Err(_) => unreachable!(),
    };

    fn new() -> Self {
        // SAFETY: the layout is not empty.
        let base = unsafe { std::alloc::alloc_zeroed(Self::LAYOUT) };
        if base.is_null() {
            std::alloc::handle_alloc_error(Self::LAYOUT);
        }
        #[cfg(target_os = "linux")]
        // SAFETY: the pages just allocated; this is advice only.
        unsafe {
            libc::madvise(base.cast(), POOL_BYTES, libc::MADV_HUGEPAGE);
        }
        Self { base, free: Mutex::new(vec![(0, POOL_BYTES)]) }
    }

    /// The offset of `bytes` from the smallest free part that has them.
    fn take(&self, bytes: usize) -> Option<usize> {
        let mut free = self.free.lock().expect("table pool");
        let (at, _) = free
            .iter()
            .enumerate()
            .filter(|(_, part)| part.1 >= bytes)
            .min_by_key(|(_, part)| part.1)?;
        let (offset, size) = free[at];
        if size == bytes {
            free.swap_remove(at);
        } else {
            free[at] = (offset + bytes, size - bytes);
        }
        Some(offset)
    }

    /// Take back what [`Self::take`] gave, joined with its free neighbours.
    fn give(&self, mut offset: usize, mut bytes: usize) {
        let mut free = self.free.lock().expect("table pool");
        free.retain(|&(start, size)| {
            if start + size == offset {
                offset = start;
                bytes += size;
                false
            } else if offset + bytes == start {
                bytes += size;
                false
            } else {
                true
            }
        });
        free.push((offset, bytes));
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        // SAFETY: allocated in `new` with this layout.
        unsafe { std::alloc::dealloc(self.base, Self::LAYOUT) };
    }
}

thread_local! {
    static POOLED: Cell<bool> = const { Cell::new(false) };
    static POOL: RefCell<Option<Arc<Pool>>> = const { RefCell::new(None) };
}

/// Let the tables this thread makes from now on share a huge page.
pub(super) fn use_pool() {
    POOLED.set(true);
}

/// A slice of zeros that a heap writes to: a `Vec` or a part of a [`Pool`].
pub(super) struct Table<T: Copy> {
    ptr: *mut T,
    len: usize,
    pool: Option<Arc<Pool>>,
}

// SAFETY: it owns its entries, wherever they are.
unsafe impl<T: Copy + Send> Send for Table<T> {}
// SAFETY: as above.
unsafe impl<T: Copy + Sync> Sync for Table<T> {}

impl<T: Copy> Default for Table<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}

impl<T: Copy> From<Vec<T>> for Table<T> {
    fn from(entries: Vec<T>) -> Self {
        let entries = std::mem::ManuallyDrop::new(entries.into_boxed_slice());
        Self { ptr: entries.as_ptr().cast_mut(), len: entries.len(), pool: None }
    }
}

impl<T: Copy + Default> Table<T> {
    /// `n` zeros, written rather than allocated zeroed. Reading zeroed
    /// (untouched) memory maps the shared zero page, and the first write
    /// after it then copies the page and flushes every worker's TLB; writing
    /// the zeros first faults each page in once, without either.
    pub(super) fn zeroed(n: usize) -> Self {
        let bytes = n * size_of::<T>();
        if (POOLED_BYTES..=POOL_BYTES).contains(&bytes) && POOLED.get() {
            const { assert!(align_of::<T>() <= 64) };
            let pool = POOL.with_borrow_mut(|pool| pool.get_or_insert_with(|| Arc::new(Pool::new())).clone());
            if let Some(offset) = pool.take(bytes.next_multiple_of(64)) {
                // SAFETY: `n` entries fit the part, which is this table's.
                let ptr = unsafe {
                    let ptr = pool.base.add(offset).cast::<T>();
                    std::slice::from_raw_parts_mut(ptr.cast::<std::mem::MaybeUninit<T>>(), n)
                        .fill(std::mem::MaybeUninit::new(T::default()));
                    ptr
                };
                return Self { ptr, len: n, pool: Some(pool) };
            }
        }
        let mut entries = vec![T::default(); n];
        // Small tables (<= 64 KiB) stay lazily faulted so tiny inputs do not pay
        // page faults and RSS for untouched slots; large multi-worker tables are
        // pre-faulted once per page to avoid cross-core TLB shootdowns on CoW.
        if bytes > 64 * 1024 {
            for entry in entries.iter_mut().step_by((4096 / size_of::<T>()).max(1)) {
                // SAFETY: a valid reference.
                unsafe { std::ptr::write_volatile(entry, T::default()) };
            }
        }
        entries.into()
    }
}

impl<T: Copy> Drop for Table<T> {
    fn drop(&mut self) {
        match &self.pool {
            Some(pool) => {
                let offset = self.ptr as usize - pool.base as usize;
                pool.give(offset, (self.len * size_of::<T>()).next_multiple_of(64));
            }
            // SAFETY: from the boxed slice in `from`.
            None => drop(unsafe {
                Box::from_raw(std::ptr::slice_from_raw_parts_mut(self.ptr, self.len))
            }),
        }
    }
}

impl<T: Copy> Deref for Table<T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        // SAFETY: `len` initialized entries of this table.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl<T: Copy> DerefMut for Table<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as in `deref`, borrowed mutably.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pooled_tables_are_disjoint_zeroed_and_given_back() {
        assert!(Table::<u32>::zeroed(1 << 17).pool.is_none());
        use_pool();
        let mut a = Table::<u32>::zeroed(1 << 17);
        let mut b = Table::<(u64, u32)>::zeroed(1 << 13);
        assert!(a.pool.is_some() && b.pool.is_some());
        a.fill(u32::MAX);
        assert!(b.iter().all(|&e| e == (0, 0)));
        b.fill((7, 7));
        assert!(a.iter().all(|&e| e == u32::MAX));
        // What does not fit the rest is allocated on its own.
        let c = Table::<u32>::zeroed(1 << 19);
        assert!(c.pool.is_none() && c.iter().all(|&e| e == 0));
        let at = a.as_ptr();
        drop(a);
        let a = Table::<u32>::zeroed(1 << 17);
        assert_eq!(a.as_ptr(), at);
        assert!(a.iter().all(|&e| e == 0));
        drop((a, b));
        // Everything is one part again.
        let whole = Table::<u32>::zeroed(1 << 19);
        assert!(whole.pool.is_some() && whole.iter().all(|&e| e == 0));
    }
}
