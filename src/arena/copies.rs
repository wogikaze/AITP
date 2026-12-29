//! Where `kernel::fk` keeps which rows of a base are copies of which.
//!
//! Two rows are copies of each other if they differ only in which variables
//! they read: the same shape, and the variables in the same order. Under the
//! same values such rows mean the same, so a checker that knows of one need
//! not look at the other. Here is only the memory: a word for each row, and
//! a table that finds a row by what it is made of. Both forget, the words
//! when their rows are dropped from memory, the table whenever two rows
//! want one place; what the words say is decided by the checker.

use std::sync::atomic::{AtomicU32, AtomicU64};

/// A row's word says what the row is.
pub(crate) const DONE: u32 = 1 << 31;
/// The row is a copy: the rest of the word is the first one.
pub(crate) const COPY: u32 = 1 << 30;
/// The first copy, or in a row that is none a link to a row made of it.
pub(crate) const REST: u32 = COPY - 1;

/// Places in the table, as a power of two.
const TABLE_BITS: u32 = 20;

pub(crate) struct CopySlab {
    words: *mut AtomicU32,
    /// Rows that have a word: those with raw identifiers `1..=rows`.
    rows: u32,
    /// Rows up to this one stay in memory for good.
    kept: u32,
    table: *mut AtomicU64,
}

// SAFETY: the mappings are the slab's own, and all that is in them is atomic.
unsafe impl Send for CopySlab {}
unsafe impl Sync for CopySlab {}

fn reserve(bytes: usize) -> *mut u8 {
    #[cfg(target_os = "linux")]
    // SAFETY: an anonymous private mapping.
    unsafe {
        let p = libc::mmap(
            std::ptr::null_mut(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
            -1,
            0,
        );
        assert!(p != libc::MAP_FAILED, "no address space for the rows' copies");
        p.cast()
    }
    #[cfg(not(target_os = "linux"))]
    // SAFETY: a non-zero size and a valid alignment.
    unsafe {
        let p = std::alloc::alloc_zeroed(std::alloc::Layout::from_size_align(bytes, 4096).unwrap());
        assert!(!p.is_null());
        p
    }
}

impl CopySlab {
    /// For rows `1..=rows`, of which those up to `kept` are never dropped.
    pub(crate) fn new(rows: usize, kept: usize) -> Self {
        debug_assert!(rows > 0 && rows < COPY as usize);
        Self {
            words: reserve(rows * 4).cast(),
            rows: rows as u32,
            kept: kept.min(rows) as u32,
            table: reserve(8 << TABLE_BITS).cast(),
        }
    }

    #[inline(always)]
    pub(crate) fn rows(&self) -> u32 {
        self.rows
    }

    #[inline(always)]
    pub(crate) fn kept(&self) -> u32 {
        self.kept
    }

    /// The words: that of row `r` is at `r - 1`.
    #[inline(always)]
    pub(crate) fn words(&self) -> *const AtomicU32 {
        self.words
    }

    /// The place in the table for a hash.
    #[inline(always)]
    pub(crate) fn place(&self, hash: u64) -> &AtomicU64 {
        // SAFETY: inside the table.
        unsafe { &*self.table.add((hash >> (64 - TABLE_BITS)) as usize) }
    }

    /// Forget what is known of the rows at indices `start..end`: their
    /// words read as zero again.
    pub(crate) fn evict(&self, start: usize, end: usize) {
        let end = end.min(self.rows as usize);
        if start >= end {
            return;
        }
        let lo = (start * 4).next_multiple_of(4096);
        let hi = (end * 4) & !4095;
        #[cfg(target_os = "linux")]
        if hi > lo {
            // SAFETY: whole pages of the words' mapping.
            unsafe {
                libc::madvise(self.words.cast::<u8>().add(lo).cast(), hi - lo, libc::MADV_DONTNEED);
            }
        }
        #[cfg(not(target_os = "linux"))]
        for i in lo / 4..hi / 4 {
            // SAFETY: inside the words.
            unsafe { (*self.words.add(i)).store(0, std::sync::atomic::Ordering::Relaxed) };
        }
    }
}

impl Drop for CopySlab {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        // SAFETY: the mappings made in `new`.
        unsafe {
            libc::munmap(self.words.cast(), self.rows as usize * 4);
            libc::munmap(self.table.cast(), 8 << TABLE_BITS);
        }
        #[cfg(not(target_os = "linux"))]
        // SAFETY: allocated in `new` with these layouts.
        unsafe {
            std::alloc::dealloc(
                self.words.cast(),
                std::alloc::Layout::from_size_align(self.rows as usize * 4, 4096).unwrap(),
            );
            std::alloc::dealloc(
                self.table.cast(),
                std::alloc::Layout::from_size_align(8 << TABLE_BITS, 4096).unwrap(),
            );
        }
    }
}
