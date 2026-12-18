use super::expr::{Expr, ExprId, Node};
use super::packed::{WideStore, pack, unpack};
use std::{
    cell::RefCell,
    sync::atomic::{AtomicU16, Ordering},
};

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
    fn close(fd: i32) -> i32;
    fn madvise(addr: *mut std::ffi::c_void, length: usize, advice: i32) -> i32;
}

/// A single large anonymous `mmap` slab advised with `MADV_HUGEPAGE` so multi-GB
/// base arenas fault in 2 MiB Transparent Huge Pages instead of 400K+ 4 KiB pages.
struct BulkSlab {
    ptr: *mut u8,
    bytes: usize,
}

unsafe impl Send for BulkSlab {}
unsafe impl Sync for BulkSlab {}

impl BulkSlab {
    #[cfg(target_os = "linux")]
    fn alloc(bytes: usize) -> Option<Self> {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_PRIVATE: i32 = 2;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MADV_HUGEPAGE: i32 = 14;
        if bytes < (4 << 20) {
            return None;
        }
        // Round up to 2 MiB multiple for clean THP backing.
        let aligned_bytes = (bytes + (2 << 20) - 1) & !((2 << 20) - 1);
        if file_slabs()
            && let Some(slab) = file_slab(aligned_bytes)
        {
            return Some(slab);
        }
        let ptr = unsafe {
            mmap(
                std::ptr::null_mut(),
                aligned_bytes,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr.is_null() || ptr as isize == -1 {
            return None;
        }
        unsafe {
            let _ = madvise(ptr, aligned_bytes, MADV_HUGEPAGE);
        }
        Some(Self {
            ptr: ptr as *mut u8,
            bytes: aligned_bytes,
        })
    }

    #[cfg(not(target_os = "linux"))]
    fn alloc(_bytes: usize) -> Option<Self> {
        None
    }
}

/// A slab in a shared mapping of an unnamed temporary file. A background
/// thread drops its pages from the resident set every few milliseconds
/// (`MADV_DONTNEED`); they stay in the page cache, and the next access maps
/// them again. A shared file mapping loses no data this way: the pages are
/// the file's. Only nodes in use stay resident, as kefir keeps its nodes.
#[cfg(target_os = "linux")]
fn file_slab(bytes: usize) -> Option<BulkSlab> {
    use std::os::fd::IntoRawFd;
    use std::os::unix::fs::OpenOptionsExt;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 1;
    const O_TMPFILE: i32 = 0o20000000 | 0o200000;
    let open = |dir: &std::path::Path| {
        std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(O_TMPFILE)
            .open(dir)
            .ok()
    };
    let file = open(&std::env::temp_dir()).or_else(|| open(std::path::Path::new(".")))?;
    file.set_len(bytes as u64).ok()?;
    let fd = file.into_raw_fd();
    let ptr = unsafe { mmap(std::ptr::null_mut(), bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0) };
    // The mapping keeps the file alive.
    unsafe { close(fd) };
    if ptr.is_null() || ptr as isize == -1 {
        return None;
    }
    FILE_SLABS.lock().unwrap().push((ptr as usize, bytes));
    static START: std::sync::Once = std::sync::Once::new();
    START.call_once(|| {
        let ms = std::env::var("AITP_FILE_SLAB_MS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(20);
        std::thread::spawn(move || {
            loop {
                std::thread::sleep(std::time::Duration::from_millis(ms));
                // The lock keeps a slab mapped while it is advised.
                let slabs = FILE_SLABS.lock().unwrap();
                for &(p, n) in slabs.iter() {
                    const MADV_DONTNEED: i32 = 4;
                    unsafe { madvise(p as *mut std::ffi::c_void, n, MADV_DONTNEED) };
                }
            }
        });
    });
    Some(BulkSlab {
        ptr: ptr as *mut u8,
        bytes,
    })
}

/// The mapped file slabs: address and length.
#[cfg(target_os = "linux")]
static FILE_SLABS: std::sync::Mutex<Vec<(usize, usize)>> = std::sync::Mutex::new(Vec::new());

/// Whether large slabs are file-backed (`AITP_FILE_SLAB=1`). Off by
/// default: while the workers' heaps dominate the peak, the page faults
/// cost more time than the released pages save.
#[cfg(target_os = "linux")]
fn file_slabs() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("AITP_FILE_SLAB").is_ok_and(|v| v == "1"))
}

impl Drop for BulkSlab {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        FILE_SLABS
            .lock()
            .unwrap()
            .retain(|&(p, _)| p != self.ptr as usize);
        #[cfg(target_os = "linux")]
        unsafe {
            let _ = munmap(self.ptr as *mut std::ffi::c_void, self.bytes);
        }
    }
}

/// A temporary node table laid out like `Arena::nodes` (chunks of `CHUNK`
/// nodes behind a pointer table), so a loader can fill it through an
/// [`ArenaNodeWriter`] before deciding which nodes the real arena keeps.
pub(crate) struct TempNodeSlab {
    _slab: Option<BulkSlab>,
    _vec: Vec<u64>,
    ptrs: Vec<*const u64>,
    wide: Box<WideStore>,
    len: usize,
}

// SAFETY: the backing buffer never moves while the slab is alive; writers
// target disjoint indices and reads happen after all writes are joined.
unsafe impl Send for TempNodeSlab {}
unsafe impl Sync for TempNodeSlab {}

impl TempNodeSlab {
    pub(crate) fn new(len: usize) -> Self {
        let chunks = len.div_ceil(CHUNK).max(1);
        let bytes = chunks * CHUNK * std::mem::size_of::<u64>();
        let (slab, vec, base) = match BulkSlab::alloc(bytes) {
            Some(slab) => {
                let base = slab.ptr as *const u64;
                (Some(slab), Vec::new(), base)
            }
            None => {
                let vec: Vec<u64> = Vec::with_capacity(chunks * CHUNK);
                let base = vec.as_ptr();
                (None, vec, base)
            }
        };
        let ptrs = (0..chunks).map(|c| unsafe { base.add(c * CHUNK) }).collect();
        Self {
            _slab: slab,
            _vec: vec,
            ptrs,
            wide: Box::default(),
            len,
        }
    }

    /// A writer over all `len` slots.
    pub(crate) fn writer(&self) -> ArenaNodeWriter {
        ArenaNodeWriter {
            ptrs: self.ptrs.as_ptr(),
            total_cap: self.len,
            wide: &*self.wide,
        }
    }

    /// The node at `index`.
    ///
    /// # Safety
    /// Every slot must have been written, and no write may be in progress.
    #[inline(always)]
    pub(crate) unsafe fn get(&self, index: usize) -> Node {
        debug_assert!(index < self.len);
        let word =
            unsafe { (*self.ptrs.get_unchecked(index >> CHUNK_BITS)).add(index & (CHUNK - 1)).read() };
        unpack(word, &self.wide)
    }
}

/// A growable array stored in fixed-size chunks: growing never copies, so a
/// table of hundreds of millions of entries needs no transient second copy,
/// and truncating gives whole chunks back.
struct Chunked<T> {
    chunks: Vec<Vec<T>>,
    /// Optional single-VMA THP-backed bulk slabs for initial parallel loads.
    bulk_slabs: Vec<BulkSlab>,
    /// Number of leading chunk slots backed by `bulk_slabs` (immutable until drop).
    bulk_chunks: usize,
    /// Flat L1-friendly base pointers for every allocated chunk (never reallocate).
    ptrs: Vec<*const T>,
    len: usize,
}

// SAFETY: `ptrs` holds pointers into `chunks`/`bulk_slabs` whose buffers never reallocate.
unsafe impl<T: Send> Send for Chunked<T> {}
unsafe impl<T: Sync> Sync for Chunked<T> {}

const CHUNK_BITS: u32 = 18;
const CHUNK: usize = 1 << CHUNK_BITS;

impl<T> Default for Chunked<T> {
    fn default() -> Self {
        Self {
            chunks: Vec::new(),
            bulk_slabs: Vec::new(),
            bulk_chunks: 0,
            ptrs: Vec::new(),
            len: 0,
        }
    }
}

impl<T> Chunked<T> {
    #[inline(always)]
    fn get(&self, index: usize) -> &T {
        debug_assert!(index < self.len);
        unsafe {
            let chunk = *self.ptrs.get_unchecked(index >> CHUNK_BITS);
            &*chunk.add(index & (CHUNK - 1))
        }
    }

    #[cold]
    fn alloc_chunk(&mut self) {
        let chunk = Vec::with_capacity(CHUNK);
        let ptr = chunk.as_ptr();
        self.chunks.push(chunk);
        self.ptrs.push(ptr);
    }

    #[inline(always)]
    fn push(&mut self, value: T) {
        let off = self.len & (CHUNK - 1);
        let chunk_idx = self.len >> CHUNK_BITS;
        if off == 0 && chunk_idx == self.ptrs.len() {
            self.alloc_chunk();
        }
        unsafe {
            let dst = (*self.ptrs.get_unchecked(chunk_idx) as *mut T).add(off);
            dst.write(value);
            if chunk_idx >= self.bulk_chunks {
                self.chunks
                    .get_unchecked_mut(chunk_idx - self.bulk_chunks)
                    .set_len(off + 1);
            }
        }
        self.len += 1;
    }

    fn pop(&mut self) -> Option<T> {
        let new_len = self.len.checked_sub(1)?;
        let chunk_idx = new_len >> CHUNK_BITS;
        let value = if chunk_idx >= self.bulk_chunks {
            self.chunks[chunk_idx - self.bulk_chunks].pop()?
        } else {
            unsafe {
                let ptr = (*self.ptrs.get_unchecked(chunk_idx) as *const T)
                    .add(new_len & (CHUNK - 1));
                ptr.read()
            }
        };
        self.len = new_len;
        Some(value)
    }

    /// Truncate to `new_len` in O(1) (only adjusting the last surviving chunk
    /// and dropping trailing chunks).
    fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        let full_chunks = new_len >> CHUNK_BITS;
        let rem = new_len & (CHUNK - 1);
        let keep_chunks = if rem == 0 {
            full_chunks
        } else {
            full_chunks + 1
        };
        if keep_chunks >= self.bulk_chunks {
            let keep_vec = keep_chunks - self.bulk_chunks;
            self.chunks.truncate(keep_vec);
            self.ptrs.truncate(keep_chunks);
            if rem != 0 && full_chunks >= self.bulk_chunks {
                self.chunks[full_chunks - self.bulk_chunks].truncate(rem);
            }
        } else {
            self.chunks.clear();
            self.ptrs.truncate(self.bulk_chunks);
        }
        self.len = new_len;
    }

    /// Give back the chunks past the end.
    fn shrink(&mut self) {
        let keep = self.len.div_ceil(CHUNK).max(self.bulk_chunks);
        self.chunks.truncate(keep - self.bulk_chunks);
        self.ptrs.truncate(keep);
    }

    /// Ensure capacity for `self.len + add` elements without advancing `len`.
    /// When empty and `add` is large, allocates a single THP-advised `mmap` VMA
    /// so parallel initialization incurs ~500x fewer page faults.
    fn prepare_extend(&mut self, add: usize) {
        let needed_chunks = (self.len + add).div_ceil(CHUNK);
        if needed_chunks <= self.ptrs.len() {
            return;
        }
        let add_chunks = needed_chunks - self.ptrs.len();
        if self.chunks.is_empty() && add_chunks >= 4 {
            let total_bytes = add_chunks * CHUNK * std::mem::size_of::<T>();
            if let Some(slab) = BulkSlab::alloc(total_bytes) {
                let base = slab.ptr as *const T;
                self.ptrs.reserve(add_chunks);
                for c in 0..add_chunks {
                    self.ptrs.push(unsafe { base.add(c * CHUNK) });
                }
                self.bulk_chunks = needed_chunks;
                self.bulk_slabs.push(slab);
                return;
            }
        }
        while self.ptrs.len() < needed_chunks {
            self.alloc_chunk();
        }
    }

    /// Commit `add` elements previously initialized via raw chunk pointers.
    unsafe fn commit_extend(&mut self, add: usize) {
        let new_len = self.len + add;
        let full_chunks = new_len >> CHUNK_BITS;
        let rem = new_len & (CHUNK - 1);
        let start_chunk = (self.len >> CHUNK_BITS).max(self.bulk_chunks);
        for c in start_chunk..full_chunks {
            unsafe {
                self.chunks[c - self.bulk_chunks].set_len(CHUNK);
            }
        }
        if rem != 0 && full_chunks >= self.bulk_chunks {
            unsafe {
                self.chunks[full_chunks - self.bulk_chunks].set_len(rem);
            }
        }
        self.len = new_len;
    }
}

/// Thread-safe handle for parallel disjoint writes into `Arena`'s chunked node
/// slabs. Callers MUST guarantee that concurrent writes target disjoint indices.
#[derive(Clone, Copy)]
pub(crate) struct ArenaNodeWriter {
    ptrs: *const *const u64,
    total_cap: usize,
    wide: *const WideStore,
}

// SAFETY: `ptrs` points to chunk base pointers whose backing `Vec<Node>` buffers
// do not reallocate while the writer is alive, and callers write disjoint ranges.
unsafe impl Send for ArenaNodeWriter {}
unsafe impl Sync for ArenaNodeWriter {}

impl ArenaNodeWriter {
    /// Overwrite a single initialized node at `index`.
    #[inline(always)]
    pub(crate) unsafe fn write_one(&self, index: usize, node: Node) {
        debug_assert!(index < self.total_cap);
        let word = pack(node).unwrap_or_else(|| unsafe { (*self.wide).push(node, index) });
        unsafe {
            let chunk = *self.ptrs.add(index >> CHUNK_BITS) as *mut u64;
            chunk.add(index & (CHUNK - 1)).write(word);
        }
    }

    /// Create a sequential cursor writing consecutive indices starting at `start`.
    /// Caches the current chunk pointer so each write is a single store + increment.
    #[inline]
    pub(crate) fn seq_cursor(&self, start: usize, end: usize) -> ArenaSeqCursor {
        debug_assert!(end <= self.total_cap && start <= end);
        // `push_pair` relies on every ID below `end` fitting a packed child.
        assert!(end < 1 << 31, "too many expressions");
        let (cur, chunk_end) = if start < end {
            let chunk_idx = start >> CHUNK_BITS;
            let off = start & (CHUNK - 1);
            let base = unsafe { *self.ptrs.add(chunk_idx) as *mut u64 };
            unsafe { (base.add(off), base.add(CHUNK)) }
        } else {
            (std::ptr::null_mut(), std::ptr::null_mut())
        };
        ArenaSeqCursor {
            ptrs: self.ptrs,
            wide: self.wide,
            cur,
            chunk_end,
            index: start,
            end,
        }
    }
}

/// Fast sequential cursor over a disjoint `[start..end)` range of `Arena::nodes`.
pub(crate) struct ArenaSeqCursor {
    ptrs: *const *const u64,
    wide: *const WideStore,
    cur: *mut u64,
    chunk_end: *mut u64,
    index: usize,
    end: usize,
}

impl ArenaSeqCursor {
    #[inline(always)]
    pub(crate) fn index(&self) -> usize {
        self.index
    }

    #[inline(always)]
    pub(crate) fn end(&self) -> usize {
        self.end
    }

    #[cold]
    fn advance_chunk(&mut self) {
        let chunk_idx = self.index >> CHUNK_BITS;
        let base = unsafe { *self.ptrs.add(chunk_idx) as *mut u64 };
        self.cur = base;
        self.chunk_end = unsafe { base.add(CHUNK) };
    }

    /// Write the application (`tag` 0), lambda (1) or Pi (2) with children
    /// `a` and `b`, both IDs below the current index, and advance by 1.
    #[inline(always)]
    pub(crate) unsafe fn push_pair(&mut self, tag: u64, a: ExprId, b: ExprId) {
        debug_assert!(self.index < self.end);
        debug_assert!(a.index() < self.index && b.index() < self.index);
        if self.cur == self.chunk_end {
            self.advance_chunk();
        }
        unsafe {
            self.cur.write(super::packed::pair_unchecked(tag, a, b));
            self.cur = self.cur.add(1);
        }
        self.index += 1;
    }

    /// Write `node` at the current sequential `index` and advance by 1.
    #[inline(always)]
    pub(crate) unsafe fn push(&mut self, node: Node) {
        debug_assert!(self.index < self.end);
        if self.cur == self.chunk_end {
            self.advance_chunk();
        }
        let word = pack(node).unwrap_or_else(|| unsafe { (*self.wide).push(node, self.index) });
        unsafe {
            self.cur.write(word);
            self.cur = self.cur.add(1);
        }
        self.index += 1;
    }
}

/// Zero-initialized chunked `AtomicU32` table for per-node metadata.
///
/// Chunks are allocated via `vec![0u16; CHUNK]` (which uses `alloc_zeroed` /
/// OS demand-zeroed pages on large slabs), so unindexed export loading never
/// even faults in metadata pages; worker threads compute and memoize entries
/// lazily on first read via lock-free relaxed atomics.
struct ChunkedMeta {
    chunks: Vec<Vec<u16>>,
    bulk_slabs: Vec<BulkSlab>,
    bulk_chunks: usize,
    /// Flat L1-friendly base pointers to each chunk's `AtomicU16` array.
    ptrs: Vec<*const AtomicU16>,
    len: usize,
}

// SAFETY: `ptrs` holds pointers into `chunks`/`bulk_slabs` whose buffers never
// reallocate, and `AtomicU16` has the exact same size and alignment as `u16`.
unsafe impl Send for ChunkedMeta {}
unsafe impl Sync for ChunkedMeta {}

impl Default for ChunkedMeta {
    fn default() -> Self {
        Self {
            chunks: Vec::new(),
            bulk_slabs: Vec::new(),
            bulk_chunks: 0,
            ptrs: Vec::new(),
            len: 0,
        }
    }
}

impl ChunkedMeta {
    #[cold]
    fn alloc_chunk(&mut self) {
        let chunk = vec![0u16; CHUNK];
        let ptr = chunk.as_ptr() as *const AtomicU16;
        self.chunks.push(chunk);
        self.ptrs.push(ptr);
    }

    #[inline(always)]
    fn slot(&self, index: usize) -> &AtomicU16 {
        debug_assert!(index < self.len);
        unsafe {
            let chunk = *self.ptrs.get_unchecked(index >> CHUNK_BITS);
            &*chunk.add(index & (CHUNK - 1))
        }
    }

    #[inline(always)]
    fn push_uncomputed(&mut self) {
        let off = self.len & (CHUNK - 1);
        let chunk_idx = self.len >> CHUNK_BITS;
        if off == 0 && chunk_idx == self.ptrs.len() {
            self.alloc_chunk();
        }
        self.len += 1;
    }

    #[inline(always)]
    fn push_ready(&mut self, value: u16) {
        let off = self.len & (CHUNK - 1);
        let chunk_idx = self.len >> CHUNK_BITS;
        if off == 0 && chunk_idx == self.ptrs.len() {
            self.alloc_chunk();
        }
        unsafe {
            let chunk = *self.ptrs.get_unchecked(chunk_idx);
            (*chunk.add(off)).store(value, Ordering::Relaxed);
        }
        self.len += 1;
    }

    fn pop(&mut self) {
        if let Some(new_len) = self.len.checked_sub(1) {
            self.slot(new_len).store(0, Ordering::Relaxed);
            self.len = new_len;
        }
    }

    fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        let full_chunks = new_len >> CHUNK_BITS;
        let rem = new_len & (CHUNK - 1);
        let keep_chunks = if rem == 0 {
            full_chunks
        } else {
            full_chunks + 1
        };
        if rem != 0 && full_chunks < self.ptrs.len() {
            let end_in_chunk = if (self.len >> CHUNK_BITS) == full_chunks {
                self.len & (CHUNK - 1)
            } else {
                CHUNK
            };
            unsafe {
                let ptr = *self.ptrs.get_unchecked(full_chunks);
                for i in rem..end_in_chunk {
                    (*ptr.add(i)).store(0, Ordering::Relaxed);
                }
            }
        }
        if keep_chunks >= self.bulk_chunks {
            self.chunks.truncate(keep_chunks - self.bulk_chunks);
            self.ptrs.truncate(keep_chunks);
        } else {
            self.chunks.clear();
            self.ptrs.truncate(self.bulk_chunks);
        }
        self.len = new_len;
    }

    fn shrink(&mut self) {
        let keep = self.len.div_ceil(CHUNK).max(self.bulk_chunks);
        self.chunks.truncate(keep - self.bulk_chunks);
        self.ptrs.truncate(keep);
    }

    fn extend_uncomputed(&mut self, add: usize) {
        let new_len = self.len + add;
        let needed_chunks = new_len.div_ceil(CHUNK);
        if needed_chunks > self.ptrs.len() {
            let add_chunks = needed_chunks - self.ptrs.len();
            if self.chunks.is_empty() && add_chunks >= 4 {
                // Anonymous `mmap` pages are kernel-zeroed on demand (0 faults during load!).
                let total_bytes = add_chunks * CHUNK * std::mem::size_of::<u16>();
                if let Some(slab) = BulkSlab::alloc(total_bytes) {
                    let base = slab.ptr as *const AtomicU16;
                    self.ptrs.reserve(add_chunks);
                    for c in 0..add_chunks {
                        self.ptrs.push(unsafe { base.add(c * CHUNK) });
                    }
                    self.bulk_chunks = needed_chunks;
                    self.bulk_slabs.push(slab);
                    self.len = new_len;
                    return;
                }
            }
            while self.ptrs.len() < needed_chunks {
                self.alloc_chunk();
            }
        }
        self.len = new_len;
    }
}

/// How many of the first `len` elements of a chunked array lie contiguously
/// from its first chunk (whole chunks, as one bulk slab lays them out).
fn contiguous_prefix<T>(ptrs: &[*const T], len: usize) -> usize {
    let Some(&first) = ptrs.first() else {
        return 0;
    };
    let mut chunks = 1;
    while chunks < ptrs.len() && ptrs[chunks] == first.wrapping_add(chunks * CHUNK) {
        chunks += 1;
    }
    (chunks * CHUNK).min(len)
}

/// Hash-consed expression nodes with per-node metadata (SoA: 8B packed word +
/// 2B `AtomicU16` metadata array, computed lazily on unindexed base arenas).
pub struct Arena {
    /// A frozen arena shared with other threads, holding the IDs below
    /// `base_len`; this one only holds newer nodes. Interning looks in the
    /// base first, so equal terms still get equal IDs.
    base: Option<std::sync::Arc<Arena>>,
    /// Cached pointer to `base.nodes.ptrs.as_ptr()` for 1-load base lookups.
    base_ptrs: *const *const u64,
    /// The base's nodes too large for a word.
    base_wide: *const WideStore,
    /// Cached pointer to `base.metas.ptrs.as_ptr()` for 1-load base meta lookups.
    base_meta_ptrs: *const *const AtomicU16,
    base_len: usize,
    /// The base's first `base_flat_len` nodes and metadata words, when they
    /// lie contiguously (one bulk slab): read with one add, no chunk table.
    base_flat: *const u64,
    base_meta_flat: *const AtomicU16,
    base_flat_len: usize,
    /// Expression nodes (8 bytes each, packed) for base arenas (`base.is_none()`).
    nodes: Chunked<u64>,
    /// Nodes of `nodes` too large for a word ([`super::packed`]).
    wide: Box<WideStore>,
    /// Packed per-node metadata (2 bytes each, bit 15 = `META_READY_BIT`).
    metas: ChunkedMeta,
    /// Compact grow-on-demand local node/meta storage for worker overlays
    /// (`base.is_some()`), avoiding 6 MiB chunk allocation on first push.
    overlay_nodes: Vec<Node>,
    overlay_metas: Vec<u16>,
    /// Open-addressing table (linear probing) of node IDs by hash, each with
    /// 32 bits of its hash so that most mismatches need not load the node
    /// (`slot`; 0 is empty). Nodes are only removed newest first, which
    /// undoes their insertions exactly, so removal just clears the slot.
    slots: Vec<u64>,
    /// The table never shrinks below this (`reserve`).
    reserved: usize,
    /// When true on a base arena, `intern` appends without hash-consing or
    /// eager metadata computation (used when loading large already-hash-consed
    /// exports whose base index would be dropped before parallel checking anyway).
    unindexed: bool,
    /// Start index in `nodes` for a temporary hash-consing window enabled over
    /// an otherwise unindexed base arena (e.g. during inline nested inductive
    /// checking).
    temp_start: usize,
}

// SAFETY: `base_ptrs`/`base_meta_ptrs` only point into the immutable `Arc<Arena>`
// stored in `base`.
unsafe impl Send for Arena {}
unsafe impl Sync for Arena {}

impl Default for Arena {
    fn default() -> Self {
        Self {
            base: None,
            base_ptrs: std::ptr::null(),
            base_wide: std::ptr::null(),
            base_meta_ptrs: std::ptr::null(),
            base_len: 0,
            base_flat: std::ptr::null(),
            base_meta_flat: std::ptr::null(),
            base_flat_len: 0,
            nodes: Chunked::default(),
            wide: Box::default(),
            metas: ChunkedMeta::default(),
            overlay_nodes: Vec::new(),
            overlay_metas: Vec::new(),
            slots: Vec::new(),
            reserved: 0,
            unindexed: false,
            temp_start: 0,
        }
    }
}

/// Packed per-node metadata in 2 bytes (`AtomicU16`):
/// - bits `0..12`:
///   - if bit `12` (`META_OVERFLOW_BIT`) is 0: exact loose-bvar bitmask for indices `0..12`
///   - if bit `12` (`META_OVERFLOW_BIT`) is 1:
///     - bits `0..5`: conservative lower bound on minimum loose bvar (`0..=31`)
///     - bits `5..12`: `min(highest_bvar + 1, BVAR_SAT)` (exact up to 125)
/// - bit `12`: `META_OVERFLOW_BIT` (1 if any loose bvar `>= 12` was introduced before closing)
/// - bit `13`: `HAS_LOCAL_BIT` (1 if any `Node::Local` occurs)
/// - bit `14`: `UNIV_PARAM_BIT` (1 if any `Level::Param` occurs)
/// - bit `15`: `META_READY_BIT` (1 once computed; 0 = uncomputed on lazy base)
pub(crate) const BVAR_MASK_BITS: usize = 12;
const PAYLOAD_MASK: u16 = (1u16 << BVAR_MASK_BITS) - 1;
pub(crate) const META_OVERFLOW_BIT: u16 = 1u16 << BVAR_MASK_BITS;
const BVAR_MASK_ALL: u16 = (1u16 << (BVAR_MASK_BITS + 1)) - 1;
pub(crate) const BVAR_MASK_OVERFLOW: u32 = 1u32 << BVAR_MASK_BITS;
pub(crate) const META_OVERFLOW_MIN_MASK: u16 = 0x1F;
const OVERFLOW_BV_SHIFT: u32 = 5;
const OVERFLOW_BV_MASK: u16 = 0x7F;
const BVAR_SAT: u16 = OVERFLOW_BV_MASK;
const HAS_LOCAL_BIT: u16 = 1u16 << 13;
pub(crate) const UNIV_PARAM_BIT: u16 = 1u16 << 14;
const META_READY_BIT: u16 = 1u16 << 15;
pub(crate) const BVAR_MASK_ALL_BITS: u16 = BVAR_MASK_ALL;

thread_local! {
    /// Reusable DFS stack for iterative lazy metadata computation (no recursion).
    static META_STACK: RefCell<Vec<(ExprId, bool)>> = const { RefCell::new(Vec::new()) };
}

#[inline]
fn slot(id: ExprId, hash: u64) -> u64 {
    (hash << 32) | u64::from(id.raw())
}

#[inline]
fn slot_id(slot: u64) -> Option<ExprId> {
    ExprId::from_raw(slot as u32)
}

impl Arena {
    /// 32 well-mixed bits: linear probing uses the low ones.
    #[inline]
    fn hash(&self, node: &Node) -> u64 {
        const K: u64 = 0x517cc1b727220a95;
        let h = match node {
            Node::App(a, b) => {
                (1u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Lam(a, b) => {
                (2u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Pi(a, b) => {
                (3u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Const(name, levels) => {
                (4u64 ^ ((u64::from(name.raw()) << 32) | u64::from(levels.raw()))).wrapping_mul(K)
            }
            Node::Bvar(i) => (5u64 ^ (*i as u64).wrapping_mul(K)).wrapping_mul(K),
            Node::Sort(u) => (6u64 ^ u64::from(u.raw()).wrapping_mul(K)).wrapping_mul(K),
            Node::Let(a, b, c) => {
                let x = (7u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K);
                (x ^ u64::from(c.raw())).wrapping_mul(K)
            }
            Node::Proj(name, idx, s) => {
                let x = (8u64 ^ ((u64::from(name.raw()) << 32) | u64::from(*idx))).wrapping_mul(K);
                (x ^ u64::from(s.raw())).wrapping_mul(K)
            }
            Node::Local(i) => (9u64 ^ (*i as u64).wrapping_mul(K)).wrapping_mul(K),
            Node::Nat(n) => (10u64 ^ n.raw().wrapping_mul(K)).wrapping_mul(K),
            Node::String(s) => (11u64 ^ u64::from(s.raw()).wrapping_mul(K)).wrapping_mul(K),
            Node::ErasedProof => (12u64).wrapping_mul(K),
        };
        (h ^ (h >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32
    }

    #[inline]
    fn has_layer_child(&self, node: &Node) -> bool {
        let layer = |id: &ExprId| id.index() >= self.base_len;
        match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => layer(a) || layer(b),
            Node::Let(a, b, c) => layer(a) || layer(b) || layer(c),
            Node::Proj(_, _, a) => layer(a),
            _ => false,
        }
    }

    /// A new arena layered over `base`.
    pub fn overlay(base: std::sync::Arc<Arena>) -> Self {
        debug_assert!(base.base.is_none());
        let base_ptrs = base.nodes.ptrs.as_ptr();
        let base_meta_ptrs = base.metas.ptrs.as_ptr();
        let base_len = base.checkpoint();
        let base_flat_len = contiguous_prefix(&base.nodes.ptrs, base_len)
            .min(contiguous_prefix(&base.metas.ptrs, base_len));
        let (base_flat, base_meta_flat) = if base_flat_len > 0 {
            (base.nodes.ptrs[0], base.metas.ptrs[0])
        } else {
            (std::ptr::null(), std::ptr::null())
        };
        let base_wide: *const WideStore = &*base.wide;
        Self {
            base_ptrs,
            base_wide,
            base_meta_ptrs,
            base_len,
            base_flat,
            base_meta_flat,
            base_flat_len,
            base: Some(base),
            ..Self::default()
        }
    }

    /// Number of nodes in the immutable shared base arena (0 if unlayered).
    #[inline]
    pub fn base_len(&self) -> usize {
        self.base_len
    }

    /// Size the index for `nodes` nodes at once: growing it while loading a
    /// large export rewrites the whole table each time it doubles.
    pub fn reserve(&mut self, nodes: usize) {
        if self.unindexed {
            return;
        }
        let capacity = (nodes / 3 * 4 + 1).next_power_of_two();
        self.reserved = self.reserved.max(capacity);
        if capacity > self.slots.len() {
            self.rebuild(capacity);
        }
    }

    /// Disable hash-consing on this base arena (avoids allocating and randomly
    /// probing a multi-GB hash table during large export loading).
    pub fn disable_index(&mut self) {
        self.unindexed = true;
        self.temp_start = 0;
        self.slots = Vec::new();
        self.reserved = 0;
    }

    /// Prepare space for `add` additional nodes in an unindexed base arena and
    /// return `(start_index, writer)` for parallel disjoint initialization.
    pub(crate) fn prepare_unindexed_batch(&mut self, add: usize) -> (usize, ArenaNodeWriter) {
        assert!(self.unindexed && self.base.is_none());
        let start = self.nodes.len;
        self.nodes.prepare_extend(add);
        let writer = ArenaNodeWriter {
            ptrs: self.nodes.ptrs.as_ptr(),
            total_cap: self.nodes.ptrs.len() * CHUNK,
            wide: &*self.wide,
        };
        (start, writer)
    }

    /// Commit `add` nodes previously written via [`Self::prepare_unindexed_batch`].
    pub(crate) unsafe fn commit_unindexed_batch(&mut self, add: usize) {
        assert!(self.unindexed && self.base.is_none());
        unsafe {
            self.nodes.commit_extend(add);
        }
        self.metas.extend_uncomputed(add);
    }

    /// Return a writer over already-committed nodes for parallel disjoint patching.
    pub(crate) fn patch_unindexed_writer(&mut self) -> ArenaNodeWriter {
        assert!(self.unindexed && self.base.is_none());
        ArenaNodeWriter {
            ptrs: self.nodes.ptrs.as_ptr(),
            total_cap: self.nodes.len,
            wide: &*self.wide,
        }
    }

    /// Temporarily enable hash-consing for nodes interned from the current end
    /// onward (used when inline inductive checking runs on an unindexed base
    /// arena so rebuilt terms are deduplicated without indexing the whole base).
    pub(crate) fn begin_temp_index(&mut self) -> bool {
        if self.unindexed && self.base.is_none() {
            self.temp_start = self.nodes.len;
            self.unindexed = false;
            self.slots.clear();
            self.reserved = 0;
            true
        } else {
            false
        }
    }

    /// End a temporary hash-consing window started by [`Self::begin_temp_index`].
    pub(crate) fn end_temp_index(&mut self, active: bool) {
        if active {
            self.unindexed = true;
            self.temp_start = 0;
            self.slots = Vec::new();
            self.reserved = 0;
        }
    }

    /// Drop the index that shares equal nodes, before freezing a large arena:
    /// it costs more memory than the sharing it would still find, and nodes
    /// equal to frozen ones are then built again on top, which is only less
    /// sharing.
    pub fn drop_index(&mut self) {
        self.slots = Vec::new();
    }

    /// The slot holding `node`, or the empty slot where it belongs.
    #[inline]
    fn find_hashed(&self, node: &Node, hash: u64) -> (usize, Option<ExprId>) {
        if self.slots.is_empty() {
            return (0, None);
        }
        let mask = self.slots.len() - 1;
        let mut index = hash as usize & mask;
        loop {
            let entry = self.slots[index];
            match slot_id(entry) {
                None => return (index, None),
                Some(id) if entry >> 32 == hash && self.get(id) == *node => {
                    return (index, Some(id));
                }
                Some(_) => index = (index + 1) & mask,
            }
        }
    }

    #[inline(always)]
    fn local_len(&self) -> usize {
        if self.base.is_some() {
            self.overlay_nodes.len()
        } else {
            self.nodes.len
        }
    }

    #[inline(always)]
    fn local_node(&self, index: usize) -> Node {
        if self.base.is_some() {
            self.overlay_nodes[index]
        } else {
            self.node_at(index)
        }
    }

    /// The node at `index` of `nodes`.
    #[inline(always)]
    fn node_at(&self, index: usize) -> Node {
        unpack(*self.nodes.get(index), &self.wide)
    }

    /// Append `node` to `nodes`.
    #[inline(always)]
    fn push_node(&mut self, node: Node) {
        let index = self.nodes.len;
        let word = pack(node).unwrap_or_else(|| self.wide.push(node, index));
        self.nodes.push(word);
    }

    /// Rebuild the table with `capacity` slots, inserting in ID order so that
    /// removing newest first stays exact.
    fn rebuild(&mut self, capacity: usize) {
        // The slots keep each node's hash: collect them in ID order rather
        // than hashing every node again.
        let start = self.temp_start;
        let local_len = self.local_len();
        let indexed = local_len.saturating_sub(start);
        // Nodes pushed unshared are indexed here too: keep the load under 3/4.
        let capacity = capacity.max((indexed * 4 / 3 + 1).next_power_of_two());
        let mut hashes = vec![0u32; indexed];
        let mut known = self.slots.iter().filter(|&&entry| entry != 0).count() == indexed;
        if known {
            for &entry in self.slots.iter().filter(|&&entry| entry != 0) {
                match slot_id(entry) {
                    Some(id) if id.raw() as usize > self.base_len + start => {
                        hashes[id.raw() as usize - 1 - self.base_len - start] =
                            (entry >> 32) as u32;
                    }
                    _ => known = false,
                }
            }
        }
        self.slots = vec![0; capacity];
        let mask = capacity - 1;
        for index in start..local_len {
            let id = ExprId::from_index(self.base_len + index);
            let hash = if known {
                u64::from(hashes[index - start])
            } else {
                self.hash(&self.local_node(index))
            };
            let mut at = hash as usize & mask;
            while self.slots[at] != 0 {
                at = (at + 1) & mask;
            }
            self.slots[at] = slot(id, hash);
        }
    }

    /// Remove the newest local node `id` from `slots`, if it is indexed.
    /// Removing nodes newest first keeps every other probe chain intact.
    fn unslot(&mut self, id: ExprId) {
        let mask = self.slots.len() - 1;
        let mut at = self.hash(&self.get(id)) as usize & mask;
        while self.slots[at] != 0 {
            if slot_id(self.slots[at]) == Some(id) {
                self.slots[at] = 0;
                return;
            }
            at = (at + 1) & mask;
        }
    }

    /// Append `node` to this layer without indexing it, even when other
    /// nodes are indexed: an equal node interned later is not shared with
    /// it. For proof blocks decoded into worker overlays, whose nodes the
    /// unindexed base would not have shared either.
    #[inline]
    pub fn push_unshared(&mut self, node: Node) -> ExprId {
        if self.unindexed || self.slots.is_empty() {
            return self.push_unindexed(node);
        }
        let meta = self.compute_meta(&node);
        if self.base.is_some() {
            let id = ExprId::from_index(self.base_len + self.overlay_nodes.len());
            self.overlay_nodes.push(node);
            self.overlay_metas.push(meta);
            id
        } else {
            let id = ExprId::from_index(self.base_len + self.nodes.len);
            self.push_node(node);
            self.metas.push_ready(meta);
            id
        }
    }

    /// Append `node` directly into this layer without inserting into `slots`
    /// when `slots` is empty (zero hashing, zero hash-table memory — used for
    /// already-deduplicated Susz proof blocks decoded into worker overlays).
    #[inline]
    pub fn push_unindexed(&mut self, node: Node) -> ExprId {
        if self.unindexed || self.slots.is_empty() {
            let meta = self.compute_meta(&node);
            if self.base.is_some() {
                let id = ExprId::from_index(self.base_len + self.overlay_nodes.len());
                self.overlay_nodes.push(node);
                self.overlay_metas.push(meta);
                self.temp_start = self.overlay_nodes.len();
                id
            } else {
                let id = ExprId::from_index(self.base_len + self.nodes.len);
                self.push_node(node);
                self.metas.push_ready(meta);
                self.temp_start = self.nodes.len;
                id
            }
        } else {
            self.intern(node)
        }
    }

    pub fn intern(&mut self, node: Node) -> ExprId {
        if self.unindexed && self.base.is_none() {
            crate::diag::count(crate::diag::Counter::InternMiss);
            let id = ExprId::from_index(self.nodes.len);
            self.push_node(node);
            self.metas.push_uncomputed();
            return id;
        }
        let hash = self.hash(&node);
        // A node with a child of this layer cannot be in the base.
        if let Some(base) = &self.base
            && !self.has_layer_child(&node)
            && let (_, Some(id)) = base.find_hashed(&node, hash)
        {
            crate::diag::count(crate::diag::Counter::InternHit);
            return id;
        }
        let local_len = self.local_len();
        let indexed = local_len.saturating_sub(self.temp_start);
        if (indexed + 1) * 4 > self.slots.len() * 3 {
            self.rebuild((self.slots.len() * 2).max(1 << 12));
        }
        let (at, found) = self.find_hashed(&node, hash);
        if let Some(id) = found {
            crate::diag::count(crate::diag::Counter::InternHit);
            return id;
        }
        crate::diag::count(crate::diag::Counter::InternMiss);
        let id = ExprId::from_index(self.base_len + local_len);
        let meta = self.compute_meta(&node);
        if self.base.is_some() {
            self.overlay_nodes.push(node);
            self.overlay_metas.push(meta);
        } else {
            self.push_node(node);
            self.metas.push_ready(meta);
        }
        self.slots[at] = slot(id, hash);
        id
    }

    #[inline(always)]
    fn bv_and_min(m: u16) -> (u16, u16) {
        if (m & META_OVERFLOW_BIT) != 0 {
            (
                (m >> OVERFLOW_BV_SHIFT) & OVERFLOW_BV_MASK,
                m & META_OVERFLOW_MIN_MASK,
            )
        } else {
            let mask = m & PAYLOAD_MASK;
            if mask == 0 {
                (0, META_OVERFLOW_MIN_MASK)
            } else {
                (
                    (16 - mask.leading_zeros()) as u16,
                    mask.trailing_zeros() as u16,
                )
            }
        }
    }

    #[inline(always)]
    fn combine_meta(a: u16, b: u16) -> u16 {
        let ab = a | b;
        if (ab & META_OVERFLOW_BIT) == 0 {
            return ab | META_READY_BIT;
        }
        let (bva, mina) = Self::bv_and_min(a);
        let (bvb, minb) = Self::bv_and_min(b);
        let bv = bva.max(bvb);
        let min_bv = mina.min(minb);
        META_OVERFLOW_BIT
            | (bv << OVERFLOW_BV_SHIFT)
            | min_bv
            | (ab & (HAS_LOCAL_BIT | UNIV_PARAM_BIT))
            | META_READY_BIT
    }

    #[inline(always)]
    fn under_binder_meta(m: u16) -> u16 {
        let flags = (m & (HAS_LOCAL_BIT | UNIV_PARAM_BIT)) | META_READY_BIT;
        if (m & META_OVERFLOW_BIT) == 0 {
            ((m & PAYLOAD_MASK) >> 1) | flags
        } else {
            let bv_in = (m >> OVERFLOW_BV_SHIFT) & OVERFLOW_BV_MASK;
            let bv = if bv_in == BVAR_SAT {
                BVAR_SAT
            } else {
                bv_in.saturating_sub(1)
            };
            if bv == 0 {
                flags
            } else {
                let min_bv = (m & META_OVERFLOW_MIN_MASK).saturating_sub(1);
                META_OVERFLOW_BIT | (bv << OVERFLOW_BV_SHIFT) | min_bv | flags
            }
        }
    }

    #[inline(always)]
    fn leaf_meta(node: &Node) -> Option<u16> {
        let m = match node {
            Node::Bvar(index) => {
                let idx = *index;
                if idx < BVAR_MASK_BITS {
                    1u16 << idx
                } else {
                    let bv = idx.saturating_add(1).min(BVAR_SAT as usize) as u16;
                    let min_bv = idx.min(META_OVERFLOW_MIN_MASK as usize) as u16;
                    META_OVERFLOW_BIT | (bv << OVERFLOW_BV_SHIFT) | min_bv
                }
            }
            Node::Local(_) => HAS_LOCAL_BIT,
            Node::Sort(u) => {
                if u.has_param() {
                    UNIV_PARAM_BIT
                } else {
                    0
                }
            }
            Node::Const(_, us) => {
                if us.has_param() {
                    UNIV_PARAM_BIT
                } else {
                    0
                }
            }
            Node::Nat(_) | Node::String(_) | Node::ErasedProof => 0,
            _ => return None,
        };
        Some(m | META_READY_BIT)
    }

    #[inline]
    fn compute_meta(&self, node: &Node) -> u16 {
        if let Some(m) = Self::leaf_meta(node) {
            return m;
        }
        match node {
            Node::App(a, b) => Self::combine_meta(self.meta_of(*a), self.meta_of(*b)),
            Node::Lam(a, b) | Node::Pi(a, b) => {
                Self::combine_meta(self.meta_of(*a), Self::under_binder_meta(self.meta_of(*b)))
            }
            Node::Let(a, b, c) => Self::combine_meta(
                Self::combine_meta(self.meta_of(*a), self.meta_of(*b)),
                Self::under_binder_meta(self.meta_of(*c)),
            ),
            Node::Proj(_, _, a) => self.meta_of(*a) | META_READY_BIT,
            _ => unreachable!(),
        }
    }

    /// A node's metadata from its children's, if they are all computed
    /// (always for leaves); `None` otherwise.
    #[inline(always)]
    fn ready_meta(&self, node: &Node) -> Option<u16> {
        if let Some(m) = Self::leaf_meta(node) {
            return Some(m);
        }
        let meta = |id: ExprId| self.metas.slot(id.index()).load(Ordering::Relaxed);
        match *node {
            Node::App(a, b) => {
                let (ma, mb) = (meta(a), meta(b));
                (((ma & mb) & META_READY_BIT) != 0).then(|| Self::combine_meta(ma, mb))
            }
            Node::Lam(a, b) | Node::Pi(a, b) => {
                let (ma, mb) = (meta(a), meta(b));
                (((ma & mb) & META_READY_BIT) != 0)
                    .then(|| Self::combine_meta(ma, Self::under_binder_meta(mb)))
            }
            Node::Let(a, b, c) => {
                let (ma, mb, mc) = (meta(a), meta(b), meta(c));
                (((ma & mb & mc) & META_READY_BIT) != 0).then(|| {
                    Self::combine_meta(Self::combine_meta(ma, mb), Self::under_binder_meta(mc))
                })
            }
            Node::Proj(_, _, a) => {
                let ma = meta(a);
                ((ma & META_READY_BIT) != 0).then_some(ma)
            }
            _ => unreachable!(),
        }
    }

    /// [`Self::ready_meta`] of the node with packed word `word` in `nodes`.
    #[inline(always)]
    fn ready_meta_word(&self, word: u64) -> Option<u16> {
        let meta = |id: ExprId| self.metas.slot(id.index()).load(Ordering::Relaxed);
        if let Some((a, b)) = super::packed::as_app(word) {
            let (ma, mb) = (meta(a), meta(b));
            return (((ma & mb) & META_READY_BIT) != 0).then(|| Self::combine_meta(ma, mb));
        }
        self.ready_meta(&unpack(word, &self.wide))
    }

    /// Lazily compute and memoize metadata for `root` inside a base arena
    /// (`self.base.is_none()`). Thread-safe under concurrent readers: every
    /// thread computes the exact same deterministic `u16` and stores it with
    /// `Relaxed` ordering.
    #[cold]
    #[inline(never)]
    fn ensure_base_meta(&self, root: ExprId) -> u16 {
        debug_assert!(self.base.is_none());
        let root_idx = root.index();
        // Fast path when immediate children are already computed (no stack push).
        if let Some(m) = self.ready_meta_word(*self.nodes.get(root_idx)) {
            self.metas.slot(root_idx).store(m, Ordering::Relaxed);
            return m;
        }
        META_STACK.with(|cell| {
            let mut stack = cell.borrow_mut();
            stack.clear();
            stack.push((root, false));
            while let Some((id, expanded)) = stack.pop() {
                let idx = id.index();
                if expanded {
                    let m = match self.node_at(idx) {
                        Node::App(a, b) => Self::combine_meta(
                            self.metas.slot(a.index()).load(Ordering::Relaxed),
                            self.metas.slot(b.index()).load(Ordering::Relaxed),
                        ),
                        Node::Lam(a, b) | Node::Pi(a, b) => Self::combine_meta(
                            self.metas.slot(a.index()).load(Ordering::Relaxed),
                            Self::under_binder_meta(
                                self.metas.slot(b.index()).load(Ordering::Relaxed),
                            ),
                        ),
                        Node::Let(a, b, c) => Self::combine_meta(
                            Self::combine_meta(
                                self.metas.slot(a.index()).load(Ordering::Relaxed),
                                self.metas.slot(b.index()).load(Ordering::Relaxed),
                            ),
                            Self::under_binder_meta(
                                self.metas.slot(c.index()).load(Ordering::Relaxed),
                            ),
                        ),
                        Node::Proj(_, _, a) => {
                            self.metas.slot(a.index()).load(Ordering::Relaxed) | META_READY_BIT
                        }
                        _ => unreachable!(),
                    };
                    self.metas.slot(idx).store(m, Ordering::Relaxed);
                    continue;
                }
                if (self.metas.slot(idx).load(Ordering::Relaxed) & META_READY_BIT) != 0 {
                    continue;
                }
                let node = self.node_at(idx);
                if let Some(m) = Self::leaf_meta(&node) {
                    self.metas.slot(idx).store(m, Ordering::Relaxed);
                    continue;
                }
                stack.push((id, true));
                match node {
                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                        if (self.metas.slot(b.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((b, false));
                        }
                        if (self.metas.slot(a.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((a, false));
                        }
                    }
                    Node::Let(a, b, c) => {
                        if (self.metas.slot(c.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((c, false));
                        }
                        if (self.metas.slot(b.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((b, false));
                        }
                        if (self.metas.slot(a.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((a, false));
                        }
                    }
                    Node::Proj(_, _, a) => {
                        if (self.metas.slot(a.index()).load(Ordering::Relaxed) & META_READY_BIT)
                            == 0
                        {
                            stack.push((a, false));
                        }
                    }
                    _ => unreachable!(),
                }
            }
        });
        self.metas.slot(root_idx).load(Ordering::Relaxed)
    }

    /// Computes the metadata that a lazily loaded base arena left for later,
    /// for the `slice`-th of `slices` equal index ranges, in index order.
    /// Checking reads it for nearly every node; in this order a node's
    /// children are almost always ready, so each node takes the cheap path
    /// ([`Self::ready_meta`]) instead of the explicit walk of
    /// [`Self::ensure_base_meta`]. Metadata depends only on the node, so
    /// threads filling slices, or computing it on demand, store the same
    /// values in any order.
    pub(crate) fn fill_base_metas(&self, slice: usize, slices: usize) {
        // Only unindexed loading leaves metadata uncomputed.
        if self.base.is_some() || !self.unindexed || slice >= slices {
            return;
        }
        let len = self.metas.len;
        let (width, extra) = (len / slices, len % slices);
        let start = width * slice + slice.min(extra);
        let end = start + width + usize::from(slice < extra);
        for index in start..end {
            let meta = self.metas.slot(index);
            if (meta.load(Ordering::Relaxed) & META_READY_BIT) != 0 {
                continue;
            }
            match self.ready_meta_word(*self.nodes.get(index)) {
                Some(m) => meta.store(m, Ordering::Relaxed),
                None => {
                    self.ensure_base_meta(ExprId::from_index(index));
                }
            }
        }
    }

    #[inline(always)]
    fn meta_of(&self, id: ExprId) -> u16 {
        let index = id.index();
        if index < self.base_len {
            let m = unsafe {
                if index < self.base_flat_len {
                    (*self.base_meta_flat.add(index)).load(Ordering::Relaxed)
                } else {
                    let chunk = *self.base_meta_ptrs.add(index >> CHUNK_BITS);
                    (*chunk.add(index & (CHUNK - 1))).load(Ordering::Relaxed)
                }
            };
            if (m & META_READY_BIT) != 0 {
                return m;
            }
            return self.base.as_deref().unwrap().ensure_base_meta(id);
        }
        if self.base.is_some() {
            debug_assert!(index - self.base_len < self.overlay_metas.len());
            return unsafe { *self.overlay_metas.get_unchecked(index - self.base_len) };
        }
        let m = self.metas.slot(index - self.base_len).load(Ordering::Relaxed);
        if (m & META_READY_BIT) != 0 {
            return m;
        }
        self.ensure_base_meta(id)
    }

    pub fn checkpoint(&self) -> usize {
        self.base_len + self.local_len()
    }

    /// Structural expression equality that works even when hash-consing is
    /// disabled (`disable_index()` / `drop_index()`). Fast-paths `a == b`.
    pub fn expr_eq(&self, a: ExprId, b: ExprId) -> bool {
        if a == b {
            return true;
        }
        let mut stack = vec![(a, b)];
        let mut seen: crate::hash::HashSet<(ExprId, ExprId)> = crate::hash::HashSet::default();
        let mut steps = 0usize;
        while let Some((x, y)) = stack.pop() {
            if x == y {
                continue;
            }
            steps += 1;
            if steps > 16 && !seen.insert((x, y)) {
                continue;
            }
            match (&self.get(x), &self.get(y)) {
                (Node::Bvar(i), Node::Bvar(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (Node::Local(i), Node::Local(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (Node::Sort(u), Node::Sort(v)) => {
                    if u != v {
                        return false;
                    }
                }
                (Node::Const(n, us), Node::Const(m, vs)) => {
                    if n != m || us != vs {
                        return false;
                    }
                }
                (Node::App(f1, a1), Node::App(f2, a2)) => {
                    stack.push((*a1, *a2));
                    stack.push((*f1, *f2));
                }
                (Node::Lam(d1, b1), Node::Lam(d2, b2))
                | (Node::Pi(d1, b1), Node::Pi(d2, b2)) => {
                    stack.push((*b1, *b2));
                    stack.push((*d1, *d2));
                }
                (Node::Let(t1, v1, b1), Node::Let(t2, v2, b2)) => {
                    stack.push((*b1, *b2));
                    stack.push((*v1, *v2));
                    stack.push((*t1, *t2));
                }
                (Node::Proj(n1, i1, e1), Node::Proj(n2, i2, e2)) => {
                    if n1 != n2 || i1 != i2 {
                        return false;
                    }
                    stack.push((*e1, *e2));
                }
                (Node::Nat(n1), Node::Nat(n2)) => {
                    if n1 != n2 {
                        return false;
                    }
                }
                (Node::String(s1), Node::String(s2)) => {
                    if s1 != s2 {
                        return false;
                    }
                }
                (Node::ErasedProof, Node::ErasedProof) => {}
                _ => return false,
            }
        }
        true
    }

    pub fn truncate(&mut self, size: usize) {
        let size = size.checked_sub(self.base_len).expect("cannot truncate a shared base");
        if self.base.is_some() {
            if self.unindexed || self.slots.is_empty() {
                self.overlay_nodes.truncate(size);
                self.overlay_metas.truncate(size);
                self.temp_start = self.temp_start.min(size);
            } else {
                while self.overlay_nodes.len() > size && self.overlay_nodes.len() > self.temp_start {
                    let newest = ExprId::from_index(self.base_len + self.overlay_nodes.len() - 1);
                    self.unslot(newest);
                    self.overlay_nodes.pop();
                    self.overlay_metas.pop();
                }
                if self.overlay_nodes.len() > size {
                    self.overlay_nodes.truncate(size);
                    self.overlay_metas.truncate(size);
                    self.temp_start = size;
                }
            }
            if self.overlay_nodes.is_empty() && self.overlay_nodes.capacity() > 32_768 {
                self.overlay_nodes = Vec::new();
                self.overlay_metas = Vec::new();
            }
            let indexed = self.overlay_nodes.len().saturating_sub(self.temp_start);
            if indexed == 0 && self.reserved == 0 {
                self.slots = Vec::new();
                return;
            }
            let wanted = ((indexed + 1) * 2).next_power_of_two().max(1 << 12).max(self.reserved);
            if self.slots.len() > 4 * wanted {
                self.rebuild(wanted);
            }
            return;
        }
        if self.unindexed || self.slots.is_empty() {
            self.nodes.truncate(size);
            self.wide.truncate(size);
            self.metas.truncate(size);
            self.temp_start = self.temp_start.min(size);
            self.nodes.shrink();
            self.metas.shrink();
            return;
        }
        while self.nodes.len > size && self.nodes.len > self.temp_start {
            let newest = ExprId::from_index(self.base_len + self.nodes.len - 1);
            self.unslot(newest);
            self.nodes.pop();
            self.metas.pop();
        }
        if self.nodes.len > size {
            self.nodes.truncate(size);
            self.metas.truncate(size);
            self.temp_start = size;
        }
        self.wide.truncate(size);
        self.nodes.shrink();
        self.metas.shrink();
        // A declaration that built many temporary nodes leaves the table
        // sized for all of them; shrink it once it is mostly empty.
        let indexed = self.nodes.len.saturating_sub(self.temp_start);
        let wanted = ((indexed + 1) * 2).next_power_of_two().max(1 << 12).max(self.reserved);
        if self.slots.len() > 4 * wanted {
            self.rebuild(wanted);
        }
    }

    #[inline(always)]
    pub fn get(&self, id: ExprId) -> Node {
        let index = id.index();
        if index < self.base_flat_len {
            // SAFETY: the first `base_flat_len` base nodes are initialized
            // and contiguous from `base_flat`; `base_wide` is the base's.
            unsafe { unpack(*self.base_flat.add(index), &*self.base_wide) }
        } else if index < self.base_len {
            // SAFETY: `index < self.base_len` guarantees `base` is `Some` and
            // `base.nodes.ptrs[index >> CHUNK_BITS][index & (CHUNK - 1)]` is initialized.
            unsafe {
                let chunk = *self.base_ptrs.add(index >> CHUNK_BITS);
                unpack(*chunk.add(index & (CHUNK - 1)), &*self.base_wide)
            }
        } else if self.base.is_some() {
            debug_assert!(index - self.base_len < self.overlay_nodes.len());
            unsafe { *self.overlay_nodes.get_unchecked(index - self.base_len) }
        } else {
            self.node_at(index - self.base_len)
        }
    }

    /// Issue a hardware prefetch for `id`'s `Node` cache line.
    #[inline(always)]
    pub(crate) fn prefetch_id(&self, id: ExprId) {
        let index = id.index();
        if self.base.is_none() && index < self.nodes.len {
            #[cfg(target_arch = "x86_64")]
            unsafe {
                let chunk = *self.nodes.ptrs.get_unchecked(index >> CHUNK_BITS);
                let ptr = chunk.add(index & (CHUNK - 1)) as *const i8;
                std::arch::x86_64::_mm_prefetch(ptr, std::arch::x86_64::_MM_HINT_T0);
            }
        }
    }

    /// The node's packed word ([`super::packed`]), or
    /// [`super::packed::UNPACKED`] for a node to read with [`Self::get`].
    #[inline(always)]
    pub(crate) fn word(&self, id: ExprId) -> u64 {
        let index = id.index();
        if index < self.base_flat_len {
            // SAFETY: as in `get`.
            unsafe { *self.base_flat.add(index) }
        } else if index < self.base_len {
            // SAFETY: as in `get`.
            unsafe { *(*self.base_ptrs.add(index >> CHUNK_BITS)).add(index & (CHUNK - 1)) }
        } else if self.base.is_some() {
            debug_assert!(index - self.base_len < self.overlay_nodes.len());
            let node = unsafe { *self.overlay_nodes.get_unchecked(index - self.base_len) };
            pack(node).unwrap_or(super::packed::UNPACKED)
        } else {
            *self.nodes.get(index)
        }
    }

    /// An application's function and argument, if `id` is one.
    #[inline(always)]
    pub(crate) fn app(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        super::packed::as_app(self.word(id))
    }

    /// A lambda's domain and body, if `id` is one.
    #[inline(always)]
    pub(crate) fn lam(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        super::packed::as_lam(self.word(id))
    }

    /// The node's packed word, as [`Self::word`], and its metadata.
    #[inline(always)]
    pub(crate) fn word_meta(&self, id: ExprId) -> (u64, u16) {
        let index = id.index();
        if index < self.base_flat_len {
            // SAFETY: as in `get` and `meta_of`.
            let m = unsafe { (*self.base_meta_flat.add(index)).load(Ordering::Relaxed) };
            let word = unsafe { *self.base_flat.add(index) };
            if (m & META_READY_BIT) != 0 {
                return (word, m);
            }
            return (word, self.meta_of(id));
        }
        (self.word(id), self.meta_of(id))
    }

    /// Exact loose-bvar bitmask for indices `0..BVAR_MASK_BITS`, with
    /// `BVAR_MASK_OVERFLOW` set if any loose bvar `>= BVAR_MASK_BITS` may occur.
    #[inline]
    pub(crate) fn bvar_mask(&self, id: ExprId) -> u32 {
        let m = self.meta_of(id);
        if (m & META_OVERFLOW_BIT) != 0 {
            u32::from(BVAR_MASK_ALL)
        } else {
            u32::from(m & PAYLOAD_MASK)
        }
    }

    /// Whether `id` contains any universe parameter (`Level::Param`).
    #[inline]
    pub(crate) fn has_univ_param(&self, id: ExprId) -> bool {
        (self.meta_of(id) & UNIV_PARAM_BIT) != 0
    }

    /// The head of an application spine and its number of arguments.
    pub(crate) fn application_shape(&self, mut id: ExprId) -> (ExprId, usize) {
        let mut arity = 0;
        while let Node::App(fun, _) = self.get(id) {
            id = fun;
            arity += 1;
        }
        (id, arity)
    }

    #[inline]
    pub fn highest_bvar(&self, id: ExprId) -> Option<usize> {
        let m = self.meta_of(id);
        if (m & META_OVERFLOW_BIT) != 0 {
            let bv = (m >> OVERFLOW_BV_SHIFT) & OVERFLOW_BV_MASK;
            if bv == BVAR_SAT {
                Some(usize::MAX)
            } else {
                Some((bv - 1) as usize)
            }
        } else {
            let mask = m & PAYLOAD_MASK;
            if mask == 0 {
                None
            } else {
                Some((15 - mask.leading_zeros()) as usize)
            }
        }
    }

    #[inline]
    pub(crate) fn highest_local(&self, id: ExprId) -> Option<usize> {
        if (self.meta_of(id) & HAS_LOCAL_BIT) == 0 {
            None
        } else {
            Some(usize::MAX)
        }
    }

    pub fn lower(&mut self, expr: Expr) -> ExprId {
        let node = match expr {
            Expr::Bvar { index } => Node::Bvar(index),
            Expr::Sort { level } => Node::Sort(level.into()),
            Expr::Const { name, levels } => Node::Const(name, levels.into()),
            Expr::App { fun, arg } => Node::App(self.lower(*fun), self.lower(*arg)),
            Expr::Lam { domain, body } => Node::Lam(self.lower(*domain), self.lower(*body)),
            Expr::Pi { domain, body } => Node::Pi(self.lower(*domain), self.lower(*body)),
            Expr::Let { ty, value, body } => {
                Node::Let(self.lower(*ty), self.lower(*value), self.lower(*body))
            }
        };
        self.intern(node)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An unindexed arena of a pseudo-random DAG; metadata stays uncomputed.
    fn lazy_arena() -> Arena {
        let mut arena = Arena::default();
        arena.disable_index();
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = |bound: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % bound as u64) as usize
        };
        let mut ids = Vec::new();
        for i in 0..4000 {
            let node = if ids.len() < 8 || next(5) == 0 {
                match next(3) {
                    0 => Node::Bvar(next(30)),
                    1 => Node::Local(i),
                    _ => Node::ErasedProof,
                }
            } else {
                let kind = next(4);
                let n = ids.len();
                let (a, b, c) = (ids[next(n)], ids[next(n)], ids[next(n)]);
                match kind {
                    0 => Node::App(a, b),
                    1 => Node::Lam(a, b),
                    2 => Node::Pi(a, b),
                    _ => Node::Let(a, b, c),
                }
            };
            ids.push(arena.intern(node));
        }
        arena
    }

    #[test]
    fn filled_metadata_matches_lazily_computed() {
        let filled = lazy_arena();
        let lazy = lazy_arena();
        let len = filled.metas.len;
        assert!(len > 0 && (0..len).all(|i| filled.metas.slot(i).load(Ordering::Relaxed) == 0));
        // Later slices first, so nodes there find their children uncomputed.
        for slice in [2, 0, 1] {
            filled.fill_base_metas(slice, 3);
        }
        for index in (0..len).rev() {
            let id = ExprId::from_index(index);
            let meta = filled.metas.slot(index).load(Ordering::Relaxed);
            assert_ne!(meta & META_READY_BIT, 0);
            assert_eq!(meta, lazy.meta_of(id), "node {index}");
        }
    }
}

#[cfg(feature = "attribution")]
impl Arena {
    pub(crate) fn profile_slabs(&self) -> serde_json::Value {
        let base = self.base.as_deref().unwrap_or(self);
        serde_json::json!({
            "nodes":crate::residency::chunks(&base.nodes.ptrs, CHUNK),
            "metadata":crate::residency::chunks(&base.metas.ptrs, CHUNK),
            "index":crate::attribution::vector(&base.slots),
        })
    }

    pub(crate) fn profile_memory(&self) -> serde_json::Value {
        let base = self.base.as_deref().unwrap_or(self);
        serde_json::json!({
            "nodes":self.checkpoint(), "shared_nodes":self.base_len,
            "overlay_nodes":crate::attribution::vector(&self.overlay_nodes),
            "overlay_metas":crate::attribution::vector(&self.overlay_metas),
            "index":crate::attribution::vector(&self.slots),
            "base_wide_bytes":base.wide.payload_bytes(),
            "base_node_bytes":base.nodes.ptrs.len() * CHUNK * size_of::<u64>(),
            "base_meta_bytes":base.metas.ptrs.len() * CHUNK * size_of::<AtomicU16>(),
            "base_index_bytes":base.slots.capacity() * size_of::<u64>(),
            "local_index_bytes":if self.base.is_some() { self.slots.capacity() * 8 } else { 0 },
            "overlay_bytes":self.overlay_nodes.capacity() * size_of::<Node>()
                + self.overlay_metas.capacity() * size_of::<u16>(),
        })
    }
}
