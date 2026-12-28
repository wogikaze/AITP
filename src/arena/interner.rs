use super::expr::{Expr, ExprId, Node};
use super::packed::{WideStore, pack, unpack};
use std::{
    cell::RefCell,
    sync::atomic::{AtomicU32, Ordering},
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
    fn madvise(addr: *mut std::ffi::c_void, length: usize, advice: i32) -> i32;
}

/// Minimum expression count for splitting the arena into RAM-resident
/// persistent expressions and disk-backed evictable proof-only expressions.
/// Below this threshold the entire arena stays in anonymous memory, which saves
/// the time of the split. One worker never splits it, see [`ONE_WORKER`].
/// Set `AITP_COMPACT_FORCE=1` (used in one PGO training pass) to exercise the
/// compacted path from 1M nodes.
pub(crate) fn compact_min_nodes() -> usize {
    static MIN: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| {
        if std::env::var("AITP_COMPACT_FORCE").is_ok_and(|v| v == "1") {
            1_000_000
        } else if one_worker() {
            usize::MAX
        } else {
            4_000_000
        }
    })
}

/// The size from which one worker keeps the arena in a temporary file.
const ONE_WORKER_FILE_NODES: usize = 1_000_000;

/// Whether the export is loaded and checked with one worker. Splitting the
/// arena costs 5 % of the instructions, so one worker leaves it whole and in
/// a file ([`file_slab`]): what lies behind the declaration being checked
/// is evicted, and what is read again comes back with a page fault.
static ONE_WORKER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn one_worker() -> bool {
    ONE_WORKER.load(Ordering::Relaxed)
}

/// Number of nodes from which the loader keeps the arena in a temporary file.
/// An arena that will be split may still be loaded into memory if it is small:
/// the split frees it before the heaps of the workers fill up.
fn file_min_nodes() -> usize {
    if one_worker() { ONE_WORKER_FILE_NODES } else { compact_min_nodes().max(8_000_000) }
}

/// Tell [`compact_min_nodes`] the number of workers, before its first use.
pub(crate) fn set_workers(workers: usize) {
    ONE_WORKER.store(workers == 1, Ordering::Relaxed);
}

#[cfg(target_os = "linux")]
fn compact_mark_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |p| p.get()).min(8)
}

/// Close `bits` (one bit per node of the slab whose chunk base pointers start
/// at `ptrs_addr`) under the child relation on `threads` threads. Every node
/// set on entry is expanded by the thread that claims its block; every node
/// set later is expanded by the thread whose `fetch_or` set it, so each node
/// is expanded exactly once and the result is the same set as a serial pass.
/// `evict` drops the pages of a node range once its block is done.
#[cfg(target_os = "linux")]
fn mark_closure_parallel(
    bits: &mut [u64],
    ptrs_addr: usize,
    wide: &WideStore,
    threads: usize,
    evict: &(dyn Fn(usize, usize) + Sync),
) {
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
    const ID_MASK: u64 = (1 << 31) - 1;
    const BLOCK_WORDS: usize = CHUNK >> 6;
    let init: Vec<u64> = bits.to_vec();
    // SAFETY: `AtomicU64` has the layout of `u64`, and `bits` is borrowed
    // mutably for the whole call, so these are the only accesses.
    let abits: &[AtomicU64] =
        unsafe { std::slice::from_raw_parts(bits.as_ptr().cast::<AtomicU64>(), bits.len()) };
    let num_words = init.len();
    let blocks = num_words.div_ceil(BLOCK_WORDS);
    let next = AtomicUsize::new(0);
    let init = init.as_slice();
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                let ptrs = ptrs_addr as *const *const u64;
                let mut stack: Vec<u32> = Vec::new();
                let set = |idx: usize, stack: &mut Vec<u32>| {
                    let w = &abits[idx >> 6];
                    let m = 1u64 << (idx & 63);
                    if (w.load(Relaxed) & m) == 0 && (w.fetch_or(m, Relaxed) & m) == 0 {
                        stack.push(idx as u32);
                    }
                };
                let expand = |i: usize, stack: &mut Vec<u32>| {
                    // SAFETY: `i` is a node index below the slab length.
                    let word = unsafe { *(*ptrs.add(i >> CHUNK_BITS)).add(i & (CHUNK - 1)) };
                    if (word >> 62) < 3 {
                        set(((word >> 31) & ID_MASK) as usize - 1, stack);
                        set((word & ID_MASK) as usize - 1, stack);
                    } else if super::packed::is_wide(word) {
                        match unpack(word, wide) {
                            Node::Let(a, b, c) => {
                                set(a.index(), stack);
                                set(b.index(), stack);
                                set(c.index(), stack);
                            }
                            Node::Proj(_, _, a) => set(a.index(), stack),
                            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                                set(a.index(), stack);
                                set(b.index(), stack);
                            }
                            _ => {}
                        }
                    }
                };
                loop {
                    let b = next.fetch_add(1, Relaxed);
                    if b >= blocks {
                        break;
                    }
                    let blk = blocks - 1 - b;
                    let hi = ((blk + 1) * BLOCK_WORDS).min(num_words);
                    for w_idx in (blk * BLOCK_WORDS..hi).rev() {
                        let mut w = init[w_idx];
                        while w != 0 {
                            let bit = 63 - w.leading_zeros() as usize;
                            w ^= 1u64 << bit;
                            expand((w_idx << 6) | bit, &mut stack);
                            while let Some(j) = stack.pop() {
                                expand(j as usize, &mut stack);
                            }
                        }
                    }
                    // Most edges point down, so a finished block is rarely
                    // read again: drop its pages as the serial sweep does.
                    evict(blk * CHUNK, (blk + 1) * CHUNK);
                }
            });
        }
    });
}

/// A single large `mmap` slab: either anonymous (optionally 2 MiB THP-advised)
/// or backed by an unnamed temporary file (`O_TMPFILE` on a real disk
/// filesystem) so completed expression ranges can be evicted from RSS via
/// `MADV_DONTNEED` without losing data.
struct BulkSlab {
    ptr: *mut u8,
    bytes: usize,
    #[cfg(target_os = "linux")]
    file_backed: bool,
    /// Whether `[file_offset..bytes)` may be evicted via `MADV_DONTNEED`.
    /// True for file-backed slabs (where data survives in the file) and for
    /// split anonymous metadata slabs (where zeroed slots recompute lazily).
    #[cfg(target_os = "linux")]
    evictable: bool,
    /// Byte offset within `ptr..ptr+bytes` where the evictable VMA starts
    /// (`0` for a pure file-backed slab; `p_bytes` for a contiguous split slab).
    #[cfg(target_os = "linux")]
    file_offset: usize,
}

unsafe impl Send for BulkSlab {}
unsafe impl Sync for BulkSlab {}

impl BulkSlab {
    #[cfg(target_os = "linux")]
    fn alloc(bytes: usize, hugepage: bool, prefer_file: bool) -> Option<Self> {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_PRIVATE: i32 = 2;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MADV_HUGEPAGE: i32 = 14;
        if bytes < (512 << 10) {
            return None;
        }
        // Round up to 2 MiB multiple when large enough for THP alignment.
        let aligned_bytes = if hugepage && bytes >= (2 << 20) {
            (bytes + (2 << 20) - 1) & !((2 << 20) - 1)
        } else {
            (bytes + 4095) & !4095
        };
        if prefer_file
            && bytes >= (4 << 20)
            && file_slabs_enabled()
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
        if hugepage && aligned_bytes >= (2 << 20) {
            unsafe {
                let _ = madvise(ptr, aligned_bytes, MADV_HUGEPAGE);
            }
        }
        Some(Self {
            ptr: ptr as *mut u8,
            bytes: aligned_bytes,
            file_backed: false,
            evictable: false,
            file_offset: 0,
        })
    }

    /// Allocate ONE contiguous anonymous VMA `[0..p_bytes + q_bytes)` with
    /// 2 MiB THP on `[0..p_bytes)` and regular 4 KiB evictable anonymous pages
    /// on `[p_bytes..)` (for lazily-recomputable metadata where `MADV_DONTNEED`
    /// drops pages back to zero with zero disk/ext4 overhead).
    #[cfg(target_os = "linux")]
    fn alloc_split_anon(p_bytes: usize, q_bytes: usize) -> Option<Self> {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_PRIVATE: i32 = 2;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MADV_HUGEPAGE: i32 = 14;
        const MADV_NOHUGEPAGE: i32 = 15;
        if p_bytes == 0 || q_bytes == 0 || (p_bytes & 4095) != 0 || (q_bytes & 4095) != 0 {
            return None;
        }
        let total = p_bytes.checked_add(q_bytes)?;
        let ptr = unsafe {
            mmap(
                std::ptr::null_mut(),
                total,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr.is_null() || ptr as isize == -1 {
            return None;
        }
        if p_bytes >= (2 << 20) {
            unsafe {
                let _ = madvise(ptr, p_bytes, MADV_HUGEPAGE);
            }
        }
        unsafe {
            let q_ptr = (ptr as *mut u8).add(p_bytes) as *mut std::ffi::c_void;
            let _ = madvise(q_ptr, q_bytes, MADV_NOHUGEPAGE);
        }
        Some(Self {
            ptr: ptr as *mut u8,
            bytes: total,
            file_backed: false,
            evictable: true,
            file_offset: p_bytes,
        })
    }

    /// Allocate ONE contiguous anonymous VMA `[0..bytes)` with 4 KiB evictable
    /// pages (for lazily-recomputable metadata where `MADV_DONTNEED` drops
    /// pages back to zero with zero disk/ext4 overhead).
    #[cfg(target_os = "linux")]
    fn alloc_evictable_anon(bytes: usize) -> Option<Self> {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_PRIVATE: i32 = 2;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MADV_NOHUGEPAGE: i32 = 15;
        let aligned_bytes = (bytes + 4095) & !4095;
        if aligned_bytes < (512 << 10) {
            return None;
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
            let _ = madvise(ptr, aligned_bytes, MADV_NOHUGEPAGE);
        }
        Some(Self {
            ptr: ptr as *mut u8,
            bytes: aligned_bytes,
            file_backed: false,
            evictable: true,
            file_offset: 0,
        })
    }

    /// Allocate ONE contiguous virtual address range `[0..p_bytes + q_bytes)`
    /// backed by anonymous THP RAM on `[0..p_bytes)` and striped real-disk
    /// `O_TMPFILE` `MAP_SHARED` mappings on `[p_bytes..p_bytes + q_bytes)`.
    /// This gives zero-branch flat indexing across both regions while avoiding
    /// single-inode lock contention during parallel compaction writes.
    #[cfg(target_os = "linux")]
    fn alloc_split(p_bytes: usize, q_bytes: usize) -> Option<Self> {
        use std::os::fd::AsRawFd;
        const PROT_NONE: i32 = 0;
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_SHARED: i32 = 1;
        const MAP_PRIVATE: i32 = 2;
        const MAP_FIXED: i32 = 0x10;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MAP_NORESERVE: i32 = 0x4000;
        const MADV_HUGEPAGE: i32 = 14;
        const FILE_STRIPE: usize = 1 << 20;
        if p_bytes == 0 || q_bytes == 0 || (p_bytes & 4095) != 0 || (q_bytes & 4095) != 0 {
            return None;
        }
        let total = p_bytes.checked_add(q_bytes)?;
        let dir = unnamed_file_dir()?;
        let base = unsafe {
            mmap(
                std::ptr::null_mut(),
                total,
                PROT_NONE,
                MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE,
                -1,
                0,
            )
        };
        if base.is_null() || base as isize == -1 {
            return None;
        }
        let p_ptr = unsafe {
            mmap(
                base,
                p_bytes,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED,
                -1,
                0,
            )
        };
        if p_ptr != base {
            unsafe {
                let _ = munmap(base, total);
            }
            return None;
        }
        if p_bytes >= (2 << 20) {
            unsafe {
                let _ = madvise(base, p_bytes, MADV_HUGEPAGE);
            }
        }
        let q_base = unsafe { (base as *mut u8).add(p_bytes) };
        let mut off = 0usize;
        while off < q_bytes {
            let len = FILE_STRIPE.min(q_bytes - off);
            let mapped = unnamed_file(&dir).and_then(|file| {
                file.set_len(len as u64).ok()?;
                let fd = file.as_raw_fd();
                unsafe {
                    let _ = libc::fallocate(fd, 0, 0, len as libc::off_t);
                }
                let target = unsafe { q_base.add(off) as *mut std::ffi::c_void };
                let got = unsafe {
                    mmap(target, len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0)
                };
                (got == target).then_some(())
            });
            if mapped.is_none() {
                unsafe {
                    let _ = munmap(base, total);
                }
                return None;
            }
            off += len;
        }
        Some(Self {
            ptr: base as *mut u8,
            bytes: total,
            file_backed: true,
            evictable: true,
            file_offset: p_bytes,
        })
    }

    #[cfg(not(target_os = "linux"))]
    fn alloc(_bytes: usize, _hugepage: bool, _prefer_file: bool) -> Option<Self> {
        None
    }
}

/// Verify `dir` resides on a real disk filesystem (never `tmpfs` or `ramfs`).
#[cfg(target_os = "linux")]
fn is_real_disk_fs(dir: &std::path::Path) -> bool {
    use std::os::unix::ffi::OsStrExt;
    const TMPFS_MAGIC: u64 = 0x0102_1994;
    const RAMFS_MAGIC: u64 = 0x8584_58f6;
    let Ok(cpath) = std::ffi::CString::new(dir.as_os_str().as_bytes()) else {
        return false;
    };
    let mut st: libc::statfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statfs(cpath.as_ptr(), &mut st) } != 0 {
        return false;
    }
    let ft = st.f_type as u64;
    ft != TMPFS_MAGIC && ft != RAMFS_MAGIC
}

/// An unnamed temporary file in `dir`, if that is a real disk filesystem.
#[cfg(target_os = "linux")]
fn unnamed_file(dir: &std::path::Path) -> Option<std::fs::File> {
    use std::os::unix::fs::OpenOptionsExt;
    const O_TMPFILE: i32 = 0o20000000 | 0o200000;
    if !is_real_disk_fs(dir) {
        return None;
    }
    std::fs::OpenOptions::new().read(true).write(true).custom_flags(O_TMPFILE).open(dir).ok()
}

/// A directory for [`unnamed_file`].
#[cfg(target_os = "linux")]
fn unnamed_file_dir() -> Option<std::path::PathBuf> {
    let tmp = std::env::temp_dir();
    [tmp.as_path(), std::path::Path::new("/var/tmp"), std::path::Path::new(".")]
        .into_iter()
        .find(|dir| unnamed_file(dir).is_some())
        .map(std::path::Path::to_path_buf)
}

/// Bytes of files resident in this process: the arena's slabs, mostly.
pub(crate) fn resident_file_bytes() -> Option<usize> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::FileExt;
        static STATM: std::sync::OnceLock<Option<std::fs::File>> = std::sync::OnceLock::new();
        let file = STATM.get_or_init(|| std::fs::File::open("/proc/self/statm").ok()).as_ref()?;
        let mut text = [0u8; 128];
        let len = file.read_at(&mut text, 0).ok()?;
        // size, resident, shared: the last counts file pages.
        let pages = std::str::from_utf8(&text[..len]).ok()?.split(' ').nth(2)?;
        Some(pages.parse::<usize>().ok()? * 4096)
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// Pages that hold the same bytes in memory and in a temporary file.
#[derive(Default)]
pub(crate) struct FilePages(Vec<(usize, usize)>);

impl FilePages {
    /// Drop these pages from memory; they come back when read.
    ///
    /// # Safety
    /// The buffers they were made from must be alive and never written since.
    pub(crate) unsafe fn evict(&self) {
        #[cfg(target_os = "linux")]
        for &(at, len) in &self.0 {
            const MADV_DONTNEED: i32 = 4;
            // SAFETY: the pages are unchanged, so the file has their bytes.
            unsafe {
                let _ = madvise(at as *mut std::ffi::c_void, len, MADV_DONTNEED);
            }
        }
    }
}

/// Back large buffers that are rarely read again by a temporary file, at the
/// same addresses: their pages leave memory and come back when read. Buffers
/// stay as they are if they are small or there is no such file.
///
/// # Safety
/// Nothing may write to the buffers while they are alive. (Once freed, their
/// pages can be written like any others: the mapping is private.)
#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub(crate) unsafe fn move_to_file(buffers: &[*const [u8]]) -> FilePages {
    use std::os::fd::AsRawFd;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 2;
    const MAP_FIXED: i32 = 0x10;
    let mut moved = FilePages::default();
    if buffers.iter().map(|buffer| buffer.len()).sum::<usize>() < 1 << 20 {
        return moved;
    }
    let Some(file) = unnamed_file_dir().and_then(|dir| unnamed_file(&dir)) else {
        return moved;
    };
    let mut offset = 0;
    for buffer in buffers {
        // Whole pages only: the allocator's header shares the first one.
        let first = buffer.cast::<u8>();
        let start = first.align_offset(4096);
        let len = buffer.len().saturating_sub(start) & !4095;
        if len == 0 {
            continue;
        }
        // SAFETY: `start + len` is inside the buffer.
        let at = unsafe { first.add(start) }.cast_mut().cast::<std::ffi::c_void>();
        let mut written = 0;
        while written < len {
            // SAFETY: as above; the kernel reads the pages, padding and all.
            let n = unsafe {
                libc::pwrite(file.as_raw_fd(), at.byte_add(written), len - written, offset + written as i64)
            };
            if n <= 0 {
                return moved;
            }
            written += n as usize;
        }
        // SAFETY: the file holds exactly the bytes of these pages, and nobody
        // writes them, so readers see the same bytes before and after. The
        // mapping keeps the file alive once `file` is closed.
        let got = unsafe {
            mmap(at, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, file.as_raw_fd(), offset)
        };
        // A failed `MAP_FIXED` may have removed the old pages.
        assert!(got == at, "cannot map a temporary file");
        moved.0.push((at as usize, len));
        offset += len as i64;
    }
    moved
}

/// A slab in shared mappings of unnamed temporary files on a real disk
/// filesystem. Completed expression ranges are dropped explicitly from RSS via
/// `MADV_DONTNEED` after scanning, patching, and sliding-window checking; only
/// the prelude and active window stay resident.
///
/// The slab is one address range made of `FILE_STRIPE`-byte stripes, each
/// backed by its own file: loader threads write different stripes at once,
/// and a page made dirty takes its file's lock, which one file would make
/// every writer wait on.
#[cfg(target_os = "linux")]
fn file_slab(bytes: usize) -> Option<BulkSlab> {
    use std::os::fd::AsRawFd;
    const PROT_NONE: i32 = 0;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 1;
    const MAP_PRIVATE: i32 = 2;
    const MAP_FIXED: i32 = 0x10;
    const MAP_ANONYMOUS: i32 = 0x20;
    const MAP_NORESERVE: i32 = 0x4000;
    const FILE_STRIPE: usize = 4 << 20;
    let dir = unnamed_file_dir()?;
    let ptr = unsafe {
        mmap(
            std::ptr::null_mut(),
            bytes,
            PROT_NONE,
            MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE,
            -1,
            0,
        )
    };
    if ptr.is_null() || ptr as isize == -1 {
        return None;
    }
    let mut off = 0;
    while off < bytes {
        let len = FILE_STRIPE.min(bytes - off);
        let mapped = unnamed_file(&dir).and_then(|file| {
            file.set_len(len as u64).ok()?;
            let fd = file.as_raw_fd();
            unsafe {
                let _ = libc::fallocate(fd, 0, 0, len as libc::off_t);
            }
            let target = unsafe { (ptr as *mut u8).add(off) as *mut std::ffi::c_void };
            // The mapping keeps the file alive once `file` is closed.
            let got = unsafe {
                mmap(target, len, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0)
            };
            (got == target).then_some(())
        });
        if mapped.is_none() {
            unsafe {
                let _ = munmap(ptr, bytes);
            }
            return None;
        }
        off += len;
    }
    if one_worker() {
        limit_fault_around(ptr.cast(), bytes);
    }
    Some(BulkSlab {
        ptr: ptr as *mut u8,
        bytes,
        file_backed: true,
        evictable: true,
        file_offset: 0,
    })
}

/// Make the mappings of a file slab small. A read fault on a file page also
/// maps the cached pages around it, up to 64 KiB but only inside the mapping:
/// one node read behind the checking window would bring back 16 pages, which
/// was over half of the resident arena. Adjacent blocks with different read
/// advice stay separate mappings; the advice itself has no effect here, since
/// the pages are in the page cache.
#[cfg(target_os = "linux")]
fn limit_fault_around(ptr: *mut u8, bytes: usize) {
    const MADV_RANDOM: i32 = 1;
    /// Mappings per slab: two slabs stay well below the kernel's default
    /// limit of 65,530 for a process.
    const MAX_MAPPINGS: usize = 14_000;
    const FAULT_AROUND: usize = 64 << 10;
    let block = bytes.div_ceil(MAX_MAPPINGS).next_multiple_of(4096).max(8192);
    if block >= FAULT_AROUND {
        return;
    }
    let mut off = 0;
    while off < bytes {
        // SAFETY: the range lies inside the slab, and the advice does not
        // change what the pages hold.
        unsafe {
            let _ = madvise(ptr.add(off).cast(), block.min(bytes - off), MADV_RANDOM);
        }
        off += 2 * block;
    }
}

#[cfg(target_os = "linux")]
#[inline(always)]
const fn file_slabs_enabled() -> bool {
    true
}

impl Drop for BulkSlab {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        unsafe {
            let _ = munmap(self.ptr.cast::<std::ffi::c_void>(), self.bytes);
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
        let (slab, vec, base) = match BulkSlab::alloc(bytes, true, false) {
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
            evict_base: std::ptr::null_mut(),
            evict_bytes: 0,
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
    fn prepare_extend(&mut self, add: usize, prefer_file: bool) {
        let needed_chunks = (self.len + add).div_ceil(CHUNK);
        if needed_chunks <= self.ptrs.len() {
            return;
        }
        let add_chunks = needed_chunks - self.ptrs.len();
        if self.chunks.is_empty() && add_chunks >= 4 {
            let total_bytes = add_chunks * CHUNK * std::mem::size_of::<T>();
            if let Some(slab) = BulkSlab::alloc(total_bytes, true, prefer_file) {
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
    evict_base: *mut u8,
    evict_bytes: usize,
}

// SAFETY: `ptrs` points to chunk base pointers whose backing `Vec<Node>` buffers
// do not reallocate while the writer is alive, and callers write disjoint ranges.
unsafe impl Send for ArenaNodeWriter {}
unsafe impl Sync for ArenaNodeWriter {}

impl ArenaNodeWriter {
    /// Drop the page-aligned subrange of `[start_ie..end_ie)` from the process
    /// RSS when backed by an unnamed temporary file.
    #[inline]
    pub(crate) fn evict_range(&self, start_ie: usize, end_ie: usize) {
        #[cfg(target_os = "linux")]
        if !self.evict_base.is_null() && start_ie < end_ie {
            const MADV_DONTNEED: i32 = 4;
            let lo = (start_ie * 8).next_multiple_of(4096);
            let hi = (end_ie.min(self.total_cap) * 8) & !4095;
            if hi > lo && hi <= self.evict_bytes {
                unsafe {
                    let _ = madvise(
                        self.evict_base.add(lo) as *mut std::ffi::c_void,
                        hi - lo,
                        MADV_DONTNEED,
                    );
                }
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (start_ie, end_ie);
    }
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

    #[inline]
    pub(crate) fn seq_cursor(&self, start: usize, end: usize) -> ArenaSeqCursor {
        self.seq_cursor_with_long_edges(start, end, None)
    }

    /// Create a sequential cursor that also marks long-range edges into a shared bitset.
    #[inline]
    pub(crate) fn seq_cursor_with_long_edges(
        &self,
        start: usize,
        end: usize,
        long_edge_bits: Option<(*const std::sync::atomic::AtomicU64, usize)>,
    ) -> ArenaSeqCursor {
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
        let (long_edge_ptr, long_edge_dist_m1) = match long_edge_bits {
            Some((ptr, dist)) if dist > 0 => (ptr, dist - 1),
            _ => (std::ptr::null(), usize::MAX),
        };
        ArenaSeqCursor {
            ptrs: self.ptrs,
            wide: self.wide,
            cur,
            chunk_end,
            index: start,
            end,
            long_edge_ptr,
            long_edge_dist_m1,
        }
    }
}

/// Long-range edge promotion distance for persistent/proof compaction.
#[inline(always)]
pub(crate) const fn long_edge_distance() -> usize {
    524_288
}

/// Fast sequential cursor over a disjoint `[start..end)` range of `Arena::nodes`.
pub(crate) struct ArenaSeqCursor {
    ptrs: *const *const u64,
    wide: *const WideStore,
    cur: *mut u64,
    chunk_end: *mut u64,
    index: usize,
    end: usize,
    long_edge_ptr: *const std::sync::atomic::AtomicU64,
    long_edge_dist_m1: usize,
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

    #[cold]
    #[inline(never)]
    unsafe fn mark_long_edge_one(&self, idx: usize) {
        let w = unsafe { &*self.long_edge_ptr.add(idx >> 6) };
        let mask = 1u64 << (idx & 63);
        if (w.load(Ordering::Relaxed) & mask) == 0 {
            w.fetch_or(mask, Ordering::Relaxed);
        }
    }

    #[cold]
    #[inline(never)]
    unsafe fn mark_long_edge_pair_raw(&self, a_raw: u32, b_raw: u32, thresh_raw: u32) {
        if a_raw <= thresh_raw {
            unsafe { self.mark_long_edge_one((a_raw - 1) as usize) };
        }
        if b_raw <= thresh_raw {
            unsafe { self.mark_long_edge_one((b_raw - 1) as usize) };
        }
    }

    /// Write the application (`tag` 0), lambda (1) or Pi (2) with children
    /// `a` and `b`, both IDs below the current index, and advance by 1.
    #[inline(always)]
    pub(crate) unsafe fn push_pair(&mut self, tag: u64, a: ExprId, b: ExprId) {
        debug_assert!(self.index < self.end);
        debug_assert!(a.index() < self.index && b.index() < self.index);
        let thresh_raw = self.index.saturating_sub(self.long_edge_dist_m1) as u32;
        if a.raw().min(b.raw()) <= thresh_raw {
            unsafe { self.mark_long_edge_pair_raw(a.raw(), b.raw(), thresh_raw) };
        }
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
        let thresh_raw = self.index.saturating_sub(self.long_edge_dist_m1) as u32;
        if thresh_raw != 0 {
            match node {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                    if a.raw().min(b.raw()) <= thresh_raw {
                        unsafe { self.mark_long_edge_pair_raw(a.raw(), b.raw(), thresh_raw) };
                    }
                }
                Node::Let(a, b, c) => {
                    for id in [a, b, c] {
                        if id.raw() <= thresh_raw {
                            unsafe { self.mark_long_edge_one(id.index()) };
                        }
                    }
                }
                Node::Proj(_, _, a) => {
                    if a.raw() <= thresh_raw {
                        unsafe { self.mark_long_edge_one(a.index()) };
                    }
                }
                _ => {}
            }
        }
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

/// Zero-initialized chunked `AtomicU64` table for per-node metadata.
///
/// Chunks are allocated via `vec![0u64; CHUNK]` (which uses `alloc_zeroed` /
/// OS demand-zeroed pages on large slabs), so unindexed export loading never
/// even faults in metadata pages; worker threads compute and memoize entries
/// lazily on first read via lock-free relaxed atomics.
struct ChunkedMeta {
    chunks: Vec<Vec<u32>>,
    bulk_slabs: Vec<BulkSlab>,
    bulk_chunks: usize,
    /// Flat L1-friendly base pointers to each chunk's `AtomicU32` array.
    ptrs: Vec<*const AtomicU32>,
    len: usize,
}

// SAFETY: `ptrs` holds pointers into `chunks`/`bulk_slabs` whose buffers never
// reallocate, and `AtomicU32` has the exact same size and alignment as `u32`.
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
        let chunk = vec![0u32; CHUNK];
        let ptr = chunk.as_ptr() as *const AtomicU32;
        self.chunks.push(chunk);
        self.ptrs.push(ptr);
    }

    #[inline(always)]
    fn slot(&self, index: usize) -> &AtomicU32 {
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
    fn push_ready(&mut self, value: u32) {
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
                // Evictable anonymous slab for uncomputed metadata: zero ext4
                // overhead when compaction discards it, and `MADV_DONTNEED`
                // drops pages back to zero for lazy recomputation otherwise.
                let total_bytes = add_chunks * CHUNK * std::mem::size_of::<u32>();
                #[cfg(target_os = "linux")]
                let slab = BulkSlab::alloc_evictable_anon(total_bytes);
                #[cfg(not(target_os = "linux"))]
                let slab = BulkSlab::alloc(total_bytes, true, false);
                if let Some(slab) = slab {
                    let base = slab.ptr as *const AtomicU32;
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

/// Rank-indexed bijective remapping produced by [`Arena::compact_persistent`].
///
/// Stores `bits` (1 bit/node) + `cum` (1 `u32` per 64 nodes) = 0.1875 B/node
/// (~41 MiB on Mathlib) instead of a 4 B/node `Vec<u32>` (~880 MiB).
pub(crate) struct CompactRemap {
    bits: Vec<u64>,
    cum: Vec<u32>,
    p_aligned: u32,
    n: usize,
    p: usize,
}

impl CompactRemap {
    /// Count of persistent (`1`) bits strictly before `idx` (`0..=n`).
    #[inline(always)]
    pub(crate) fn rank1(&self, idx: usize) -> usize {
        if idx >= self.n {
            return self.p;
        }
        let w = idx >> 6;
        let bit = idx & 63;
        // SAFETY: `idx < self.n`, so `w < self.bits.len() == self.cum.len()`.
        let word = unsafe { *self.bits.get_unchecked(w) };
        let base = unsafe { *self.cum.get_unchecked(w) } as usize;
        base + (word & ((1u64 << bit) - 1)).count_ones() as usize
    }

    /// Count of proof-only (`0`) bits strictly before `idx` (`0..=n`).
    #[inline(always)]
    pub(crate) fn rank0(&self, idx: usize) -> usize {
        idx.min(self.n) - self.rank1(idx)
    }

    /// Copy the old nodes `start..start + len` at `src` to their new places
    /// in `dst`, renumbering their children.
    ///
    /// # Safety
    /// `start` is a multiple of 64, `src` holds `len` nodes whose children
    /// are below `self.n`, and `dst` has room for every new index.
    unsafe fn copy_nodes(
        &self,
        start: usize,
        len: usize,
        src: *const u64,
        dst: *mut u64,
        old_wide: &WideStore,
        new_wide: &WideStore,
    ) {
        const ID_MASK: u64 = (1 << 31) - 1;
        debug_assert_eq!(start & 63, 0);
        let mut next_p = self.cum[start >> 6] as usize;
        let mut next_q = self.p_aligned as usize + (start - next_p);
        let map_id = |id: ExprId| -> ExprId { self.map_id(id) };
        let mut off = 0;
        while off < len {
            // Which of the next 64 nodes are persistent.
            let mut kept = self.bits[(start + off) >> 6];
            let stop = (off + 64).min(len);
            while off < stop {
                let bit = (kept & 1) as usize;
                kept >>= 1;
                let at = if bit != 0 { next_p } else { next_q };
                next_p += bit;
                next_q += 1 - bit;
                // SAFETY: by the contract above.
                let word = unsafe { *src.add(off) };
                off += 1;
                let new_word = if (word >> 62) < 3 {
                    let a = self.map_raw(((word >> 31) & ID_MASK) as usize - 1);
                    let b = self.map_raw((word & ID_MASK) as usize - 1);
                    (word & (3 << 62)) | (u64::from(a) << 31) | u64::from(b)
                } else if super::packed::is_wide(word) {
                    let mapped = match unpack(word, old_wide) {
                        Node::Let(a, b, c) => Node::Let(map_id(a), map_id(b), map_id(c)),
                        Node::Proj(nm, k, x) => Node::Proj(nm, k, map_id(x)),
                        Node::App(a, b) => Node::App(map_id(a), map_id(b)),
                        Node::Lam(a, b) => Node::Lam(map_id(a), map_id(b)),
                        Node::Pi(a, b) => Node::Pi(map_id(a), map_id(b)),
                        other => other,
                    };
                    pack(mapped).unwrap_or_else(|| new_wide.push(mapped, at))
                } else {
                    word
                };
                // SAFETY: by the contract above.
                unsafe { dst.add(at).write(new_word) };
            }
        }
    }

    /// Map a 0-based old expression index to its 1-based new raw `ExprId`.
    #[inline(always)]
    pub(crate) fn map_raw(&self, idx: usize) -> u32 {
        debug_assert!(idx < self.n);
        let w = idx >> 6;
        let bit = idx & 63;
        // SAFETY: callers always pass valid old indices `< self.n`.
        let word = unsafe { *self.bits.get_unchecked(w) };
        let base = unsafe { *self.cum.get_unchecked(w) };
        let rank1 = base + (word & ((1u64 << bit) - 1)).count_ones();
        // Both are cheap and the choice is unpredictable: let it be a move.
        let kept = rank1 + 1;
        let moved = self.p_aligned + (idx as u32 - rank1) + 1;
        if ((word >> bit) & 1) != 0 { kept } else { moved }
    }

    /// Map an old `ExprId` to its remapped `ExprId`.
    #[inline(always)]
    pub(crate) fn map_id(&self, id: ExprId) -> ExprId {
        unsafe { ExprId::from_raw_unchecked(self.map_raw(id.index())) }
    }
}

/// Hash-consed expression nodes with per-node metadata (SoA: 8B packed nodes +
/// 8B `AtomicU64` metadata array, computed lazily on unindexed base arenas).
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
    base_meta_ptrs: *const *const AtomicU32,
    base_len: usize,
    /// The base's first `base_flat_len` nodes and metadata words, when they
    /// lie contiguously (one bulk or contiguous split slab): read with one add,
    /// no chunk table.
    base_flat: *const u64,
    base_meta_flat: *const AtomicU32,
    base_flat_len: usize,
    /// Expression nodes (8 bytes packed) for base arenas (`base.is_none()`).
    nodes: Chunked<u64>,
    /// Nodes of `nodes` too large for a word ([`super::packed`]).
    wide: Box<WideStore>,
    /// Packed per-node metadata (4 bytes each, bit 30 = `META_READY_BIT`).
    metas: ChunkedMeta,
    /// Compact grow-on-demand local node/meta storage for worker overlays
    /// (`base.is_some()`), avoiding 6 MiB chunk allocation on first push.
    overlay_nodes: Vec<Node>,
    overlay_metas: Vec<u32>,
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
    /// First expression index belonging to the evictable file-backed slab
    /// (`0` for a single file-backed slab; `p_aligned` after persistent/proof
    /// compaction so `[0..evict_start_ie)` stays resident in RAM).
    evict_start_ie: usize,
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
            evict_start_ie: 0,
        }
    }
}

/// Packed per-node metadata in 4 bytes (`AtomicU32`):
/// - bits `0..27`: exact loose-bvar bitmask for indices `0..27`
/// - bit `27`: overflow flag (any loose bvar `>= 27`)
/// - bit `28`: `IS_BVAR_BIT` (1 iff this node itself is `Node::Bvar(_)`)
/// - bit `29`: `HAS_LOCAL_BIT` (1 if any `Node::Local` occurs)
/// - bit `30`: `META_READY_BIT` (1 once computed; 0 = uncomputed on lazy base)
/// - bit `31`: `UNIV_PARAM_BIT` (1 if any `Level::Param` occurs)
pub(crate) const BVAR_MASK_BITS: usize = 27;
const BVAR_MASK_ALL: u32 = (1u32 << BVAR_MASK_BITS) - 1;
pub(crate) const BVAR_MASK_OVERFLOW: u32 = 1u32 << BVAR_MASK_BITS;
pub(crate) const IS_BVAR_BIT: u32 = 1u32 << 28;
const HAS_LOCAL_BIT: u32 = 1u32 << 29;
const META_READY_BIT: u32 = 1u32 << 30;
pub(crate) const UNIV_PARAM_BIT: u32 = 1u32 << 31;
pub(crate) const BVAR_MASK_ALL_BITS: u32 = BVAR_MASK_ALL | BVAR_MASK_OVERFLOW;
const COMBINE_OR_MASK: u32 =
    BVAR_MASK_ALL | BVAR_MASK_OVERFLOW | HAS_LOCAL_BIT | UNIV_PARAM_BIT;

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
            Node::ByteArray(b) => (13u64 ^ u64::from(b.raw()).wrapping_mul(K)).wrapping_mul(K),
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

    /// Read this unlayered arena's own nodes the way an overlay reads its
    /// base's, without a call per node. For the passes over all nodes once
    /// loading is done: nothing may be appended or truncated afterwards.
    pub(crate) fn read_flat(&mut self) {
        debug_assert!(self.base.is_none());
        let len = self.nodes.len.min(self.metas.len);
        let flat_len = contiguous_prefix(&self.nodes.ptrs, len)
            .min(contiguous_prefix(&self.metas.ptrs, len));
        if flat_len > 0 {
            self.base_flat = self.nodes.ptrs[0];
            self.base_meta_flat = self.metas.ptrs[0];
            self.base_wide = &*self.wide;
            self.base_flat_len = flat_len;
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
        self.nodes
            .prepare_extend(add, start + add >= file_min_nodes());
        let (evict_base, evict_bytes) = self.file_evict_window();
        let writer = ArenaNodeWriter {
            ptrs: self.nodes.ptrs.as_ptr(),
            total_cap: self.nodes.ptrs.len() * CHUNK,
            wide: &*self.wide,
            evict_base,
            evict_bytes,
        };
        (start, writer)
    }

    fn file_evict_window(&self) -> (*mut u8, usize) {
        #[cfg(target_os = "linux")]
        if self.nodes.bulk_slabs.len() == 1 && self.nodes.bulk_slabs[0].file_backed {
            let s = &self.nodes.bulk_slabs[0];
            return (s.ptr, s.bytes);
        }
        (std::ptr::null_mut(), 0)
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
        let (evict_base, evict_bytes) = self.file_evict_window();
        ArenaNodeWriter {
            ptrs: self.nodes.ptrs.as_ptr(),
            total_cap: self.nodes.len,
            wide: &*self.wide,
            evict_base,
            evict_bytes,
        }
    }

    /// First expression index belonging to the evictable file-backed slab.
    #[inline]
    pub(crate) fn evict_start_ie(&self) -> usize {
        self.evict_start_ie
    }

    /// Whether the base arena's expression nodes are backed by an evictable
    /// `O_TMPFILE` slab.
    #[inline]
    pub(crate) fn is_file_backed(&self) -> bool {
        self.nodes.bulk_slabs.last().is_some_and(|s| s.file_backed)
    }

    #[inline]
    pub(crate) fn is_unindexed_base(&self) -> bool {
        self.base.is_none() && self.unindexed
    }

    /// Separate an unindexed base arena into two contiguous regions:
    /// - `[0 .. p_aligned)`: expressions reachable from `roots` (types,
    ///   unfoldable definitions, inductives, recursors) packed into an
    ///   anonymous THP RAM slab for fast, zero-fault lookups.
    /// - `[p_aligned .. p_aligned + q)`: proof-only expressions in original
    ///   file order inside a file-backed `O_TMPFILE` slab so completed proof
    ///   windows can be evicted with `MADV_DONTNEED` without re-faulting on
    ///   later constant lookups.
    ///
    /// Returns `(remap, p, p_aligned, old_garbage)` where `remap[old_index]` is
    /// the 1-based raw `ExprId` of the remapped node (`new_index + 1`), and
    /// `old_garbage` holds the evicted pre-compaction slabs so the caller can
    /// drop them concurrently with table remapping / metadata filling.
    pub(crate) fn compact_persistent(
        &mut self,
        roots: &[ExprId],
        pre_long_edges: Option<Vec<u64>>,
    ) -> Option<(CompactRemap, usize, usize, Box<dyn std::any::Any + Send>)> {
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (roots, pre_long_edges);
            return None;
        }
        #[cfg(target_os = "linux")]
        {
            if self.base.is_some()
                || !self.unindexed
                || self.nodes.len < compact_min_nodes()
                || !file_slabs_enabled()
            {
                return None;
            }
            let n = self.nodes.len;
            let mut bits = vec![0u64; n.div_ceil(64)];
            let mark = |bits: &mut [u64], idx: usize| -> bool {
                let w = &mut bits[idx >> 6];
                let m = 1u64 << (idx & 63);
                if (*w & m) == 0 {
                    *w |= m;
                    true
                } else {
                    false
                }
            };
            for &r in roots {
                let idx = r.index();
                if idx < n {
                    mark(&mut bits, idx);
                }
            }
            let mut worklist: Vec<usize> = Vec::new();
            let mut evict_hi = n;
            const ID_MASK: u64 = (1 << 31) - 1;
            let long_edge = long_edge_distance();
            let has_pre_long = if let Some(le) = pre_long_edges {
                let take = bits.len().min(le.len());
                for i in 0..take {
                    bits[i] |= le[i];
                }
                true
            } else {
                false
            };
            // Reverse reachability pass: when `parallel_ndjson` already
            // recorded long-range edges during Phase 3a, we run the sparse
            // bit-skipping loop (skipping ~75-80% of all nodes!).
            let total_chunks = n.div_ceil(CHUNK);
            let bits_ptr = bits.as_mut_ptr();
            let mark_fast = |idx: usize| -> bool {
                unsafe {
                    let w = bits_ptr.add(idx >> 6);
                    let m = 1u64 << (idx & 63);
                    let old = *w;
                    if (old & m) == 0 {
                        *w = old | m;
                        true
                    } else {
                        false
                    }
                }
            };
            if long_edge > 0 && !has_pre_long {
                for c in (0..total_chunks).rev() {
                    let c_start = c << CHUNK_BITS;
                    let c_len = (n - c_start).min(CHUNK);
                    let src = self.nodes.ptrs[c];
                    for off in (0..c_len).rev() {
                        let i = c_start + off;
                        let is_p = unsafe { (*bits_ptr.add(i >> 6) & (1u64 << (i & 63))) != 0 };
                        let word = unsafe { *src.add(off) };
                        if (word >> 62) < 3 {
                            let a = ((word >> 31) & ID_MASK) as usize - 1;
                            let b = (word & ID_MASK) as usize - 1;
                            if is_p {
                                if mark_fast(a) && a >= i {
                                    worklist.push(a);
                                }
                                if mark_fast(b) && b >= i {
                                    worklist.push(b);
                                }
                            } else if i >= long_edge {
                                let thresh = i - long_edge;
                                if a <= thresh && mark_fast(a) {
                                    // `a <= thresh < i`, will be visited later in reverse scan.
                                }
                                if b <= thresh && mark_fast(b) {
                                    // `b <= thresh < i`, will be visited later in reverse scan.
                                }
                            }
                        } else if super::packed::is_wide(word) {
                            match unpack(word, &self.wide) {
                                Node::Let(a, b, c) => {
                                    for id in [a, b, c] {
                                        let idx = id.index();
                                        if (is_p || i.saturating_sub(idx) >= long_edge)
                                            && mark_fast(idx)
                                            && idx >= i
                                        {
                                            worklist.push(idx);
                                        }
                                    }
                                }
                                Node::Proj(_, _, a) => {
                                    let idx = a.index();
                                    if (is_p || i.saturating_sub(idx) >= long_edge)
                                        && mark_fast(idx)
                                        && idx >= i
                                    {
                                        worklist.push(idx);
                                    }
                                }
                                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                                    for id in [a, b] {
                                        let idx = id.index();
                                        if (is_p || i.saturating_sub(idx) >= long_edge)
                                            && mark_fast(idx)
                                            && idx >= i
                                        {
                                            worklist.push(idx);
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if (c & 7) == 0 && evict_hi > c_start + 524_288 {
                        self.evict_nodes_range(c_start + 524_288, evict_hi);
                        evict_hi = c_start + 524_288;
                    }
                }
            } else if n >= (1 << 22) && compact_mark_threads() > 1 {
                // Pages are evicted after the closure instead of during it.
                mark_closure_parallel(
                    &mut bits,
                    self.nodes.ptrs.as_ptr() as usize,
                    &self.wide,
                    compact_mark_threads(),
                    &|lo, hi| self.evict_nodes_range(lo, hi),
                );
            } else {
                let num_words = bits.len();
                let node_ptrs = self.nodes.ptrs.as_slice();
                let mut cur_chunk = usize::MAX;
                let mut src: *const u64 = std::ptr::null();
                for w_idx in (0..num_words).rev() {
                    let mut w = unsafe { *bits_ptr.add(w_idx) };
                    if w != 0 {
                        let c = w_idx >> (CHUNK_BITS - 6);
                        if c != cur_chunk {
                            cur_chunk = c;
                            src = unsafe { *node_ptrs.get_unchecked(c) };
                        }
                        let c_off = (w_idx & ((CHUNK >> 6) - 1)) << 6;
                        while w != 0 {
                            let bit = 63 - w.leading_zeros() as usize;
                            w ^= 1u64 << bit;
                            let i = (w_idx << 6) | bit;
                            let word = unsafe { *src.add(c_off | bit) };
                            if (word >> 62) < 3 {
                                let a = ((word >> 31) & ID_MASK) as usize - 1;
                                let b = (word & ID_MASK) as usize - 1;
                                if mark_fast(a) {
                                    if a >= i {
                                        worklist.push(a);
                                    } else if (a >> 6) == w_idx {
                                        w |= 1u64 << (a & 63);
                                    }
                                }
                                if mark_fast(b) {
                                    if b >= i {
                                        worklist.push(b);
                                    } else if (b >> 6) == w_idx {
                                        w |= 1u64 << (b & 63);
                                    }
                                }
                            } else if super::packed::is_wide(word) {
                                match unpack(word, &self.wide) {
                                    Node::Let(a, b, c) => {
                                        for id in [a, b, c] {
                                            let idx = id.index();
                                            if mark_fast(idx) {
                                                if idx >= i {
                                                    worklist.push(idx);
                                                } else if (idx >> 6) == w_idx {
                                                    w |= 1u64 << (idx & 63);
                                                }
                                            }
                                        }
                                    }
                                    Node::Proj(_, _, a) => {
                                        let idx = a.index();
                                        if mark_fast(idx) {
                                            if idx >= i {
                                                worklist.push(idx);
                                            } else if (idx >> 6) == w_idx {
                                                w |= 1u64 << (idx & 63);
                                            }
                                        }
                                    }
                                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                                        for id in [a, b] {
                                            let idx = id.index();
                                            if mark_fast(idx) {
                                                if idx >= i {
                                                    worklist.push(idx);
                                                } else if (idx >> 6) == w_idx {
                                                    w |= 1u64 << (idx & 63);
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    if (w_idx & 0x7FFF) == 0 {
                        let base = w_idx << 6;
                        if evict_hi > base + 524_288 {
                            self.evict_nodes_range(base + 524_288, evict_hi);
                            evict_hi = base + 524_288;
                        }
                    }
                }
            }
            while let Some(i) = worklist.pop() {
                let word = *self.nodes.get(i);
                if (word >> 62) < 3 {
                    let a = ((word >> 31) & ID_MASK) as usize - 1;
                    let b = (word & ID_MASK) as usize - 1;
                    if mark(&mut bits, a) {
                        worklist.push(a);
                    }
                    if mark(&mut bits, b) {
                        worklist.push(b);
                    }
                } else if super::packed::is_wide(word) {
                    match unpack(word, &self.wide) {
                        Node::Let(a, b, c) => {
                            for id in [a, b, c] {
                                let idx = id.index();
                                if mark(&mut bits, idx) {
                                    worklist.push(idx);
                                }
                            }
                        }
                        Node::Proj(_, _, a) => {
                            let idx = a.index();
                            if mark(&mut bits, idx) {
                                worklist.push(idx);
                            }
                        }
                        Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                            for id in [a, b] {
                                let idx = id.index();
                                if mark(&mut bits, idx) {
                                    worklist.push(idx);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            self.evict_nodes_range(0, evict_hi);
            let n_threads = std::thread::available_parallelism()
                .map_or(1, |p| p.get())
                .min(8);
            // Partition `bits` into page-aligned word ranges (16 words = 1024
            // nodes = 4096 bytes of `remap`) so parallel threads touch disjoint
            // pages during both popcount and uninitialized `remap` fill.
            let num_words = bits.len();
            let remap_workers = if num_words >= 2048 { n_threads } else { 1 };
            let mut ranges = Vec::with_capacity(remap_workers);
            for t in 0..remap_workers {
                let lo = ((t * num_words) / remap_workers) & !15;
                let hi = if t + 1 == remap_workers {
                    num_words
                } else {
                    (((t + 1) * num_words) / remap_workers) & !15
                };
                ranges.push(lo..hi);
            }
            let mut p_counts = vec![0usize; remap_workers];
            if remap_workers <= 1 {
                p_counts[0] = bits.iter().map(|w| w.count_ones() as usize).sum();
            } else {
                let bits_ref = bits.as_slice();
                std::thread::scope(|scope| {
                    for (slot, range) in p_counts.iter_mut().zip(ranges.iter().cloned()) {
                        scope.spawn(move || {
                            *slot = bits_ref[range]
                                .iter()
                                .map(|w| w.count_ones() as usize)
                                .sum();
                        });
                    }
                });
            }
            let p: usize = p_counts.iter().sum();
            let q = n - p;
            if q < CHUNK * 2 {
                return None;
            }
            let p_aligned = p.next_multiple_of(CHUNK).max(CHUNK);
            let new_len = p_aligned + q;
            if new_len >= (1 << 31) {
                return None;
            }
            let p_chunks = p_aligned >> CHUNK_BITS;
            let q_chunks = q.div_ceil(CHUNK);
            let p_node_bytes = p_chunks * CHUNK * 8;
            let q_node_bytes = q_chunks * CHUNK * 8;
            let p_meta_bytes = p_chunks * CHUNK * 4;
            let q_meta_bytes = q_chunks * CHUNK * 4;
            let nodes_slab = BulkSlab::alloc_split(p_node_bytes, q_node_bytes)?;
            let metas_slab = BulkSlab::alloc_split_anon(p_meta_bytes, q_meta_bytes)?;

            // Build per-word cumulative popcounts (~14 MiB on Mathlib) instead of
            // a 4 B/node `Vec<u32>` (~880 MiB), cutting compaction RSS peak by >800 MiB.
            let mut cum: Vec<u32> = Vec::with_capacity(num_words);
            let cum_addr = cum.as_mut_ptr() as usize;
            let fill_cum_range =
                |bits_slice: &[u64], range: std::ops::Range<usize>, mut acc: u32, cum_ptr: *mut u32| {
                    for w_idx in range {
                        unsafe {
                            cum_ptr.add(w_idx).write(acc);
                        }
                        acc += bits_slice[w_idx].count_ones();
                    }
                };
            if remap_workers <= 1 {
                fill_cum_range(&bits, 0..num_words, 0u32, cum.as_mut_ptr());
            } else {
                let mut starts = Vec::with_capacity(remap_workers);
                let mut acc_p = 0u32;
                for (t, range) in ranges.iter().enumerate() {
                    starts.push((range.clone(), acc_p));
                    acc_p += p_counts[t] as u32;
                }
                let bits_ref = bits.as_slice();
                std::thread::scope(|scope| {
                    for (range, sp) in starts {
                        scope.spawn(move || {
                            fill_cum_range(bits_ref, range, sp, cum_addr as *mut u32);
                        });
                    }
                });
            }
            // SAFETY: every index `0..num_words` was written exactly once above.
            unsafe {
                cum.set_len(num_words);
            }
            let remap = CompactRemap {
                bits,
                cum,
                p_aligned: p_aligned as u32,
                n,
                p,
            };

            let dst_nodes_base = nodes_slab.ptr as *mut u64;
            let q_nodes_ptr = unsafe { nodes_slab.ptr.add(p_node_bytes) };
            let new_wide = Box::new(WideStore::default());
            const MADV_DONTNEED: i32 = 4;
            const WAVE_CHUNKS: usize = 8;
            const SUB_BITS: u32 = 16;
            const SUB_LEN: usize = 1 << SUB_BITS;
            const SUBS_PER_CHUNK: usize = CHUNK >> SUB_BITS;
            let total_subs = n.div_ceil(SUB_LEN);
            let wave_subs = WAVE_CHUNKS * SUBS_PER_CHUNK;
            let num_waves = total_subs.div_ceil(wave_subs);
            let dst_addr = dst_nodes_base as usize;
            let q_nodes_addr = q_nodes_ptr as usize;
            let src_ptrs = self.nodes.ptrs.as_slice();
            let src_ptrs_addr = src_ptrs.as_ptr() as usize;
            let old_wide = &*self.wide;
            let new_wide_ref = &*new_wide;
            let remap_ref = &remap;
            let evict_wave = |wave_end_ie: usize,
                              old_evict: &mut usize,
                              q_evict: &mut usize| {
                let old_end = wave_end_ie.saturating_sub(262_144);
                if old_end > *old_evict {
                    self.evict_nodes_range(*old_evict, old_end);
                    *old_evict = old_end;
                }
                // `remap` is monotonically increasing on `q` nodes, so `rank0(wave_end_ie)`
                // is the exact count of completed `q` writes across `[0..wave_end_ie)`.
                let q_written = remap_ref.rank0(wave_end_ie);
                let q_end = q_written.saturating_sub(262_144);
                if q_end > *q_evict {
                    let lo = (*q_evict * 8).next_multiple_of(4096);
                    let hi = (q_end * 8) & !4095;
                    if hi > lo && hi <= q_node_bytes {
                        unsafe {
                            let _ = madvise(
                                (q_nodes_addr as *mut u8).add(lo) as *mut std::ffi::c_void,
                                hi - lo,
                                MADV_DONTNEED,
                            );
                        }
                    }
                    *q_evict = q_end;
                }
            };
            let workers = n_threads.min(total_subs.max(1));
            if workers <= 1 {
                let mut old_evict = 0usize;
                let mut q_evict = 0usize;
                for w in 0..num_waves {
                    let s_lo = w * wave_subs;
                    let s_hi = (s_lo + wave_subs).min(total_subs);
                    for s in s_lo..s_hi {
                        let s_start = s << SUB_BITS;
                        let s_len = (n - s_start).min(SUB_LEN);
                        let c = s_start >> CHUNK_BITS;
                        let c_off = s_start & (CHUNK - 1);
                        let src = unsafe { src_ptrs[c].add(c_off) };
                        // SAFETY: `src` holds `s_len` nodes, and every
                        // destination is written once.
                        unsafe {
                            remap_ref.copy_nodes(
                                s_start, s_len, src, dst_nodes_base, old_wide, new_wide_ref,
                            )
                        };
                    }
                    evict_wave((s_hi << SUB_BITS).min(n), &mut old_evict, &mut q_evict);
                }
            } else {
                // Single persistent thread pool across all waves with 64K-node
                // tiles for balanced dynamic scheduling and one barrier per wave.
                let wave_next: Vec<std::sync::atomic::AtomicUsize> = (0..num_waves)
                    .map(|w| std::sync::atomic::AtomicUsize::new(w * wave_subs))
                    .collect();
                let barrier = std::sync::Barrier::new(workers);
                std::thread::scope(|scope| {
                    for tid in 0..workers {
                        let wave_next = &wave_next;
                        let barrier = &barrier;
                        let evict_wave = &evict_wave;
                        scope.spawn(move || {
                            let dst_base = dst_addr as *mut u64;
                            let mut old_evict = 0usize;
                            let mut q_evict = 0usize;
                            for w in 0..num_waves {
                                let s_lo = w * wave_subs;
                                let s_hi = (s_lo + wave_subs).min(total_subs);
                                let next_s = &wave_next[w];
                                loop {
                                    let s = next_s.fetch_add(1, Ordering::Relaxed);
                                    if s >= s_hi {
                                        break;
                                    }
                                    let s_start = s << SUB_BITS;
                                    let s_len = (n - s_start).min(SUB_LEN);
                                    let c = s_start >> CHUNK_BITS;
                                    let c_off = s_start & (CHUNK - 1);
                                    let src = unsafe {
                                        (*(src_ptrs_addr as *const *const u64).add(c)).add(c_off)
                                    };
                                    // SAFETY: as in the serial loop; threads
                                    // take disjoint tiles.
                                    unsafe {
                                        remap_ref.copy_nodes(
                                            s_start, s_len, src, dst_base, old_wide, new_wide_ref,
                                        )
                                    };
                                }
                                barrier.wait();
                                if tid == 0 {
                                    evict_wave((s_hi << SUB_BITS).min(n), &mut old_evict, &mut q_evict);
                                }
                            }
                        });
                    }
                });
            }
            // Pad [p..p_aligned) with inert leaves and ready metadata.
            let pad_word = pack(Node::ErasedProof).unwrap();
            let p_metas_base = metas_slab.ptr as *const AtomicU32;
            for dst in p..p_aligned {
                unsafe {
                    dst_nodes_base.add(dst).write(pad_word);
                    (*p_metas_base.add(dst)).store(META_READY_BIT, Ordering::Relaxed);
                }
            }
            // Disable fault-around and evict the entire proof-only node sub-VMA
            // before checking begins so workers only fault active proof pages.
            const MADV_RANDOM: i32 = 1;
            unsafe {
                let _ = madvise(
                    q_nodes_ptr as *mut std::ffi::c_void,
                    q_node_bytes,
                    MADV_RANDOM,
                );
                let _ = madvise(
                    q_nodes_ptr as *mut std::ffi::c_void,
                    q_node_bytes,
                    MADV_DONTNEED,
                );
            }

            let total_new_chunks = p_chunks + q_chunks;
            let mut node_ptrs = Vec::with_capacity(total_new_chunks);
            for c in 0..total_new_chunks {
                node_ptrs.push(unsafe { (nodes_slab.ptr as *const u64).add(c * CHUNK) });
            }
            let mut meta_ptrs = Vec::with_capacity(total_new_chunks);
            for c in 0..total_new_chunks {
                meta_ptrs.push(unsafe { (metas_slab.ptr as *const AtomicU32).add(c * CHUNK) });
            }

            let old_nodes = std::mem::replace(
                &mut self.nodes,
                Chunked {
                    chunks: Vec::new(),
                    bulk_slabs: vec![nodes_slab],
                    bulk_chunks: total_new_chunks,
                    ptrs: node_ptrs,
                    len: new_len,
                },
            );
            let old_metas = std::mem::replace(
                &mut self.metas,
                ChunkedMeta {
                    chunks: Vec::new(),
                    bulk_slabs: vec![metas_slab],
                    bulk_chunks: total_new_chunks,
                    ptrs: meta_ptrs,
                    len: new_len,
                },
            );
            let old_wide = std::mem::replace(&mut self.wide, new_wide);
            self.evict_start_ie = p_aligned;
            let old_garbage: Box<dyn std::any::Any + Send> = Box::new((old_nodes, old_metas, old_wide));
            Some((remap, p, p_aligned, old_garbage))
        }
    }

    /// Drop the nodes read so far if an unsplit arena in a file has grown past
    /// `SEED_RESIDENT`, for passes over all constants.
    #[inline]
    pub(crate) fn trim_nodes(&self) {
        const SEED_RESIDENT: usize = 300 << 20;
        if self.evict_start_ie == 0
            && self.is_file_backed()
            && resident_file_bytes().is_some_and(|bytes| bytes > SEED_RESIDENT)
        {
            self.evict_nodes_range(0, self.checkpoint());
        }
    }

    /// Evict completed expression nodes (when file-backed) in `[start_ie..end_ie)`.
    pub(crate) fn evict_nodes_range(&self, start_ie: usize, end_ie: usize) {
        #[cfg(target_os = "linux")]
        {
            if self.base.is_some() || start_ie >= end_ie {
                return;
            }
            const MADV_DONTNEED: i32 = 4;
            if let Some(s) = self.nodes.bulk_slabs.last()
                && s.file_backed
            {
                let base_ie = self.evict_start_ie;
                let s_ie = start_ie.max(base_ie);
                let limit = (self.nodes.bulk_chunks * CHUNK).min(self.nodes.len);
                let e_ie = end_ie.min(limit);
                if e_ie > s_ie {
                    let lo = ((s_ie - base_ie) * 8).next_multiple_of(4096);
                    let hi = ((e_ie - base_ie) * 8) & !4095;
                    let q_bytes = s.bytes.saturating_sub(s.file_offset);
                    if hi > lo && hi <= q_bytes {
                        unsafe {
                            let _ = madvise(
                                s.ptr.add(s.file_offset + lo) as *mut std::ffi::c_void,
                                hi - lo,
                                MADV_DONTNEED,
                            );
                        }
                    }
                }
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (start_ie, end_ie);
    }

    /// Evict completed expression nodes (when file-backed) and lazily-recomputable
    /// metadata pages in `[start_ie..end_ie)` from the process RSS.
    pub(crate) fn evict_checked_range(&self, start_ie: usize, end_ie: usize) {
        self.evict_nodes_range(start_ie, end_ie);
        #[cfg(target_os = "linux")]
        {
            if self.base.is_some() || start_ie >= end_ie {
                return;
            }
            const MADV_DONTNEED: i32 = 4;
            if let Some(s) = self.metas.bulk_slabs.last()
                && s.evictable
            {
                let base_ie = self.evict_start_ie;
                let s_ie = start_ie.max(base_ie);
                let limit = (self.metas.bulk_chunks * CHUNK).min(self.metas.len);
                let e_ie = end_ie.min(limit);
                if e_ie > s_ie {
                    let lo = ((s_ie - base_ie) * 4).next_multiple_of(4096);
                    let hi = ((e_ie - base_ie) * 4) & !4095;
                    let q_bytes = s.bytes.saturating_sub(s.file_offset);
                    if hi > lo && hi <= q_bytes {
                        unsafe {
                            let _ = madvise(
                                s.ptr.add(s.file_offset + lo) as *mut std::ffi::c_void,
                                hi - lo,
                                MADV_DONTNEED,
                            );
                        }
                    }
                }
            }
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
            // Most inductives make some fifty nodes; a table that outgrows
            // that is soon a large one.
            let len = self.slots.len();
            self.rebuild(if len < 1 << 12 { (len * 4).max(1 << 8) } else { len * 2 });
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
    fn combine_meta(a: u32, b: u32) -> u32 {
        ((a | b) & COMBINE_OR_MASK) | META_READY_BIT
    }

    /// The metadata of a binder's body, seen from outside the binder.
    #[inline(always)]
    fn under_binder_meta(m: u32) -> u32 {
        // The overflow bit is next above the mask: it stays, and shifts into
        // the mask's top bit as well. A deep bvar becomes shallower under
        // each binder, so that conservative bit eventually marks bvar 0 when
        // the deep variable reaches the binder.
        const _: () = assert!(BVAR_MASK_OVERFLOW == BVAR_MASK_ALL + 1);
        (m & BVAR_MASK_ALL_BITS) >> 1
            | (m & (BVAR_MASK_OVERFLOW | HAS_LOCAL_BIT | UNIV_PARAM_BIT))
            | META_READY_BIT
    }

    #[inline(always)]
    fn leaf_meta(node: &Node) -> Option<u32> {
        let m = match node {
            Node::Bvar(index) => {
                let idx = *index;
                let mask = if idx < BVAR_MASK_BITS {
                    1u32 << idx
                } else {
                    BVAR_MASK_OVERFLOW
                };
                mask | IS_BVAR_BIT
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
            Node::Nat(_) | Node::String(_) | Node::ByteArray(_) | Node::ErasedProof => 0,
            _ => return None,
        };
        Some(m | META_READY_BIT)
    }

    #[inline]
    fn compute_meta(&self, node: &Node) -> u32 {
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
            Node::Proj(_, _, a) => (self.meta_of(*a) & !IS_BVAR_BIT) | META_READY_BIT,
            _ => unreachable!(),
        }
    }

    /// A node's metadata from its children's, if they are all computed
    /// (always for leaves); `None` otherwise.
    #[inline(always)]
    fn ready_meta(&self, node: &Node) -> Option<u32> {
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
                ((ma & META_READY_BIT) != 0).then_some(ma & !IS_BVAR_BIT)
            }
            _ => unreachable!(),
        }
    }

    /// [`Self::ready_meta`] of the node with packed word `word` in `nodes`.
    #[inline(always)]
    fn ready_meta_word(&self, word: u64) -> Option<u32> {
        let meta = |id: ExprId| self.metas.slot(id.index()).load(Ordering::Relaxed);
        if let Some((a, b)) = super::packed::as_app(word) {
            let (ma, mb) = (meta(a), meta(b));
            return (((ma & mb) & META_READY_BIT) != 0).then(|| Self::combine_meta(ma, mb));
        }
        self.ready_meta(&unpack(word, &self.wide))
    }

    /// Lazily compute and memoize metadata for `root` inside a base arena
    /// (`self.base.is_none()`). Thread-safe under concurrent readers: every
    /// thread computes the exact same deterministic `u32` and stores it with
    /// `Relaxed` ordering.
    #[cold]
    #[inline(never)]
    fn ensure_base_meta(&self, root: ExprId) -> u32 {
        debug_assert!(self.base.is_none());
        let root_idx = root.index();
        // Fast path when immediate children are already computed (no stack push).
        if let Some(m) = self.ready_meta_word(*self.nodes.get(root_idx)) {
            self.metas.slot(root_idx).store(m, Ordering::Relaxed);
            return m;
        }
        let mut root_meta = 0u32;
        META_STACK.with(|cell| {
            let mut stack = cell.borrow_mut();
            loop {
                stack.clear();
                stack.push((root, false));
                while let Some((id, expanded)) = stack.pop() {
                    let idx = id.index();
                    if expanded {
                        if let Some(m) = self.ready_meta(&self.node_at(idx)) {
                            self.metas.slot(idx).store(m, Ordering::Relaxed);
                            if idx == root_idx {
                                root_meta = m;
                            }
                            continue;
                        }
                        // A child's metadata page was concurrently evicted; re-expand.
                        stack.push((id, false));
                        continue;
                    }
                    let existing = self.metas.slot(idx).load(Ordering::Relaxed);
                    if (existing & META_READY_BIT) != 0 {
                        if idx == root_idx {
                            root_meta = existing;
                        }
                        continue;
                    }
                    let node = self.node_at(idx);
                    if let Some(m) = Self::leaf_meta(&node) {
                        self.metas.slot(idx).store(m, Ordering::Relaxed);
                        if idx == root_idx {
                            root_meta = m;
                        }
                        continue;
                    }
                    stack.push((id, true));
                    match node {
                        Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                            if (self.metas.slot(b.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((b, false));
                            }
                            if (self.metas.slot(a.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((a, false));
                            }
                        }
                        Node::Let(a, b, c) => {
                            if (self.metas.slot(c.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((c, false));
                            }
                            if (self.metas.slot(b.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((b, false));
                            }
                            if (self.metas.slot(a.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((a, false));
                            }
                        }
                        Node::Proj(_, _, a) => {
                            if (self.metas.slot(a.index()).load(Ordering::Relaxed)
                                & META_READY_BIT)
                                == 0
                            {
                                stack.push((a, false));
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                if (root_meta & META_READY_BIT) != 0 {
                    break;
                }
            }
        });
        root_meta
    }

    pub(crate) fn fill_base_metas(&self, slice: usize, slices: usize) {
        if self.base.is_some() || !self.unindexed || slice >= slices {
            return;
        }
        let len = self.metas.len;
        let (width, extra) = (len / slices, len % slices);
        let start = width * slice + slice.min(extra);
        let end = start + width + usize::from(slice < extra);
        self.fill_base_metas_range(start, end);
    }

    /// Compute metadata in parallel across `start..end` using a sliding
    /// wavefront of 64K-node tiles so children in earlier tiles are almost
    /// always ready before later tiles reach them.
    pub(crate) fn fill_base_metas_parallel(&self, start: usize, end: usize) {
        if self.base.is_some() || !self.unindexed {
            return;
        }
        let end = end.min(self.metas.len);
        let len = end.saturating_sub(start);
        if len < 393_216 {
            self.fill_base_metas_range(start, end);
            return;
        }
        self.populate_metas_parallel(start, end);
        // Pre-fill the prelude sequentially so early tiles are ready before
        // workers fan out, then run a lock-free parallel pass that defers any
        // cross-tile unready child rather than recursing across threads.
        let prelude_end = (start + 262_144).min(end);
        self.fill_base_metas_range(start, prelude_end);
        let par_start = prelude_end;
        let par_len = end - par_start;
        const TILE: usize = 65_536;
        let total_tiles = par_len.div_ceil(TILE);
        let workers = std::thread::available_parallelism()
            .map_or(1, |p| p.get())
            .min(8)
            .min(total_tiles);
        if workers <= 1 {
            self.fill_base_metas_range(par_start, end);
            return;
        }
        let next_tile = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let next_tile = &next_tile;
                scope.spawn(move || loop {
                    let t = next_tile.fetch_add(1, Ordering::Relaxed);
                    if t >= total_tiles {
                        break;
                    }
                    let lo = par_start + t * TILE;
                    let hi = (lo + TILE).min(end);
                    self.fill_base_metas_range(lo, hi);
                });
            }
        });
    }

    /// The whole pages of anonymous metadata covering `start..end`, if any.
    #[cfg(target_os = "linux")]
    fn anon_metas_pages(&self, start: usize, end: usize) -> Option<(usize, usize)> {
        let slab = self.metas.bulk_slabs.last()?;
        if self.base.is_some()
            || slab.file_backed
            || end > contiguous_prefix(&self.metas.ptrs, self.metas.len)
        {
            return None;
        }
        let base = self.metas.ptrs[0] as usize;
        let lo = (base + start * 4).next_multiple_of(4096);
        let hi = (base + end * 4) & !4095;
        (hi > lo).then_some((lo, hi))
    }

    /// [`Self::fill_base_metas_range`] for a proof about to be checked: its
    /// metadata pages are made writable first when there are several, for
    /// the reason [`Self::populate_metas_parallel`] gives.
    pub(crate) fn fill_proof_metas(&self, start: usize, end: usize) {
        #[cfg(target_os = "linux")]
        if end.saturating_sub(start) >= 2048
            && let Some((lo, hi)) = self.anon_metas_pages(start, end)
        {
            const MADV_POPULATE_WRITE: i32 = 23;
            unsafe {
                let _ = madvise(lo as *mut std::ffi::c_void, hi - lo, MADV_POPULATE_WRITE);
            }
        }
        self.fill_base_metas_range(start, end);
    }

    /// Make the anonymous metadata pages of `start..end` writable before the
    /// fill. The fill reads a slot before writing it, so an untouched page
    /// would first map the (huge) zero page and then take a copy-on-write
    /// fault, which also loses the huge page.
    fn populate_metas_parallel(&self, start: usize, end: usize) {
        #[cfg(target_os = "linux")]
        {
            const MADV_POPULATE_WRITE: i32 = 23;
            let Some((lo, hi)) = self.anon_metas_pages(start, end) else { return };
            let workers = std::thread::available_parallelism().map_or(1, |p| p.get()).min(8);
            let step = ((hi - lo).div_ceil(workers)).next_multiple_of(2 << 20);
            std::thread::scope(|scope| {
                let mut a = lo;
                while a < hi {
                    let b = (a + step).min(hi);
                    scope.spawn(move || unsafe {
                        let _ = madvise(a as *mut std::ffi::c_void, b - a, MADV_POPULATE_WRITE);
                    });
                    a = b;
                }
            });
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (start, end);
    }

    /// Compute metadata linearly over `start..end` of an unindexed base arena.
    pub(crate) fn fill_base_metas_range(&self, start: usize, end: usize) {
        if self.base.is_some() || !self.unindexed {
            return;
        }
        let end = end.min(self.metas.len);
        if start >= end {
            return;
        }
        const ID_MASK: u64 = (1 << 31) - 1;
        let flat_len = contiguous_prefix(&self.nodes.ptrs, self.metas.len)
            .min(contiguous_prefix(&self.metas.ptrs, self.metas.len));
        if end <= flat_len {
            let n_base = self.nodes.ptrs[0];
            let m_base = self.metas.ptrs[0];
            for idx in start..end {
                // Computed before or not: a node's metadata never changes.
                let slot = unsafe { &*m_base.add(idx) };
                let word = unsafe { *n_base.add(idx) };
                let tag = word >> 62;
                if tag < 3 {
                    let a = ((word >> 31) & ID_MASK) as usize - 1;
                    let b = (word & ID_MASK) as usize - 1;
                    let ma = unsafe { (*m_base.add(a)).load(Ordering::Relaxed) };
                    let mb = unsafe { (*m_base.add(b)).load(Ordering::Relaxed) };
                    if ((ma & mb) & META_READY_BIT) != 0 {
                        let m = if tag == 0 {
                            Self::combine_meta(ma, mb)
                        } else {
                            Self::combine_meta(ma, Self::under_binder_meta(mb))
                        };
                        slot.store(m, Ordering::Relaxed);
                    } else {
                        self.ensure_base_meta(ExprId::from_index(idx));
                    }
                } else {
                    match self.ready_meta(&unpack(word, &self.wide)) {
                        Some(m) => slot.store(m, Ordering::Relaxed),
                        None => {
                            self.ensure_base_meta(ExprId::from_index(idx));
                        }
                    }
                }
            }
            return;
        }
        let meta_ptrs = self.metas.ptrs.as_ptr();
        let node_ptrs = self.nodes.ptrs.as_ptr();
        let load_meta = |idx: usize| -> u32 {
            unsafe {
                let chunk = *meta_ptrs.add(idx >> CHUNK_BITS);
                (*chunk.add(idx & (CHUNK - 1))).load(Ordering::Relaxed)
            }
        };
        let mut idx = start;
        while idx < end {
            let c = idx >> CHUNK_BITS;
            let off_start = idx & (CHUNK - 1);
            let chunk_end = ((c + 1) << CHUNK_BITS).min(end);
            let n_ptr = unsafe { *node_ptrs.add(c) };
            let m_ptr = unsafe { *meta_ptrs.add(c) };
            let mut off = off_start;
            let off_end = chunk_end - (c << CHUNK_BITS);
            while off < off_end {
                let slot = unsafe { &*m_ptr.add(off) };
                if (slot.load(Ordering::Relaxed) & META_READY_BIT) == 0 {
                    let word = unsafe { *n_ptr.add(off) };
                    let tag = word >> 62;
                    if tag < 3 {
                        let a = ((word >> 31) & ID_MASK) as usize - 1;
                        let b = (word & ID_MASK) as usize - 1;
                        let ma = load_meta(a);
                        let mb = load_meta(b);
                        if ((ma & mb) & META_READY_BIT) != 0 {
                            let m = if tag == 0 {
                                Self::combine_meta(ma, mb)
                            } else {
                                Self::combine_meta(ma, Self::under_binder_meta(mb))
                            };
                            slot.store(m, Ordering::Relaxed);
                        } else {
                            self.ensure_base_meta(ExprId::from_index((c << CHUNK_BITS) + off));
                        }
                    } else {
                        match self.ready_meta(&unpack(word, &self.wide)) {
                            Some(m) => slot.store(m, Ordering::Relaxed),
                            None => {
                                self.ensure_base_meta(ExprId::from_index((c << CHUNK_BITS) + off));
                            }
                        }
                    }
                }
                off += 1;
            }
            idx = chunk_end;
        }
    }

    #[inline(always)]
    pub(crate) fn meta_of(&self, id: ExprId) -> u32 {
        let index = id.index();
        if index < self.base_flat_len {
            let m = unsafe { (*self.base_meta_flat.add(index)).load(Ordering::Relaxed) };
            if (m & META_READY_BIT) != 0 {
                return m;
            }
        }
        self.meta_of_cold(id)
    }

    #[inline(never)]
    fn meta_of_cold(&self, id: ExprId) -> u32 {
        let index = id.index();
        if index < self.base_len {
            let m = unsafe {
                let chunk = *self.base_meta_ptrs.add(index >> CHUNK_BITS);
                (*chunk.add(index & (CHUNK - 1))).load(Ordering::Relaxed)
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
        let mut stack = Vec::with_capacity(16);
        stack.push((a, b));
        let mut seen: crate::hash::HashSet<(ExprId, ExprId)> = crate::hash::HashSet::default();
        let mut steps = 0usize;
        while let Some((x, y)) = stack.pop() {
            if x == y {
                continue;
            }
            steps += 1;
            // Small comparisons cost less than remembering their pairs.
            if steps > 256 && !seen.insert((x, y)) {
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
                (Node::ByteArray(b1), Node::ByteArray(b2)) => {
                    if b1 != b2 && b1.as_bytes() != b2.as_bytes() {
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
            let none_indexed = size <= self.temp_start && self.reserved == 0;
            if self.unindexed || self.slots.is_empty() || none_indexed {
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
        self.base_flat_len = 0;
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
        } else {
            self.get_cold(id)
        }
    }

    #[cold]
    #[inline(never)]
    fn get_cold(&self, id: ExprId) -> Node {
        let index = id.index();
        if index < self.base_len {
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
        } else {
            self.word_cold(id)
        }
    }

    #[inline(never)]
    fn word_cold(&self, id: ExprId) -> u64 {
        let index = id.index();
        if index < self.base_len {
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

    /// A Pi's domain and body, if `id` is one.
    #[inline(always)]
    pub(crate) fn pi(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        super::packed::as_pi(self.word(id))
    }

    /// Unpack an already-loaded packed word from this arena (base or overlay).
    #[inline(always)]
    pub(crate) fn unpack_word(&self, id: ExprId, word: u64) -> Node {
        let index = id.index();
        if index < self.base_len {
            // SAFETY: as in `get`.
            unsafe { unpack(word, &*self.base_wide) }
        } else {
            self.get(id)
        }
    }

    /// Exact loose-bvar bitmask for indices `0..BVAR_MASK_BITS`, with
    /// `BVAR_MASK_OVERFLOW` set if any loose bvar `>= BVAR_MASK_BITS` may occur.
    #[inline]
    pub(crate) fn bvar_mask(&self, id: ExprId) -> u32 {
        self.meta_of(id) & BVAR_MASK_ALL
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
        let meta = self.meta_of(id);
        if (meta & BVAR_MASK_OVERFLOW) != 0 {
            return Some(usize::MAX);
        }
        let mask = meta & BVAR_MASK_ALL;
        if mask == 0 {
            None
        } else {
            Some((31 - mask.leading_zeros()) as usize)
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

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn a_buffer_in_a_file_keeps_its_bytes() {
        let bytes = |salt: usize| -> Vec<u8> {
            (0..(3 << 20) + 123).map(|n| (n * 31 / 7 + n / 4096 + salt) as u8).collect()
        };
        let buffers = [bytes(0), bytes(1), vec![7; 100]];
        // SAFETY: the buffers are only read until they are freed.
        let moved = unsafe {
            move_to_file(&[&raw const buffers[0][..], &raw const buffers[1][..], &raw const buffers[2][..]])
        };
        for _ in 0..2 {
            // SAFETY: as above.
            unsafe { moved.evict() };
            assert!(buffers[0] == bytes(0) && buffers[1] == bytes(1) && buffers[2] == [7; 100]);
        }
    }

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

    #[test]
    fn compact_remap_matches_linear_scan() {
        let n = 500usize;
        let p_aligned = 256u32;
        let mut bits = vec![0u64; n.div_ceil(64)];
        // Mix all-0 word, all-1 word, alternating bits, and trailing partial word.
        bits[1] = u64::MAX;
        bits[2] = 0xAAAA_5555_0F0F_F0F0;
        bits[4] = 0x1234_5678_9ABC_DEF0;
        bits[7] = (1u64 << 0) | (1u64 << 19) | (1u64 << 51);
        let mut cum = Vec::with_capacity(bits.len());
        let mut acc = 0u32;
        for &w in &bits {
            cum.push(acc);
            acc += w.count_ones();
        }
        let p = acc as usize;
        let remap = CompactRemap {
            bits: bits.clone(),
            cum,
            p_aligned,
            n,
            p,
        };
        let mut next_p = 1u32;
        let mut next_q = p_aligned + 1;
        for i in 0..n {
            let is_p = ((bits[i >> 6] >> (i & 63)) & 1) != 0;
            let expected = if is_p {
                let d = next_p;
                next_p += 1;
                d
            } else {
                let d = next_q;
                next_q += 1;
                d
            };
            assert_eq!(remap.map_raw(i), expected, "idx {i}");
            assert_eq!(remap.rank1(i) + remap.rank0(i), i);
        }
        assert_eq!(remap.rank1(n), p);
        assert_eq!(remap.rank0(n), n - p);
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
            "base_meta_bytes":base.metas.ptrs.len() * CHUNK * size_of::<AtomicU32>(),
            "base_index_bytes":base.slots.capacity() * size_of::<u64>(),
            "local_index_bytes":if self.base.is_some() { self.slots.capacity() * 8 } else { 0 },
            "overlay_bytes":self.overlay_nodes.capacity() * size_of::<Node>()
                + self.overlay_metas.capacity() * size_of::<u32>(),
        })
    }
}
