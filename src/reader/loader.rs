//! Shared high-throughput loader backend used by both the parallel NDJSON
//! loader and the Susz 1 binary loader.
//!
//! Centralizes format-agnostic infrastructure so optimizations apply once to
//! every input format:
//! - Zero-copy [`MappedFile`] / [`FileBytes`] (`mmap` + `MADV_SEQUENTIAL`)
//! - THP-backed [`RawNameSlab`] + parallel 32-shard [`resolve_names_parallel`]
//!   (interning only actually-referenced names, skipping unused binder names)
//! - Cached [`ParamsCache`] and [`Levels`] single/pair caches
//! - [`RawSimpleInductive`] + read-only parallel [`precheck_simple_inductive_ro`]
//!   + [`register_raw_simple_inductive`]
//! - Shared deferred declaration registration ([`register_fast_decl`])

use crate::{
    arena::{
        expr::{ExprId, Node},
        intern::{STR_SHARDS, StrSlabOwner, str_shard},
        interner::Arena,
        level::Univ,
        name::{Name, Params},
    },
    error::{Error, Result},
    hash::{HashMap, HashSet},
    kernel::{
        Kernel,
        inductive::{InductiveFlags, SimpleInductive, SimpleRecursor},
    },
};
use std::{
    ops::Deref,
    sync::atomic::{AtomicU8, AtomicUsize, Ordering},
};

#[cfg(unix)]
use std::{fs::File, os::unix::io::AsRawFd};

#[cfg(unix)]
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
    fn sysconf(name: i32) -> i64;
}

/// Page size for aligning `MADV_DONTNEED` ranges (process-wide, cached).
#[cfg(unix)]
fn page_size() -> usize {
    static PAGE_SIZE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *PAGE_SIZE.get_or_init(|| {
        // _SC_PAGESIZE on Linux/glibc and musl.
        let n = unsafe { sysconf(30) };
        if n > 0 { n as usize } else { 4096 }
    })
}

/// `MADV_DONTNEED` the page-aligned interior of `ptr..ptr + length`;
/// boundary pages are left resident (see `MappedFile::release_range`).
#[cfg(unix)]
pub(crate) fn madvise_dontneed(ptr: *const u8, length: usize) {
    const MADV_DONTNEED: i32 = 4;
    let page = page_size();
    let begin = ptr as usize;
    let end = begin + length;
    let aligned_start = begin.div_ceil(page) * page;
    let aligned_end = end / page * page;
    if aligned_end > aligned_start {
        let bytes = aligned_end - aligned_start;
        #[cfg(feature = "attribution")]
        let before = crate::attribution::detailed()
            .then(|| crate::residency::present(aligned_start, bytes));
        let _rc = unsafe {
            madvise(aligned_start as *mut std::ffi::c_void, bytes, MADV_DONTNEED)
        };
        #[cfg(feature = "attribution")]
        if let Some(resident) = before {
            let after = crate::residency::present(aligned_start, bytes);
            crate::attribution::memory(serde_json::json!({
                "event":"dontneed", "bytes":bytes, "rc":_rc,
                "before_resident_bytes":resident, "after_resident_bytes":after
            }));
        }
    }
}

/// `MADV_WILLNEED` the page-aligned span covering `ptr..ptr + length` so the OS
/// queues asynchronous readahead for cold-cache file scans.
#[cfg(unix)]
pub(crate) fn madvise_willneed(ptr: *const u8, length: usize) {
    const MADV_WILLNEED: i32 = 3;
    if length == 0 {
        return;
    }
    let page = page_size();
    let begin = ptr as usize;
    let aligned_start = begin & !(page - 1);
    let end = begin.saturating_add(length);
    let bytes = end - aligned_start;
    if bytes > 0 {
        unsafe {
            let _ = madvise(aligned_start as *mut std::ffi::c_void, bytes, MADV_WILLNEED);
        }
    }
}

/// Read-only `mmap`ped file with `MADV_SEQUENTIAL`.
#[cfg(unix)]
pub(crate) struct MappedFile {
    ptr: *mut u8,
    len: usize,
}

#[cfg(unix)]
unsafe impl Send for MappedFile {}
#[cfg(unix)]
unsafe impl Sync for MappedFile {}

#[cfg(unix)]
impl MappedFile {
    pub(crate) fn map(file: &File, file_len: u64) -> Option<Self> {
        const PROT_READ: i32 = 1;
        const MAP_PRIVATE: i32 = 2;
        const MADV_SEQUENTIAL: i32 = 2;
        let len = usize::try_from(file_len).ok()?;
        if len == 0 {
            return None;
        }
        #[cfg(feature = "attribution")]
        let map_start = std::time::Instant::now();
        let ptr = unsafe {
            mmap(
                std::ptr::null_mut(),
                len,
                PROT_READ,
                MAP_PRIVATE,
                file.as_raw_fd(),
                0,
            )
        };
        #[cfg(feature = "attribution")]
        crate::attribution::timed_map(map_start.elapsed().as_nanos() as u64);
        if ptr.is_null() || ptr as isize == -1 {
            return None;
        }
        unsafe {
            let _ = madvise(ptr, len, MADV_SEQUENTIAL);
        }
        #[cfg(feature = "attribution")]
        crate::attribution::mapping(len, true);
        Some(Self {
            ptr: ptr as *mut u8,
            len,
        })
    }

    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    /// Drop resident pages wholly inside `start..start + length` via
    /// `MADV_DONTNEED`. The range is shrunk to page boundaries strictly
    /// inside the requested span, so pages shared with adjacent ranges
    /// (still being read by other workers) are never released. Re-access
    /// simply re-faults the pages from the file, so this is always safe
    /// for our read-only private mappings; it only costs a re-read.
    pub(crate) fn release_range(&self, start: usize, length: usize) {
        let base = self.ptr as usize;
        let begin = base + start.min(self.len);
        let end = (base + start.saturating_add(length)).min(base + self.len);
        madvise_dontneed(begin as *const u8, end - begin);
    }
}

#[cfg(unix)]
impl Drop for MappedFile {
    fn drop(&mut self) {
        unsafe {
            let _ = munmap(self.ptr as *mut std::ffi::c_void, self.len);
            #[cfg(feature = "attribution")]
            crate::attribution::mapping(self.len, false);
        }
    }
}

/// Owned or zero-copy `mmap`ped byte buffer for binary loaders (`Susz`).
pub(crate) enum FileBytes {
    Owned(Vec<u8>),
    #[cfg(unix)]
    Mapped(MappedFile),
}

impl FileBytes {
    /// Release resident mapped pages inside the range (see
    /// [`MappedFile::release_range`]); a no-op for owned buffers.
    #[cfg(unix)]
    pub(crate) fn release_range(&self, start: usize, length: usize) {
        if let FileBytes::Mapped(m) = self {
            m.release_range(start, length);
        }
    }

    /// Base pointer when the bytes are an `mmap` (for `madvise_dontneed`
    /// on sub-ranges decoded in parallel), else `None`.
    #[cfg(unix)]
    pub(crate) fn mapped_ptr(&self) -> Option<*const u8> {
        match self {
            FileBytes::Mapped(m) => Some(m.as_slice().as_ptr()),
            FileBytes::Owned(_) => None,
        }
    }
}

impl Deref for FileBytes {
    type Target = [u8];

    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            FileBytes::Owned(v) => v.as_slice(),
            #[cfg(unix)]
            FileBytes::Mapped(m) => m.as_slice(),
        }
    }
}

impl From<Vec<u8>> for FileBytes {
    fn from(v: Vec<u8>) -> Self {
        FileBytes::Owned(v)
    }
}

/// Compact raw name node (16 bytes, `Copy`).
///
/// - String segment: `len != u32::MAX`, slice `&name_slabs[slab][off_or_num..off_or_num + len]`
/// - Numeric segment: `len == u32::MAX`, full `u64` stored as `off_or_num | (slab << 32)`
#[derive(Clone, Copy)]
pub(crate) struct CompactRawName {
    pub(crate) parent: u32,
    pub(crate) off_or_num: u32,
    pub(crate) len: u32,
    pub(crate) slab: u32,
}

impl CompactRawName {
    pub(crate) const ANON: Self = Self {
        parent: 0,
        off_or_num: 0,
        len: 0,
        slab: 0,
    };

    #[inline(always)]
    pub(crate) fn str_seg(parent: u32, off: u32, len: u32, slab: u32) -> Self {
        Self {
            parent,
            off_or_num: off,
            len,
            slab,
        }
    }

    #[inline(always)]
    pub(crate) fn num_seg(parent: u32, num: u64) -> Self {
        Self {
            parent,
            off_or_num: num as u32,
            len: u32::MAX,
            slab: (num >> 32) as u32,
        }
    }
}

/// THP-advised anonymous `mmap` array for [`CompactRawName`] (eliminates 4 KiB
/// page-fault overhead on multi-million-entry name tables).
pub(crate) struct RawNameSlab {
    #[cfg(unix)]
    ptr: *mut CompactRawName,
    #[cfg(unix)]
    len: usize,
    #[cfg(unix)]
    bytes: usize,
    #[cfg(not(unix))]
    vec: Vec<CompactRawName>,
}

unsafe impl Send for RawNameSlab {}
unsafe impl Sync for RawNameSlab {}

impl RawNameSlab {
    pub(crate) fn alloc(len: usize) -> Option<Self> {
        #[cfg(unix)]
        {
            const PROT_READ: i32 = 1;
            const PROT_WRITE: i32 = 2;
            const MAP_PRIVATE: i32 = 2;
            const MAP_ANONYMOUS: i32 = 0x20;
            #[cfg(target_os = "linux")]
            const MADV_HUGEPAGE: i32 = 14;
            let raw_bytes = len
                .checked_mul(std::mem::size_of::<CompactRawName>())?
                .max(4096);
            let bytes = if raw_bytes >= (2 << 20) {
                (raw_bytes + (2 << 20) - 1) & !((2 << 20) - 1)
            } else {
                (raw_bytes + 4095) & !4095
            };
            let ptr = unsafe {
                mmap(
                    std::ptr::null_mut(),
                    bytes,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            if ptr.is_null() || ptr as isize == -1 {
                return None;
            }
            #[cfg(target_os = "linux")]
            if bytes >= (2 << 20) {
                unsafe {
                    let _ = madvise(ptr, bytes, MADV_HUGEPAGE);
                }
            }
            Some(Self {
                ptr: ptr as *mut CompactRawName,
                len,
                bytes,
            })
        }
        #[cfg(not(unix))]
        {
            Some(Self {
                vec: vec![CompactRawName::ANON; len],
            })
        }
    }

    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[CompactRawName] {
        #[cfg(unix)]
        unsafe {
            std::slice::from_raw_parts(self.ptr, self.len)
        }
        #[cfg(not(unix))]
        self.vec.as_slice()
    }

    #[inline(always)]
    pub(crate) unsafe fn write(&self, idx: usize, val: CompactRawName) {
        #[cfg(unix)]
        {
            debug_assert!(idx < self.len);
            unsafe {
                self.ptr.add(idx).write(val);
            }
        }
        #[cfg(not(unix))]
        {
            debug_assert!(idx < self.vec.len());
            unsafe {
                (self.vec.as_ptr() as *mut CompactRawName)
                    .add(idx)
                    .write(val);
            }
        }
    }
}

#[cfg(unix)]
impl Drop for RawNameSlab {
    fn drop(&mut self) {
        unsafe {
            let _ = munmap(self.ptr as *mut std::ffi::c_void, self.bytes);
        }
    }
}

#[inline(always)]
fn push_u32_ascii(buf: &mut Vec<u8>, mut n: u32) {
    let mut tmp = [0u8; 10];
    let mut i = tmp.len();
    loop {
        i -= 1;
        tmp[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    buf.extend_from_slice(&tmp[i..]);
}

#[cold]
fn push_u64_ascii(buf: &mut Vec<u8>, mut n: u64) {
    let mut tmp = [0u8; 20];
    let mut i = tmp.len();
    loop {
        i -= 1;
        tmp[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    buf.extend_from_slice(&tmp[i..]);
}

/// The text of name `in_id`, into `out_buf`. `prefix` is the name whose text
/// `out_buf` starts with, and its length there: the names under one parent
/// mostly follow each other, and then only the last part is written again.
/// Start with `(u32::MAX, 0)`.
pub(crate) fn format_raw_name(
    in_id: u32,
    raw_names: &[CompactRawName],
    name_slabs: &[&[u8]],
    stack: &mut Vec<u32>,
    out_buf: &mut Vec<u8>,
    prefix: &mut (u32, usize),
) {
    if in_id == 0 {
        out_buf.clear();
        *prefix = (0, 0);
        return;
    }
    let last = raw_names[in_id as usize];
    if prefix.0 == last.parent {
        out_buf.truncate(prefix.1);
    } else {
        stack.clear();
        let mut cur = last.parent;
        while cur != 0 {
            stack.push(cur);
            cur = raw_names[cur as usize].parent;
        }
        out_buf.clear();
        for &id in stack.iter().rev() {
            push_name_part(raw_names[id as usize], name_slabs, out_buf);
        }
        *prefix = (last.parent, out_buf.len());
    }
    push_name_part(last, name_slabs, out_buf);
}

#[inline(always)]
fn push_name_part(r: CompactRawName, name_slabs: &[&[u8]], out_buf: &mut Vec<u8>) {
    if r.len == u32::MAX {
        out_buf.push(b'n');
        if r.slab == 0 {
            push_u32_ascii(out_buf, r.off_or_num);
        } else {
            let full = u64::from(r.off_or_num) | (u64::from(r.slab) << 32);
            push_u64_ascii(out_buf, full);
        }
        out_buf.push(b':');
    } else {
        let start = r.off_or_num as usize;
        let end = start + r.len as usize;
        let part = &name_slabs[r.slab as usize][start..end];
        out_buf.push(b's');
        push_u32_ascii(out_buf, r.len);
        out_buf.push(b':');
        out_buf.extend_from_slice(part);
    }
}

/// Format, deduplicate, and intern only the `needed` raw names across 32
/// independent shards in parallel.
///
/// Returns `(resolved_names, nat_names, max_name_raw_bound)`.
/// Only slots where `needed[id] != 0` are guaranteed to be initialized!
pub(crate) fn resolve_names_parallel(
    raw_names: &[CompactRawName],
    name_slabs: &[&[u8]],
    needed: &[AtomicU8],
    workers: usize,
) -> (Vec<Name>, HashSet<Name>, usize) {
    let total_in = raw_names.len();
    let fresh = Name::interner_is_fresh();

    struct WorkerFormatted {
        buckets: [Vec<(u32, &'static str)>; STR_SHARDS],
        slabs: Vec<Vec<u8>>,
    }

    let n_workers = workers.min(24).max(1);
    let mut formatted: Vec<Option<WorkerFormatted>> = (0..n_workers).map(|_| None).collect();

    std::thread::scope(|scope| {
        for (w, slot) in formatted.iter_mut().enumerate() {
            let start = (total_in * w) / n_workers;
            let end = (total_in * (w + 1)) / n_workers;
            scope.spawn(move || {
                crate::sampler::register();
                let mut buckets: [Vec<(u32, &'static str)>; STR_SHARDS] =
                    std::array::from_fn(|_| Vec::new());
                let mut slabs: Vec<Vec<u8>> = Vec::new();
                let mut cur: Vec<u8> = Vec::with_capacity(1 << 20);
                let mut stack: Vec<u32> = Vec::with_capacity(16);
                let mut buf: Vec<u8> = Vec::with_capacity(128);
                let mut prefix = (u32::MAX, 0);

                for id in start..end {
                    if needed[id].load(Ordering::Relaxed) == 0 {
                        continue;
                    }
                    let s: &'static str = if id == 0 {
                        ""
                    } else {
                        format_raw_name(
                            id as u32,
                            raw_names,
                            name_slabs,
                            &mut stack,
                            &mut buf,
                            &mut prefix,
                        );
                        let blen = buf.len();
                        if blen == 0 {
                            ""
                        } else if blen > (1 << 19) {
                            let owned = buf.clone();
                            let ptr = owned.as_ptr();
                            slabs.push(owned);
                            unsafe {
                                std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, blen))
                            }
                        } else {
                            if cur.len() + blen > cur.capacity() {
                                let full = std::mem::replace(&mut cur, Vec::with_capacity(1 << 20));
                                slabs.push(full);
                            }
                            let off = cur.len();
                            cur.extend_from_slice(&buf);
                            let ptr = unsafe { cur.as_ptr().add(off) };
                            unsafe {
                                std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, blen))
                            }
                        }
                    };
                    let sh = str_shard(s);
                    buckets[sh].push((id as u32, s));
                }
                if !cur.is_empty() {
                    slabs.push(cur);
                }
                *slot = Some(WorkerFormatted { buckets, slabs });
            });
        }
    });

    if !fresh {
        let mut resolved = vec![Name::from_raw(0); total_in];
        let mut nat_names = HashSet::default();
        let mut max_raw = 0usize;
        for wf in formatted.iter().flatten() {
            for b in &wf.buckets {
                for &(in_id, s) in b {
                    let n = Name::new(s);
                    resolved[in_id as usize] = n;
                    max_raw = max_raw.max(n.raw() as usize + 1);
                    if s.starts_with("s3:Nat") {
                        nat_names.insert(n);
                    }
                }
            }
        }
        return (resolved, nat_names, max_raw);
    }

    struct BuiltShard {
        map: HashMap<&'static str, u32>,
        values: Vec<&'static str>,
        mappings: Vec<(u32, u32)>,
        nat_locals: Vec<u32>,
    }
    let mut built_shards: Vec<Option<BuiltShard>> = (0..STR_SHARDS).map(|_| None).collect();
    let built_ptr = built_shards.as_mut_ptr() as usize;

    let next_shard = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..n_workers.min(STR_SHARDS) {
            let formatted = &formatted;
            let next_shard = &next_shard;
            scope.spawn(move || {
                crate::sampler::register();
                loop {
                    let sh = next_shard.fetch_add(1, Ordering::Relaxed);
                    if sh >= STR_SHARDS {
                        break;
                    }
                    let total_items: usize = formatted
                        .iter()
                        .flatten()
                        .map(|wf| wf.buckets[sh].len())
                        .sum();
                    let mut map: HashMap<&'static str, u32> =
                        HashMap::with_capacity_and_hasher(total_items, Default::default());
                    let mut values: Vec<&'static str> = Vec::with_capacity(total_items);
                    let mut mappings: Vec<(u32, u32)> = Vec::with_capacity(total_items);
                    let mut nat_locals: Vec<u32> = Vec::new();
                    for wf in formatted.iter().flatten() {
                        for &(in_id, s) in &wf.buckets[sh] {
                            let next_local = values.len() as u32;
                            match map.entry(s) {
                                std::collections::hash_map::Entry::Occupied(e) => {
                                    mappings.push((in_id, *e.get()));
                                }
                                std::collections::hash_map::Entry::Vacant(e) => {
                                    values.push(s);
                                    e.insert(next_local);
                                    if s.starts_with("s3:Nat") {
                                        nat_locals.push(next_local);
                                    }
                                    mappings.push((in_id, next_local));
                                }
                            }
                        }
                    }
                    unsafe {
                        *(built_ptr as *mut Option<BuiltShard>).add(sh) = Some(BuiltShard {
                            map,
                            values,
                            mappings,
                            nat_locals,
                        });
                    }
                }
            });
        }
    });

    let mut offsets = [0u32; STR_SHARDS];
    let mut total_unique = 0u32;
    for sh in 0..STR_SHARDS {
        offsets[sh] = total_unique;
        total_unique += built_shards[sh].as_ref().unwrap().values.len() as u32;
    }

    let mut all_values: Vec<&'static str> = Vec::with_capacity(total_unique as usize);
    unsafe {
        all_values.set_len(total_unique as usize);
    }
    let mut resolved: Vec<Name> = Vec::with_capacity(total_in);
    unsafe {
        resolved.set_len(total_in);
    }
    let values_ptr = all_values.as_mut_ptr() as usize;
    let resolved_ptr = resolved.as_mut_ptr() as usize;

    let next_shard = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..n_workers.min(STR_SHARDS) {
            let next_shard = &next_shard;
            scope.spawn(move || {
                crate::sampler::register();
                loop {
                    let sh = next_shard.fetch_add(1, Ordering::Relaxed);
                    if sh >= STR_SHARDS {
                        break;
                    }
                    let base = offsets[sh];
                    let bs = unsafe {
                        (&mut *(built_ptr as *mut Option<BuiltShard>).add(sh))
                            .as_mut()
                            .unwrap()
                    };
                    if base != 0 {
                        for v in bs.map.values_mut() {
                            *v += base;
                        }
                    }
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            bs.values.as_ptr(),
                            (values_ptr as *mut &'static str).add(base as usize),
                            bs.values.len(),
                        );
                    }
                    for &(in_id, local_id) in &bs.mappings {
                        unsafe {
                            *(resolved_ptr as *mut Name).add(in_id as usize) =
                                Name::from_raw(base + local_id);
                        }
                    }
                }
            });
        }
    });

    let mut nat_names = HashSet::default();
    let shards_array: Box<[HashMap<&'static str, u32>; STR_SHARDS]> =
        Box::new(std::array::from_fn(|sh| {
            let bs = built_shards[sh].take().unwrap();
            let base = offsets[sh];
            for local in bs.nat_locals {
                nat_names.insert(Name::from_raw(base + local));
            }
            bs.map
        }));
    let slabs: Vec<StrSlabOwner> = formatted
        .into_iter()
        .flatten()
        .map(|wf| StrSlabOwner { chunks: wf.slabs })
        .collect();
    Name::install_parallel_shards(shards_array, all_values, slabs);
    (resolved, nat_names, total_unique as usize)
}

/// Fast 0/1/2-element cached `Params` resolver keyed by raw export name IDs.
pub(crate) struct ParamsCache {
    buf: Vec<Name>,
    cache_1: HashMap<u32, Params>,
    cache_2: HashMap<(u32, u32), Params>,
    last_1: (u32, Params),
}

impl ParamsCache {
    pub(crate) fn new() -> Self {
        Self {
            buf: Vec::with_capacity(8),
            cache_1: HashMap::default(),
            cache_2: HashMap::default(),
            last_1: (u32::MAX, Params::EMPTY),
        }
    }

    #[inline(always)]
    pub(crate) fn resolve_slice(&mut self, ids: &[u32], resolved_names: &[Name]) -> Params {
        match ids {
            [] => Params::EMPTY,
            &[n0] => {
                if n0 == self.last_1.0 {
                    return self.last_1.1;
                }
                let p = *self
                    .cache_1
                    .entry(n0)
                    .or_insert_with(|| Params::from_names(&[resolved_names[n0 as usize]]));
                self.last_1 = (n0, p);
                p
            }
            &[n0, n1] => *self.cache_2.entry((n0, n1)).or_insert_with(|| {
                Params::from_names(&[resolved_names[n0 as usize], resolved_names[n1 as usize]])
            }),
            slice => {
                self.buf.clear();
                for &n in slice {
                    self.buf.push(resolved_names[n as usize]);
                }
                Params::from_names(self.buf.as_slice())
            }
        }
    }
}

/// Pre-parsed simple inductive with raw `u32` export indices + optional
/// parallel-precomputed `(sort_level, any_recursive, k_empty)` metadata.
pub(crate) struct RawSimpleInductive {
    pub(crate) name: u32,
    pub(crate) num_params: usize,
    pub(crate) num_indices: usize,
    pub(crate) params: Vec<u32>,
    pub(crate) ty: u32,
    pub(crate) constructors: Vec<(u32, u32, usize)>,
    pub(crate) rec_name: u32,
    pub(crate) rec_params: Vec<u32>,
    pub(crate) rec_ty: u32,
    pub(crate) rec_k: bool,
    pub(crate) rec_rules: Vec<(u32, u32, usize)>,
    pub(crate) flags: Option<InductiveFlags>,
    pub(crate) is_unsafe: bool,
    pub(crate) prechecked: Option<(Univ, bool, bool)>,
}

/// Read-only parallel precheck of a [`RawSimpleInductive`] against an immutable
/// `Arena` (walks `telescope` and constructor `mentions` without touching
/// `Kernel` or TLS string tables).
pub(crate) fn precheck_simple_inductive_ro(
    arena: &Arena,
    raw: &RawSimpleInductive,
    resolved_names: &[Name],
    domains_buf: &mut Vec<ExprId>,
    stack: &mut Vec<ExprId>,
    seen: &mut HashSet<ExprId>,
) -> Option<(Univ, bool, bool)> {
    let p = raw.num_params;
    let n = raw.num_indices;
    // Unsafe inductives are verified on the loading thread, where their names
    // can be marked unsafe before any other declaration is checked.
    if raw.is_unsafe {
        return None;
    }
    let m = raw.constructors.len();
    let expected_rules = if raw.flags.is_some_and(|f| !f.has_large_elim) {
        0
    } else {
        m
    };
    if raw.rec_rules.len() != expected_rules {
        return None;
    }
    if expected_rules == m {
        for (&(cn, _, cf), &(rn, _, rf)) in raw.constructors.iter().zip(raw.rec_rules.iter()) {
            if resolved_names[cn as usize] != resolved_names[rn as usize] || cf != rf {
                return None;
            }
        }
    }
    if let Some(flags) = raw.flags {
        if flags.has_projections && (m != 1 || n != 0 || flags.is_impredicative) {
            return None;
        }
        if flags.has_eta && !flags.has_projections {
            return None;
        }
        if flags.is_k != raw.rec_k {
            return None;
        }
        if flags.has_large_elim && flags.is_impredicative {
            return None;
        }
    }
    // Walk `telescope(raw.ty, p + n)` on `&Arena`.
    let mut cur = ExprId::from_raw(raw.ty + 1)?;
    for _ in 0..(p + n) {
        let Node::Pi(_, body) = arena.get(cur) else {
            return None;
        };
        cur = body;
    }
    let Node::Sort(level) = arena.get(cur) else {
        return None;
    };
    let target = resolved_names[raw.name as usize];
    let mut any_recursive = false;
    let mut k_empty = false;
    for (ci, &(_, ct, cf)) in raw.constructors.iter().enumerate() {
        domains_buf.clear();
        let mut ccur = ExprId::from_raw(ct + 1)?;
        for _ in 0..(p + cf) {
            let Node::Pi(dom, body) = arena.get(ccur) else {
                return None;
            };
            domains_buf.push(dom);
            ccur = body;
        }
        for &field in &domains_buf[p..] {
            stack.clear();
            seen.clear();
            stack.push(field);
            let mut found = false;
            let mut steps = 0u32;
            while let Some(id) = stack.pop() {
                steps += 1;
                // Few nodes cost less to visit again than to remember.
                if steps > 64 && !seen.insert(id) {
                    continue;
                }
                match arena.get(id) {
                    Node::Const(name, _) if name == target => {
                        found = true;
                        break;
                    }
                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                        stack.push(a);
                        stack.push(b);
                    }
                    Node::Let(a, b, c) => {
                        stack.push(a);
                        stack.push(b);
                        stack.push(c);
                    }
                    Node::Proj(_, _, a) => stack.push(a),
                    _ => {}
                }
            }
            if found {
                any_recursive = true;
                break;
            }
        }
        if raw.rec_k && ci == 0 {
            if m != 1 || cf != 0 || n != 0 {
                // Non-zero K-indices (e.g. `Eq`, `HEq`) need `syntactic_inductive_indices`
                // on the main thread; only ~5 in all of Mathlib.
                return None;
            }
            // For `n == 0`, verify `cresult` is `target p_0 ... p_{p-1}`.
            let mut head = ccur;
            let mut argc = 0usize;
            while let Node::App(f, a) = arena.get(head) {
                if argc >= p {
                    return None;
                }
                if arena.get(a) != Node::Bvar(argc) {
                    return None;
                }
                head = f;
                argc += 1;
            }
            if argc != p {
                return None;
            }
            let Node::Const(hname, _) = arena.get(head) else {
                return None;
            };
            if hname != target {
                return None;
            }
            k_empty = true;
        }
    }
    if let Some(flags) = raw.flags {
        if flags.has_eta && any_recursive {
            return None;
        }
    } else if m == 1 && n == 0 && any_recursive {
        return None;
    }
    Some((level, any_recursive, k_empty))
}

/// Register a [`RawSimpleInductive`] using its parallel-prechecked metadata
/// when available, falling back to [`Kernel::add_simple_inductive`] otherwise.
///
/// Returns `(result, used_prechecked)`.
pub(crate) fn register_raw_simple_inductive(
    kernel: &mut Kernel,
    raw: &RawSimpleInductive,
    resolved_names: &[Name],
) -> (Result<()>, bool) {
    let checkpoint = kernel.checkpoint();
    let ind_name = resolved_names[raw.name as usize];
    let rec_name = resolved_names[raw.rec_name as usize];
    let params: Vec<Name> = raw
        .params
        .iter()
        .map(|&id| resolved_names[id as usize])
        .collect();
    let constructors: Vec<(Name, ExprId, usize)> = raw
        .constructors
        .iter()
        .map(|&(cn, ct, f)| {
            (
                resolved_names[cn as usize],
                ExprId::from_raw(ct + 1).unwrap(),
                f,
            )
        })
        .collect();
    let rec_params: Vec<Name> = raw
        .rec_params
        .iter()
        .map(|&id| resolved_names[id as usize])
        .collect();
    let rec_rules: Vec<(Name, ExprId, usize)> = raw
        .rec_rules
        .iter()
        .map(|&(rn, rt, f)| {
            (
                resolved_names[rn as usize],
                ExprId::from_raw(rt + 1).unwrap(),
                f,
            )
        })
        .collect();
    if kernel.is_format_v32() && raw.flags.is_none() {
        return (
            Err(Error::new(
                "missing inductive feature flags in format 3.2.0".into(),
            )),
            false,
        );
    }
    let decl = SimpleInductive {
        name: ind_name,
        num_params: raw.num_params,
        num_indices: raw.num_indices,
        params,
        ty: ExprId::from_raw(raw.ty + 1).unwrap(),
        constructors,
        recursors: vec![SimpleRecursor {
            name: rec_name,
            params: rec_params,
            ty: ExprId::from_raw(raw.rec_ty + 1).unwrap(),
            k: raw.rec_k,
            num_minors: Some(raw.constructors.len()),
            rules: rec_rules,
        }],
        flags: raw.flags,
        is_unsafe: raw.is_unsafe,
    };
    let (r, used_pre) = if let Some((level, any_recursive, k_empty)) = raw.prechecked
        && rec_name.as_str().strip_prefix(ind_name.as_str()) == Some("s3:rec")
    {
        (
            kernel.register_prechecked_simple_inductive(decl, level, any_recursive, k_empty),
            true,
        )
    } else {
        (kernel.add_simple_inductive(decl), false)
    };
    if r.is_ok() && kernel.checkpoint() > checkpoint {
        kernel.discard_temporary(checkpoint);
    }
    (r, used_pre)
}

/// Format-agnostic fast declaration descriptor for batch registration.
#[derive(Clone, Copy)]
pub(crate) enum FastDeclKind {
    Thm {
        val: ExprId,
    },
    Def {
        val: ExprId,
        safety: u8,
        height: u64,
    },
    Axiom {
        is_unsafe: bool,
    },
    Opaque {
        val: ExprId,
    },
    Quot {
        kind: u8,
    },
}

/// Register a single non-inductive declaration through the kernel's fast
/// deferred paths (`add_deferred_thm`, `add_deferred_def`, etc.).
///
/// Returns `(result, needs_discard)`.
#[inline(always)]
pub(crate) fn register_fast_decl(
    kernel: &mut Kernel,
    name: Name,
    params: Params,
    ty: ExprId,
    kind: FastDeclKind,
    nat_names: &HashSet<Name>,
) -> (Result<()>, bool) {
    match kind {
        FastDeclKind::Thm { val } => (kernel.add_deferred_thm(name, params, ty, val), false),
        FastDeclKind::Def {
            val,
            safety,
            height,
        } => {
            let check_native = nat_names.contains(&name);
            (
                kernel.add_deferred_def(name, params, ty, val, safety, height, check_native),
                false,
            )
        }
        FastDeclKind::Axiom { is_unsafe } => {
            let r = if is_unsafe {
                kernel.add_untrusted(name, params, ty, None, true)
            } else {
                kernel.add_declaration(name, params, ty, None, false, false)
            };
            (r, false)
        }
        FastDeclKind::Opaque { val } => (
            kernel.add_declaration(name, params, ty, Some(val), false, false),
            false,
        ),
        FastDeclKind::Quot { kind } => {
            let kind_str = match kind {
                0 => "type",
                1 => "ctor",
                2 => "lift",
                3 => "ind",
                other => {
                    return (
                        Err(Error::new(format!("invalid quotient kind {other}"))),
                        false,
                    );
                }
            };
            (kernel.add_quotient(kind_str, name, params, ty), true)
        }
    }
}
