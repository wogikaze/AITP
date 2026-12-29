//! Reading an input that is not in the page cache without putting it there.
//!
//! A file read through a mapping passes through the page cache. When the
//! file is not there and little memory is free, each of its pages first
//! takes a page from another file, and that costs more than the disk does.
//! `O_DIRECT` reads into the reader's own buffers instead: a thread of its
//! own reads the next block while the worker scans this one. Chunks that are
//! in memory are still scanned in the mapping, so an input that is partly
//! there is not read again from a slow disk.

use std::{fs::File, os::unix::fs::FileExt, sync::mpsc, thread::Scope};

/// The bytes of one read.
pub(crate) const BLOCK: usize = if cfg!(test) { 2 * ALIGN } else { 2 << 20 };
/// Room before a block for the end of the block before it: the start of the
/// line that the two share.
pub(crate) const HEAD: usize = if cfg!(test) { ALIGN } else { 64 << 10 };
/// What offsets, lengths and buffers of direct reads are multiples of.
pub(crate) const ALIGN: usize = 4096;
/// The places of the file that are looked up in the page cache.
const PLACES: usize = 64;
/// The places of a chunk that are looked up, when the file is partly there.
const CHUNK_PLACES: usize = 4;

/// An input opened for reading past the page cache.
pub(crate) struct Direct {
    file: File,
    /// The input as it was opened, to look up the page cache; without it
    /// every chunk is read past the cache.
    cached: Option<File>,
}

/// Whether the byte at `offset` is in the page cache, if that can be asked:
/// a read that must not wait fails when it is not. (`mincore` answers only
/// for files the process owns or may write.)
#[cfg(target_os = "linux")]
fn in_memory(file: &File, offset: u64) -> Option<bool> {
    use std::os::fd::AsRawFd;
    const RWF_NOWAIT: libc::c_int = 8;
    let mut byte = 0u8;
    let into = libc::iovec { iov_base: (&raw mut byte).cast(), iov_len: 1 };
    // SAFETY: the kernel writes at most the one byte of `into`.
    let rc = unsafe {
        libc::syscall(
            libc::SYS_preadv2,
            file.as_raw_fd(),
            &raw const into,
            1 as libc::c_long,
            offset as libc::c_long,
            0 as libc::c_long,
            RWF_NOWAIT,
        )
    };
    if rc >= 0 {
        return Some(true);
    }
    (std::io::Error::last_os_error().raw_os_error() == Some(libc::EAGAIN)).then_some(false)
}

/// How many of `places` bytes spread over `start..start + length` are in the
/// page cache. Asking reads a few pages around a byte that is not there, so
/// the bytes are other ones in each run: a run does not find what the run
/// before it asked for.
#[cfg(target_os = "linux")]
fn resident(file: &File, start: u64, length: u64, places: usize) -> Option<usize> {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    static SEED: AtomicU64 = AtomicU64::new(0);
    let mut seed = SEED.load(Relaxed);
    if seed == 0 {
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
        seed = now.map_or(1, |d| d.as_nanos() as u64) ^ (u64::from(std::process::id()) << 32) | 1;
    }
    let step = length / places as u64;
    let mut found = 0;
    for i in 0..places as u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        found += usize::from(in_memory(file, start + step * i + seed % step.max(1))?);
    }
    SEED.store(seed, Relaxed);
    Some(found)
}

impl Direct {
    /// The input of `length` bytes, if some of it should be read so: not all
    /// of it is in memory, and the filesystem reads it directly.
    /// `AITP_INPUT=direct` reads all of it so and `AITP_INPUT=mapped` none,
    /// without looking.
    #[cfg(target_os = "linux")]
    pub(crate) fn open(file: &File, length: u64) -> Option<Self> {
        let forced = match std::env::var("AITP_INPUT").as_deref() {
            Ok("direct") => Some(true),
            Ok("mapped") => Some(false),
            _ => None,
        };
        let found = resident(file, 0, length, PLACES);
        let direct = if forced.unwrap_or(found.is_some_and(|n| n < PLACES)) {
            // An input that is mostly absent is not looked up chunk by chunk.
            let partly = forced.is_none() && found.is_some_and(|n| n >= PLACES / 8);
            Self::reopen(file, partly)
        } else {
            None
        };
        crate::report::input(direct.is_some(), found, PLACES);
        direct
    }

    /// Whether the chunk `start..end` is read past the page cache: unless it
    /// is in memory.
    pub(crate) fn reads(&self, start: u64, end: u64) -> bool {
        #[cfg(target_os = "linux")]
        if let Some(file) = &self.cached {
            return resident(file, start, end - start, CHUNK_PLACES) != Some(CHUNK_PLACES);
        }
        let _ = (start, end);
        true
    }

    #[cfg(target_os = "linux")]
    fn reopen(file: &File, partly: bool) -> Option<Self> {
        use std::os::{fd::AsRawFd, unix::fs::OpenOptionsExt};
        let path = format!("/proc/self/fd/{}", file.as_raw_fd());
        let direct = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECT)
            .open(path)
            .ok()?;
        // A filesystem may take the flag and refuse the read, or want other
        // offsets.
        let probe = Buffer::new();
        // SAFETY: the buffer holds `HEAD + BLOCK` bytes.
        let first = unsafe { std::slice::from_raw_parts_mut(probe.block(), ALIGN) };
        match direct.read_at(first, ALIGN as u64) {
            Ok(n) if n > 0 => {}
            _ => return None,
        }
        let cached = if partly { Some(file.try_clone().ok()?) } else { None };
        Some(Self { file: direct, cached })
    }

    #[cfg(not(target_os = "linux"))]
    pub(crate) fn open(_file: &File, _length: u64) -> Option<Self> {
        None
    }

    /// The input read in blocks through the page cache: the same reader on
    /// any filesystem.
    #[cfg(test)]
    pub(crate) fn plain(file: &File) -> Self {
        Self { file: file.try_clone().unwrap(), cached: None }
    }

    /// Fill `block` from `offset`, a multiple of [`ALIGN`]. The number of
    /// bytes read is less than [`BLOCK`] only at the end of the file.
    fn read(&self, block: &mut [u8], offset: u64) -> Option<usize> {
        let mut got = 0;
        while got < block.len() {
            match self.file.read_at(&mut block[got..], offset + got as u64) {
                // A read that ends inside a sector ends the file.
                Ok(n) if n % ALIGN != 0 => return Some(got + n),
                Ok(0) => break,
                Ok(n) => got += n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(_) => return None,
            }
        }
        Some(got)
    }
}

/// `HEAD + BLOCK` bytes whose block starts on a page.
struct Buffer {
    ptr: *mut u8,
}

// SAFETY: the buffer is plain memory owned by the value.
unsafe impl Send for Buffer {}

impl Buffer {
    const LAYOUT: std::alloc::Layout =
        match std::alloc::Layout::from_size_align(HEAD + BLOCK, ALIGN) {
            Ok(layout) => layout,
            Err(_) => panic!("layout"),
        };

    fn new() -> Self {
        // SAFETY: the layout has a size.
        let ptr = unsafe { std::alloc::alloc(Self::LAYOUT) };
        if ptr.is_null() {
            std::alloc::handle_alloc_error(Self::LAYOUT);
        }
        Self { ptr }
    }

    /// Where a block is read to.
    fn block(&self) -> *mut u8 {
        // SAFETY: inside the allocation.
        unsafe { self.ptr.add(HEAD) }
    }
}

impl Drop for Buffer {
    fn drop(&mut self) {
        // SAFETY: allocated with the same layout.
        unsafe { std::alloc::dealloc(self.ptr, Self::LAYOUT) }
    }
}

/// A worker's two buffers and the thread that fills them.
pub(crate) struct Ahead {
    buffers: [Buffer; 2],
    asked: mpsc::Sender<(usize, u64)>,
    read: mpsc::Receiver<Option<usize>>,
}

impl Ahead {
    /// Start the reading thread of one worker.
    pub(crate) fn start<'scope>(scope: &'scope Scope<'scope, '_>, direct: &'scope Direct) -> Self {
        let (asked, requests) = mpsc::channel::<(usize, u64)>();
        let (answers, read) = mpsc::channel();
        let buffers = [Buffer::new(), Buffer::new()];
        scope.spawn(move || {
            crate::sampler::register();
            while let Ok((to, offset)) = requests.recv() {
                // SAFETY: `to` is the block of a buffer of the `Ahead` that
                // asked, which stays until it has the answer, and reads only
                // the other block meanwhile.
                let block = unsafe { std::slice::from_raw_parts_mut(to as *mut u8, BLOCK) };
                if answers.send(direct.read(block, offset)).is_err() {
                    break;
                }
            }
        });
        Self { buffers, asked, read }
    }

    /// Ask for the block at `offset` in buffer `which`.
    pub(crate) fn ask(&self, which: usize, offset: u64) {
        let _ = self.asked.send((self.buffers[which].block() as usize, offset));
    }

    /// The number of bytes of the block asked for, when it is there.
    pub(crate) fn wait(&self) -> Option<usize> {
        self.read.recv().ok().flatten()
    }

    /// Buffer `which`: [`HEAD`] bytes, then its block.
    pub(crate) fn buffer(&self, which: usize) -> *mut u8 {
        self.buffers[which].ptr
    }
}
