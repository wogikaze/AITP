use std::{
    ffi::OsString,
    fs::File,
    io::{self, BufReader},
    path::Path,
    process::ExitCode,
};

#[cfg(feature = "profile")]
#[global_allocator]
static ALLOC: aitp::profiler::CountingAllocator = aitp::profiler::CountingAllocator;

// musl's default allocator serializes badly under many same-size
// allocations from worker threads; mimalloc scales there. On glibc the
// system allocator's per-thread arenas have a smaller footprint.
#[cfg(all(not(feature = "profile"), target_env = "musl", not(target_os = "linux")))]
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
mod adaptive_heap {
    use std::alloc::{GlobalAlloc, Layout};
    use std::sync::atomic::{AtomicBool, Ordering};

    #[global_allocator]
    static ALLOC: GrowthWatch = GrowthWatch;
    struct GrowthWatch;
    static ARMED: AtomicBool = AtomicBool::new(false);

    pub fn arm() {
        ARMED.store(true, Ordering::Relaxed);
    }

    // Some short exports expand into large heaps. Check only on allocations
    // at least as large as an NbE chunk, never on the ordinary small path.
    #[inline]
    fn check_growth(size: usize) {
        if size >= 256 * 1024 && ARMED.load(Ordering::Relaxed) {
            check_rss();
        }
    }

    #[cold]
    fn check_rss() {
        // No allocations or locks in this callback. Linux reports KiB.
        // SAFETY: rusage is a C integer record and the pointer is writable.
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } == 0
            && usage.ru_maxrss >= 32 * 1024
            && ARMED.swap(false, Ordering::Relaxed)
        {
            super::huge_pages::enable();
        }
    }

    // SAFETY: every operation forwards its original pointer, layout and size
    // to the same allocator. The page policy does not change allocation APIs.
    unsafe impl GlobalAlloc for GrowthWatch {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            check_growth(layout.size());
            unsafe { mimalloc::MiMalloc.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            check_growth(layout.size());
            unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            check_growth(new_size);
            unsafe { mimalloc::MiMalloc.realloc(ptr, layout, new_size) }
        }
    }
}

/// Heap retention policy for the mimalloc builds.
#[cfg(all(not(feature = "profile"), target_env = "musl"))]
mod heap_policy {
    use std::ffi::{c_int, c_long};

    unsafe extern "C" {
        fn mi_option_set_default(option: c_int, value: c_long);
        #[cfg(test)]
        pub(super) fn mi_option_get(option: c_int) -> c_long;
    }

    /// `mi_option_purge_delay` in mimalloc v3's `mi_option_t`.
    pub(super) const MI_OPTION_PURGE_DELAY: c_int = 15;

    /// mimalloc v3 keeps freed pages committed for a second (its default
    /// `purge_delay`) before giving them back. A large export's loader
    /// tables and the workers' grown caches are freed and replaced within
    /// that window, so their pages piled up in the peak RSS: purge them at
    /// once. Small inputs that churn one heavy declaration's tables pay
    /// for every purge in page faults, so they keep freed pages briefly
    /// (mimalloc v2's default). As defaults, an explicit
    /// `MIMALLOC_PURGE_DELAY` still wins.
    pub fn configure(large: bool) {
        let delay = if large { 0 } else { 10 };
        // SAFETY: plain option store in mimalloc's option table; the option
        // is read on every purge decision, so setting it here takes effect
        // for all later frees.
        unsafe { mi_option_set_default(MI_OPTION_PURGE_DELAY, delay) };
    }
}

fn run(path: Option<OsString>) -> Result<usize, Box<dyn std::error::Error>> {
    match path {
        Some(path) if path != "-" => {
            let file = File::open(path)?;
            if let Ok(metadata) = file.metadata() {
                aitp::scheduler::set_size_hint(metadata.len());
                #[cfg(unix)]
                if metadata.is_file() && metadata.len() >= 8 {
                    return Ok(aitp::scheduler::check_file(file, metadata.len())?);
                }
            }
            Ok(aitp::scheduler::check(BufReader::with_capacity(64 * 1024, file))?)
        }
        _ => Ok(aitp::scheduler::check(BufReader::with_capacity(
            64 * 1024,
            io::stdin(),
        ))?),
    }
}

/// Page size policy for the heap, from the input: a regular file's size, or
/// `None` for a stream.
#[cfg(any(target_os = "linux", test))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeapPages {
    /// Small inputs touch only a few bytes of each arena chunk: faulting a
    /// whole 2 MiB page per region wastes memory and time zeroing it. Huge
    /// pages only once the heap has grown (`adaptive_heap`).
    OnGrowth,
    /// 4 KiB pages throughout. mimalloc advises every arena it reserves for
    /// huge pages, so with them a large export's heap faulted in 2 MiB
    /// pages that its small objects left partly empty: more peak RSS and
    /// fault time than the TLB misses they saved.
    Small,
    /// The inherited policy.
    Inherited,
}

/// Same threshold as the parallel loader's bulk slabs. Streams keep the
/// inherited policy: the stream reader holds the input in heap buffers.
#[cfg(any(target_os = "linux", test))]
fn heap_pages(regular_file_size: Option<u64>) -> HeapPages {
    match regular_file_size {
        None => HeapPages::Inherited,
        Some(size) if size < 16 << 20 => HeapPages::OnGrowth,
        Some(_) if cfg!(all(not(feature = "profile"), target_env = "musl")) => HeapPages::Small,
        Some(_) => HeapPages::Inherited,
    }
}

/// Per-process transparent huge page switch (`PR_SET_THP_DISABLE`). The
/// allocator `madvise`s its arenas for huge pages; this decides whether later
/// page faults in them use them.
#[cfg(target_os = "linux")]
mod huge_pages {
    use libc::{PR_GET_THP_DISABLE, PR_SET_THP_DISABLE, c_ulong, prctl};

    /// Disable huge pages unless they already are (for example inherited from
    /// the parent, which is then left alone). Returns whether this call
    /// disabled them. Must run before the first heap allocation.
    pub fn disable() -> bool {
        unsafe {
            prctl(PR_GET_THP_DISABLE, 0 as c_ulong, 0 as c_ulong, 0 as c_ulong, 0 as c_ulong) == 0
                && prctl(PR_SET_THP_DISABLE, 1 as c_ulong, 0 as c_ulong, 0 as c_ulong, 0 as c_ulong) == 0
        }
    }

    /// Undo `disable`.
    pub fn enable() {
        unsafe {
            prctl(PR_SET_THP_DISABLE, 0 as c_ulong, 0 as c_ulong, 0 as c_ulong, 0 as c_ulong);
        }
    }
}

fn main() -> ExitCode {
    // First, before anything allocates: whichever pages the heap touches
    // before the input size is known stay small.
    #[cfg(target_os = "linux")]
    let restore_thp = huge_pages::disable();
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        // Fix glibc's mmap threshold at 64 KiB (disabling dynamic escalation up
        // to 32 MiB) so temporary load tables, bump chunks, and resized worker
        // hash tables are returned directly to the OS via `munmap` on drop.
        const M_TRIM_THRESHOLD: std::ffi::c_int = -1;
        const M_MMAP_THRESHOLD: std::ffi::c_int = -3;
        unsafe extern "C" {
            fn mallopt(param: std::ffi::c_int, value: std::ffi::c_int) -> std::ffi::c_int;
        }
        unsafe {
            mallopt(M_MMAP_THRESHOLD, 256 * 1024);
            mallopt(M_TRIM_THRESHOLD, 256 * 1024);
        }
    }
    let mut args = std::env::args_os().skip(1);
    let path = args.next();
    if args.next().is_some() {
        eprintln!("usage: aitp [FILE|-]");
        return ExitCode::FAILURE;
    }
    #[cfg(any(target_os = "linux", all(not(feature = "profile"), target_env = "musl")))]
    let size = path
        .as_ref()
        .filter(|p| *p != "-")
        .and_then(|p| std::fs::metadata(p).ok())
        .filter(|m| m.is_file())
        .map(|m| m.len());
    #[cfg(all(not(feature = "profile"), target_env = "musl"))]
    heap_policy::configure(size.is_none_or(|size| size >= 16 << 20));
    #[cfg(target_os = "linux")]
    if restore_thp {
        // Set the policy before the worker allocates its heap.
        match heap_pages(size) {
            HeapPages::Inherited => huge_pages::enable(),
            HeapPages::Small => {}
            HeapPages::OnGrowth => {
                #[cfg(all(not(feature = "profile"), target_env = "musl"))]
                adaptive_heap::arm();
            }
        }
    }
    // Diagnostics (`AITP_DIAG`) go to stderr and their own log, never stdout.
    let monitor = aitp::diag::start(
        path.as_ref()
            .filter(|path| *path != "-")
            .map(Path::new),
    );
    // The failure as (message, stable kind code): the kind is read off the
    // concrete checker error inside the worker, before it is stringified
    // for the return across the thread boundary.
    let worker = std::thread::Builder::new()
        .stack_size(1024 * 1024 * 1024)
        .spawn(move || {
            run(path).map_err(|err| {
                let kind = err
                    .downcast_ref::<aitp::error::Error>()
                    .and_then(|err| err.kind)
                    .map(|kind| kind.as_str());
                (err.to_string(), kind)
            })
        });
    let result = match worker {
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => {
                aitp::diag::finish(monitor, Some(("checker thread panicked", None)));
                return ExitCode::from(3);
            }
        },
        Err(err) => {
            eprintln!("{err}");
            aitp::diag::finish(monitor, Some((&err.to_string(), None)));
            return ExitCode::from(3);
        }
    };
    match result {
        Ok(count) => {
            aitp::diag::finish(monitor, None);
            println!("checked {count} declaration(s)");
            ExitCode::SUCCESS
        }
        Err((message, kind)) => {
            aitp::diag::finish(monitor, Some((&message, kind)));
            eprintln!("{message}");
            if message.contains(": unsupported:")
                || message.ends_with("kernel resource limit exceeded")
                || message.ends_with("kernel recursion limit exceeded")
            {
                return ExitCode::from(2);
            }
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(all(not(feature = "profile"), target_env = "musl"))]
    #[test]
    fn mimalloc_purge_delay_matches_the_pinned_version() {
        use heap_policy::{MI_OPTION_PURGE_DELAY, mi_option_get};
        // Do not mutate a global allocator setting in a parallel test runner.
        if std::env::vars_os().any(|(name, _)| {
            let name = name.to_string_lossy();
            name.eq_ignore_ascii_case("MIMALLOC_PURGE_DELAY")
                || name.eq_ignore_ascii_case("MIMALLOC_RESET_DELAY")
        }) {
            return;
        }
        // SAFETY: read the process-wide default at the v3 option index.
        assert_eq!(unsafe { mi_option_get(MI_OPTION_PURGE_DELAY) }, 1000);
    }

    #[test]
    fn huge_pages_by_input_size() {
        assert_eq!(heap_pages(Some(0)), HeapPages::OnGrowth);
        assert_eq!(heap_pages(Some(1 << 20)), HeapPages::OnGrowth);
        assert_eq!(heap_pages(Some((16 << 20) - 1)), HeapPages::OnGrowth);
        let large = if cfg!(all(not(feature = "profile"), target_env = "musl")) {
            HeapPages::Small
        } else {
            HeapPages::Inherited
        };
        assert_eq!(heap_pages(Some(16 << 20)), large);
        assert_eq!(heap_pages(None), HeapPages::Inherited);
    }
}
