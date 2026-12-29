use std::{
    ffi::OsString,
    fs::File,
    io::{self, BufReader},
    path::Path,
    process::ExitCode,
};

#[cfg(all(feature = "attribution", not(feature = "profile"), not(target_env = "musl")))]
#[global_allocator]
static ALLOC: aitp::heap_profile::Tracked<std::alloc::System> =
    aitp::heap_profile::Tracked(std::alloc::System);

#[cfg(feature = "profile")]
#[global_allocator]
static ALLOC: aitp::profiler::CountingAllocator = aitp::profiler::CountingAllocator;

// musl's default allocator serializes badly under many same-size
// allocations from worker threads; mimalloc scales there. On glibc the
// system allocator's per-thread arenas have a smaller footprint.
#[cfg(all(not(feature = "profile"), target_env = "musl", not(target_os = "linux")))]
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Allocator for Linux musl builds. mimalloc's arena and per-thread heap
/// initialization fault in far more pages than a tiny export touches, so
/// inputs too small to use the parallel checker run on musl's allocator
/// instead. Large inputs keep mimalloc's scaling.
#[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
mod heap {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicBool, Ordering};

    /// Inputs below this many bytes are checked on the system allocator.
    /// They are far below the parallel loader's 1 MiB one-worker threshold,
    /// so page faults at startup dominate their run.
    pub(super) const SMALL_INPUT: u64 = 16 << 10;

    #[cfg(not(feature = "attribution"))]
    #[global_allocator]
    static ALLOC: Selected = Selected;
    #[cfg(feature = "attribution")]
    #[global_allocator]
    static ALLOC: aitp::heap_profile::Tracked<Selected> = aitp::heap_profile::Tracked(Selected);
    struct Selected;
    static MIMALLOC: AtomicBool = AtomicBool::new(false);
    static ARMED: AtomicBool = AtomicBool::new(false);

    /// Route every later allocation to mimalloc. The caller runs this before
    /// the first heap allocation, so no earlier pointer can outlive the
    /// switch and be freed by the other allocator. mimalloc is built without
    /// its process constructor (see `MI_PRIM_HAS_PROCESS_ATTACH` in
    /// `.cargo/config.toml`), so run that initialization now: small inputs
    /// never reach this point, while large inputs initialize it once, before
    /// their first allocation.
    pub(super) fn use_mimalloc() {
        MIMALLOC.store(true, Ordering::Relaxed);
        #[cfg(feature = "attribution")]
        aitp::heap_profile::select_mimalloc();
        // SAFETY: called once, on the main thread, before any allocation
        // through mimalloc. Registering the cleanup keeps the statistics
        // and thread teardown the stripped constructor would have done.
        unsafe {
            _mi_auto_process_init();
            libc::atexit(mimalloc_process_done);
        }
    }

    extern "C" fn mimalloc_process_done() {
        // SAFETY: only registered after `_mi_auto_process_init` succeeded.
        unsafe { mi_process_done() };
    }

    unsafe extern "C" {
        fn _mi_auto_process_init();
        fn mi_process_done();
    }

    pub(super) fn arm_growth_watch() {
        ARMED.store(true, Ordering::Relaxed);
    }

    pub(super) fn mimalloc_for(size: Option<u64>) -> bool {
        size.is_none_or(|size| size >= SMALL_INPUT)
    }

    #[inline]
    fn selected() -> bool {
        // Written once before the first allocation, read until exit.
        MIMALLOC.load(Ordering::Relaxed)
    }

    // Some short exports expand into large heaps. Check only on allocations
    // at least as large as a heap slab, never on the ordinary small path.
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
    // to the allocator that owns it. The selection is fixed before the first
    // allocation, and the page policy does not change allocation APIs.
    unsafe impl GlobalAlloc for Selected {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            if selected() {
                check_growth(layout.size());
                unsafe { mimalloc::MiMalloc.alloc(layout) }
            } else {
                unsafe { System.alloc(layout) }
            }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            if selected() {
                check_growth(layout.size());
                unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
            } else {
                unsafe { System.alloc_zeroed(layout) }
            }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            if selected() {
                unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) }
            } else {
                unsafe { System.dealloc(ptr, layout) }
            }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            if selected() {
                check_growth(new_size);
                unsafe { mimalloc::MiMalloc.realloc(ptr, layout, new_size) }
            } else {
                unsafe { System.realloc(ptr, layout, new_size) }
            }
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

/// Map only the parts of this program that run: a fault on a page of code
/// also maps the 64 KiB around it, but only inside its mapping. Blocks with
/// different read advice stay separate mappings, and the advice does not
/// matter for pages already in the page cache. Saves 0.8 MiB.
#[cfg(target_os = "linux")]
fn small_code_mappings() {
    const BLOCK: usize = 16 << 10;
    let (Ok(maps), Ok(exe)) =
        (std::fs::read_to_string("/proc/self/maps"), std::fs::read_link("/proc/self/exe"))
    else {
        return;
    };
    let exe = exe.to_string_lossy();
    for line in maps.lines().filter(|line| line.ends_with(&*exe)) {
        let mut fields = line.split_whitespace();
        let range = fields.next().and_then(|range| range.split_once('-'));
        let Some((Ok(start), Ok(end))) = range
            .map(|(a, b)| (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)))
        else {
            continue;
        };
        if fields.next().is_none_or(|perms| perms.contains('w')) {
            continue;
        }
        for block in (start..end).step_by(2 * BLOCK) {
            // SAFETY: the range is a read-only mapping of this program, and
            // the advice does not change what its pages hold.
            unsafe {
                libc::madvise(block as *mut _, BLOCK.min(end - block), libc::MADV_RANDOM);
            }
        }
    }
}

// A new checker thread drops thread-local arenas between inputs. The
// process, executable mappings and sampling stream survive the whole batch.
#[cfg(all(feature = "attribution", target_os = "linux"))]
fn batch(manifest: OsString, entry: u64) -> ExitCode {
    use aitp::attribution::{monotonic_ns, take_map_stats};
    fn faults() -> (i64, i64) {
        unsafe {
            let mut usage = std::mem::zeroed();
            assert_eq!(libc::getrusage(libc::RUSAGE_SELF, &mut usage), 0);
            (usage.ru_minflt as i64, usage.ru_majflt as i64)
        }
    }
    let paths: Vec<String> = serde_json::from_slice(
        &std::fs::read(manifest).expect("read AITP_BATCH")
    ).expect("array of paths");
    let reps: usize = std::env::var("AITP_REPS").unwrap_or_else(|_| "1".into())
        .parse().expect("AITP_REPS");
    aitp::sampler::start();
    for rep in 0..reps {
        for path in &paths {
            let file = OsString::from(path.as_str());
            let before = faults();
            let spawn = monotonic_ns();
            let (started, ended, verdict, count, error) = std::thread::Builder::new()
                .stack_size(1024 * 1024 * 1024)
                .spawn(move || {
                    let start = monotonic_ns();
                    let result = run(Some(file));
                    let end = monotonic_ns();
                    match result {
                        Ok(n) => (start, end, "accept", Some(n), None),
                        Err(err) => {
                            let msg = err.to_string();
                            let verdict = if err.downcast_ref::<aitp::error::Error>().is_none()
                                || msg.contains(": unsupported:")
                                || msg.ends_with("kernel resource limit exceeded")
                                || msg.ends_with("kernel recursion limit exceeded")
                                { "error" } else { "reject" };
                            (start, end, verdict, None, Some(msg))
                        }
                    }
                }).expect("batch worker").join().expect("checker panicked");
            let end = monotonic_ns();
            let after = faults();
            let (maps, map_ns) = take_map_stats();
            println!("{}", serde_json::json!({
                "rep":rep, "input":path, "verdict":verdict, "error":error, "declarations":count,
                "entry_mono_ns":entry, "start_mono_ns":started, "end_mono_ns":ended,
                "thread_start_ns":started-spawn, "join_ns":end-ended, "check_ns":ended-started,
                "mmap_calls":maps, "mmap_ns":map_ns, "minor_faults":after.0-before.0,
                "major_faults":after.1-before.1
            }));
        }
    }
    aitp::sampler::finish();
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    #[cfg(all(feature = "attribution", target_os = "linux"))]
    let entry = aitp::attribution::monotonic_ns();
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
    // Parse the argument before choosing the heap. `args_os` copies the
    // argument onto the heap, so the copies are dropped again before the
    // switch; no pointer then outlives the allocator that made it.
    let mut args = std::env::args_os().skip(1);
    let path = args.next();
    if args.next().is_some() {
        eprintln!("usage: aitp [FILE|-]");
        return ExitCode::FAILURE;
    }
    drop(args);
    #[cfg(any(target_os = "linux", all(not(feature = "profile"), target_env = "musl")))]
    let size = path
        .as_ref()
        .filter(|p| *p != "-")
        .and_then(|p| std::fs::metadata(p).ok())
        .filter(|m| m.is_file())
        .map(|m| m.len());
    // Linux musl chooses the heap once the input size is known. The switch
    // frees the argument copies made by `args_os` on the system allocator
    // before any allocation goes through mimalloc.
    #[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
    let path = if heap::mimalloc_for(size) || (cfg!(feature = "attribution") && std::env::var_os("AITP_MI_STATS").is_some()) {
        // Options first: mimalloc reads them when its first heap is made.
        heap_policy::configure(size.is_none_or(|size| size >= 16 << 20));
        switch_to_mimalloc(path)
    } else {
        path
    };
    #[cfg(all(not(feature = "profile"), target_env = "musl", not(target_os = "linux")))]
    heap_policy::configure(size.is_none_or(|size| size >= 16 << 20));
    #[cfg(target_os = "linux")]
    if restore_thp {
        // Set the policy before the worker allocates its heap.
        match heap_pages(size) {
            HeapPages::Inherited => huge_pages::enable(),
            HeapPages::Small => {}
            HeapPages::OnGrowth => {
                #[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
                heap::arm_growth_watch();
            }
        }
    }
    #[cfg(target_os = "linux")]
    if size.is_some_and(|size| size >= 1 << 20) {
        small_code_mappings();
    }
    #[cfg(feature = "attribution")]
    aitp::heap_profile::init();
    #[cfg(all(feature = "attribution", target_os = "linux"))]
    if let Some(manifest) = std::env::var_os("AITP_BATCH") {
        return batch(manifest, entry);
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
    #[cfg(feature = "attribution")]
    aitp::heap_profile::check_stream();
    #[cfg(all(feature = "attribution", target_os = "linux", target_env = "musl", not(feature = "profile")))]
    aitp::heap_profile::dump_mimalloc();
    aitp::kernel::fk_report();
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

/// Free the system-allocated argument copy, select mimalloc, and rebuild the
/// path with the new allocator. Keeping the bytes on the stack in between
/// means no pointer outlives the allocator that made it.
#[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
#[cold]
#[inline(never)]
fn switch_to_mimalloc(path: Option<std::ffi::OsString>) -> Option<std::ffi::OsString> {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    // A path longer than PATH_MAX cannot name a file; keep the system
    // allocator rather than truncating it.
    let mut buf = [0u8; 4096];
    let len = path.as_deref().map_or(0, |path| path.as_bytes().len());
    if len > buf.len() {
        return path;
    }
    if let Some(path) = path.as_deref() {
        buf[..len].copy_from_slice(path.as_bytes());
    }
    let some = path.is_some();
    drop(path);
    heap::use_mimalloc();
    some.then(|| std::ffi::OsString::from_vec(buf[..len].to_vec()))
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

    #[cfg(all(not(feature = "profile"), target_env = "musl", target_os = "linux"))]
    #[test]
    fn small_inputs_use_the_system_allocator() {
        use heap::SMALL_INPUT;
        assert!(!heap::mimalloc_for(Some(0)));
        assert!(!heap::mimalloc_for(Some(SMALL_INPUT - 1)));
        assert!(heap::mimalloc_for(Some(SMALL_INPUT)));
        assert!(heap::mimalloc_for(None));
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
