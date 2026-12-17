//! Attribution-only forwarding allocator. This runs outside the timing build.
//! The sampling path uses only constant TLS, a fixed stack and a single write.
use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering::Relaxed};

pub struct Tracked<A>(pub A);

thread_local! {
    static CAPTURE: Cell<bool> = const { Cell::new(false) };
    static LAST: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
    static LOCAL_PERIOD: Cell<Option<u64>> = const { Cell::new(None) };
    static LEFT: Cell<u64> = const { Cell::new(0) };
    static LIVE: Cell<i64> = const { Cell::new(0) };
    static ALLOC: Cell<u64> = const { Cell::new(0) };
}

static FD: AtomicI32 = AtomicI32::new(-1);
static PERIOD: AtomicU64 = AtomicU64::new(0);

/// Capture the backing allocation during a map insertion. Hash/Eq of hc
/// keys are allocation-free. Never inspect the private layout of a map.
pub(crate) fn capture<T>(f: impl FnOnce() -> T) -> (T, (usize, usize)) {
    LAST.set((0, 0));
    CAPTURE.set(true);
    let result = f();
    CAPTURE.set(false);
    (result, LAST.get())
}

pub(crate) fn totals() -> (u64, i64) {
    (ALLOC.get(), LIVE.get())
}

pub fn init() {
    #[cfg(target_os = "linux")]
    if let Ok(path) = std::env::var("AITP_ALLOC_FILE") {
        use std::os::fd::IntoRawFd;
        let file = std::fs::File::create(path).expect("create allocation stream");
        let period = std::env::var("AITP_ALLOC_PERIOD").ok()
            .and_then(|s| s.parse::<u64>().ok()).unwrap_or(1 << 20).max(1);
        PERIOD.store(period, Relaxed);
        LOCAL_PERIOD.set(Some(period));
        // Process-owned stream. Keeping this FD open until exit avoids racing
        // allocations during thread teardown.
        FD.store(file.into_raw_fd(), Relaxed);
    }
}

#[cfg(target_os = "linux")]
#[cold]
fn sample(bytes: usize, weight: u64, op: u64) {
    use std::ffi::c_void;
    struct Stack { data: [u64; 36], next: usize }
    unsafe extern "C" {
        fn _Unwind_Backtrace(cb: extern "C" fn(*mut c_void, *mut c_void) -> i32, arg: *mut c_void) -> i32;
        fn _Unwind_GetIP(ctx: *mut c_void) -> usize;
    }
    extern "C" fn frame(ctx: *mut c_void, arg: *mut c_void) -> i32 {
        // SAFETY: _Unwind_Backtrace calls us synchronously on the same stack.
        let stack = unsafe { &mut *arg.cast::<Stack>() };
        if stack.next >= stack.data.len() { return 5; }
        stack.data[stack.next] = unsafe { _Unwind_GetIP(ctx) }.saturating_sub(1) as u64;
        stack.next += 1;
        0
    }
    let mut stack = Stack { data: [0; 36], next: 4 };
    let fd = FD.load(Relaxed);
    if fd < 0 { return; }
    unsafe {
        stack.data[0] = libc::syscall(libc::SYS_gettid) as u64;
        stack.data[1] = bytes as u64;
        stack.data[2] = weight;
        stack.data[3] = op;
        _Unwind_Backtrace(frame, (&raw mut stack).cast());
        let n = std::mem::size_of_val(&stack.data);
        if libc::write(fd, stack.data.as_ptr().cast(), n) != n as isize {
            FD.store(-2, Relaxed);
        }
    }
}

pub fn check_stream() {
    assert_ne!(FD.load(Relaxed), -2, "incomplete allocation samples");
}

#[inline]
fn allocated(p: *mut u8, bytes: usize, old: usize, op: u64) {
    if p.is_null() { return; }
    if CAPTURE.get() { LAST.set((p as usize, bytes)); }
    LIVE.set(LIVE.get().wrapping_add(bytes as i64).wrapping_sub(old as i64));
    ALLOC.set(ALLOC.get().wrapping_add(bytes as u64));
    #[cfg(target_os = "linux")]
    {
        let period = LOCAL_PERIOD.get().unwrap_or_else(|| {
            let value = PERIOD.load(Relaxed);
            LOCAL_PERIOD.set(Some(value));
            value
        });
        if period == 0 || BUSY.get() { return; }
        let mut left = LEFT.get();
        if left == 0 {
            // Different sampling phases across workers with identical workloads.
            let tid = unsafe { libc::syscall(libc::SYS_gettid) as u64 };
            left = 1 + tid.wrapping_mul(0x9e3779b97f4a7c15) % period;
        }
        if (bytes as u64) < left {
            LEFT.set(left - bytes as u64);
            return;
        }
        let over = bytes as u64 - left;
        LEFT.set(period - over % period);
        BUSY.set(true);
        sample(bytes, 1 + over / period, op);
        BUSY.set(false);
    }
    #[cfg(not(target_os = "linux"))]
    let _ = op;
}

// SAFETY: all pointers and layouts are forwarded unchanged to the same allocator.
unsafe impl<A: GlobalAlloc> GlobalAlloc for Tracked<A> {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { self.0.alloc(layout) };
        allocated(p, layout.size(), 0, 0);
        p
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { self.0.alloc_zeroed(layout) };
        allocated(p, layout.size(), 0, 1);
        p
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        let p = unsafe { self.0.realloc(ptr, layout, n) };
        allocated(p, n, layout.size(), 2);
        p
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.set(LIVE.get().wrapping_sub(layout.size() as i64));
        unsafe { self.0.dealloc(ptr, layout) };
    }
}

/// Actual allocator accounting, separate from Rust layout sizes and kernel RSS.
pub(crate) fn snapshot() -> serde_json::Value {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        #[repr(C)]
        struct MallInfo {
            arena: usize, ordblks: usize, smblks: usize, hblks: usize, hblkhd: usize,
            usmblks: usize, fsmblks: usize, uordblks: usize, fordblks: usize, keepcost: usize,
        }
        unsafe extern "C" { fn mallinfo2() -> MallInfo; }
        let m = unsafe { mallinfo2() };
        return serde_json::json!({"allocator":"glibc", "arena_bytes":m.arena,
            "in_use_bytes":m.uordblks, "free_bytes":m.fordblks,
            "mmap_bytes":m.hblkhd, "mmaps":m.hblks, "releasable_bytes":m.keepcost});
    }
    #[cfg(all(target_os = "linux", target_env = "musl", not(feature = "profile")))]
    if MI_ACTIVE.load(Relaxed) {
        unsafe extern "C" {
            fn mi_process_info(elapsed: *mut usize, user: *mut usize, system: *mut usize,
                rss: *mut usize, peak_rss: *mut usize, commit: *mut usize,
                peak_commit: *mut usize, faults: *mut usize);
        }
        let mut info = [0usize; 8];
        unsafe {
            let p = info.as_mut_ptr();
            mi_process_info(p, p.add(1), p.add(2), p.add(3), p.add(4), p.add(5), p.add(6), p.add(7));
        }
        return serde_json::json!({"allocator":"mimalloc", "commit_bytes":info[5],
            "peak_commit_bytes":info[6], "page_faults":info[7]});
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    serde_json::json!({"allocator":"system"})
}

static MI_ACTIVE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn select_mimalloc() { MI_ACTIVE.store(true, Relaxed); }

#[cfg(all(target_os = "linux", target_env = "musl", not(feature = "profile")))]
pub fn dump_mimalloc() {
    if !MI_ACTIVE.load(Relaxed) { return; }
    let Ok(path) = std::env::var("AITP_MI_STATS") else { return };
    use std::ffi::{CStr, c_char, c_void};
    use std::os::fd::AsRawFd;
    // The bundled mimalloc has no `mi_stats_merge`: threads merge their
    // statistics into the process's as they exit, and the workers have.
    unsafe extern "C" {
        fn mi_stats_print_out(cb: extern "C" fn(*const c_char, *mut c_void), arg: *mut c_void);
    }
    extern "C" fn write(text: *const c_char, arg: *mut c_void) {
        if !text.is_null() {
            unsafe {
                let bytes = CStr::from_ptr(text).to_bytes();
                libc::write(*arg.cast::<i32>(), bytes.as_ptr().cast(), bytes.len());
            }
        }
    }
    let file = std::fs::File::create(path).expect("create mimalloc stats");
    let mut fd = file.as_raw_fd();
    unsafe {
        mi_stats_print_out(write, (&raw mut fd).cast());
    }
}
