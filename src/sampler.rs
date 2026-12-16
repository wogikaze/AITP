//! A sampling profiler for development, enabled by `AITP_PROFILE=<file>`.
//!
//! On every `SIGPROF` tick (1 kHz of CPU time) the handler records the
//! interrupted instruction and the return addresses of the frame-pointer
//! chain of the thread that started profiling. Build with
//! `RUSTFLAGS="-C force-frame-pointers=yes"` for callers to be recorded.
//! `scripts/profile-report.py` turns the file into a flat and inclusive
//! profile. Linux on x86-64 only; the handler only reads memory and writes
//! to a static buffer.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};

const FRAMES: usize = 48;
const SAMPLES: usize = 1 << 17;

static mut BUFFER: [[u64; FRAMES]; SAMPLES] = [[0; FRAMES]; SAMPLES];
static NEXT: AtomicUsize = AtomicUsize::new(0);
static STACK_TOP: AtomicU64 = AtomicU64::new(0);

#[repr(C)]
struct SigAction {
    handler: usize,
    flags: u64,
    restorer: usize,
    mask: [u64; 16],
}

#[repr(C)]
struct Timeval {
    sec: i64,
    usec: i64,
}

#[repr(C)]
struct Itimerval {
    interval: Timeval,
    value: Timeval,
}

unsafe extern "C" {
    fn sigaction(signal: i32, action: *const SigAction, old: *mut SigAction) -> i32;
    fn setitimer(which: i32, value: *const Itimerval, old: *mut Itimerval) -> i32;
}

const SIGPROF: i32 = 27;
const ITIMER_PROF: i32 = 2;
const SA_SIGINFO: u64 = 4;
const SA_RESTART: u64 = 0x1000_0000;

extern "C" fn handler(_: i32, _: *mut u8, context: *mut u8) {
    let index = NEXT.fetch_add(1, Relaxed);
    if index >= SAMPLES {
        return;
    }
    // ucontext_t on x86-64: the general registers start at byte 40;
    // RSP is register 15, RBP 10 and RIP 16.
    let read = |register: usize| unsafe { *(context.add(40 + 8 * register) as *const u64) };
    let (rip, rsp, mut rbp) = (read(16), read(15), read(10));
    let top = STACK_TOP.load(Relaxed);
    let sample = unsafe { &mut (*std::ptr::addr_of_mut!(BUFFER))[index] };
    sample[0] = rip;
    let mut frames = 1;
    // Only the profiled thread's stack, between the interrupted stack
    // pointer and the top recorded when profiling started.
    let on_stack = |address: u64| address >= rsp && address + 16 <= top && rsp + (1 << 31) > top;
    while frames < FRAMES && rbp % 8 == 0 && on_stack(rbp) {
        let next = unsafe { *(rbp as *const u64) };
        let ret = unsafe { *((rbp + 8) as *const u64) };
        sample[frames] = ret;
        frames += 1;
        if next <= rbp {
            break;
        }
        rbp = next;
    }
}

/// Start profiling the calling thread, if requested.
pub fn start() {
    if std::env::var_os("AITP_PROFILE").is_none() {
        return;
    }
    let marker = 0u64;
    STACK_TOP.store(std::ptr::addr_of!(marker) as u64 + (1 << 16), Relaxed);
    let action = SigAction {
        handler: handler as *const () as usize,
        flags: SA_SIGINFO | SA_RESTART,
        restorer: 0,
        mask: [0; 16],
    };
    let tick = Timeval { sec: 0, usec: 1000 };
    let timer = Itimerval {
        interval: Timeval { ..tick },
        value: tick,
    };
    unsafe {
        sigaction(SIGPROF, &action, std::ptr::null_mut());
        setitimer(ITIMER_PROF, &timer, std::ptr::null_mut());
    }
}

/// Stop profiling and write the samples, with the executable's mappings.
pub fn finish() {
    let Some(path) = std::env::var_os("AITP_PROFILE") else {
        return;
    };
    let off = Itimerval {
        interval: Timeval { sec: 0, usec: 0 },
        value: Timeval { sec: 0, usec: 0 },
    };
    unsafe { setitimer(ITIMER_PROF, &off, std::ptr::null_mut()) };
    let count = NEXT.load(Relaxed).min(SAMPLES);
    let mut out = String::new();
    let exe = std::fs::read_link("/proc/self/exe").unwrap_or_default();
    let exe = exe.to_string_lossy().into_owned();
    if let Ok(maps) = std::fs::read_to_string("/proc/self/maps") {
        for line in maps.lines().filter(|line| line.ends_with(exe.as_str())) {
            out.push_str("map ");
            out.push_str(line);
            out.push('\n');
        }
    }
    for index in 0..count {
        let sample = unsafe { &(*std::ptr::addr_of!(BUFFER))[index] };
        let frames: Vec<String> = sample
            .iter()
            .take_while(|&&address| address != 0)
            .map(|address| format!("{address:x}"))
            .collect();
        out.push_str(&frames.join(" "));
        out.push('\n');
    }
    let _ = std::fs::write(path, out);
}
