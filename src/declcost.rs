//! Per-declaration cost, for profiling: with `AITP_DECL_COST=<path>`, every
//! checked declaration's user-space instruction count (from the thread's
//! hardware counter; nanoseconds where the machine has none) is written to
//! `<path>` as `line<TAB>cost<TAB>name` lines when checking ends.
use std::sync::{Mutex, OnceLock};

static PATH: OnceLock<Option<String>> = OnceLock::new();
static ROWS: Mutex<Vec<(usize, u64, &'static str)>> = Mutex::new(Vec::new());

pub fn enabled() -> bool {
    PATH.get_or_init(|| std::env::var("AITP_DECL_COST").ok()).is_some()
}

/// A per-thread counter of the user-space instructions this thread retires.
pub struct Counter {
    #[cfg(target_os = "linux")]
    fd: i32,
    clock: std::time::Instant,
}

impl Counter {
    pub fn new() -> Self {
        Self {
            #[cfg(target_os = "linux")]
            fd: open_instructions(),
            clock: std::time::Instant::now(),
        }
    }

    pub fn read(&self) -> u64 {
        #[cfg(target_os = "linux")]
        if self.fd >= 0 {
            let mut value = 0u64;
            let n = unsafe { libc::read(self.fd, (&raw mut value).cast(), 8) };
            if n == 8 {
                return value;
            }
        }
        self.clock.elapsed().as_nanos() as u64
    }
}

impl Default for Counter {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Counter {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        if self.fd >= 0 {
            unsafe { libc::close(self.fd) };
        }
    }
}

#[cfg(target_os = "linux")]
fn open_instructions() -> i32 {
    // perf_event_attr up to `config1` (PERF_ATTR_SIZE_VER0, 64 bytes).
    #[repr(C)]
    struct Attr {
        kind: u32,
        size: u32,
        config: u64,
        sample_period: u64,
        sample_type: u64,
        read_format: u64,
        flags: u64,
        wakeup_events: u32,
        bp_type: u32,
        config1: u64,
    }
    let attr = Attr {
        kind: 0,   // PERF_TYPE_HARDWARE
        size: 64,
        config: 1, // PERF_COUNT_HW_INSTRUCTIONS
        sample_period: 0,
        sample_type: 0,
        read_format: 0,
        flags: (1 << 5) | (1 << 6), // exclude_kernel, exclude_hv
        wakeup_events: 0,
        bp_type: 0,
        config1: 0,
    };
    let fd = unsafe {
        libc::syscall(libc::SYS_perf_event_open, &raw const attr, 0, -1, -1, 0u64)
    };
    fd as i32
}

pub fn record(rows: Vec<(usize, u64, &'static str)>) {
    ROWS.lock().unwrap().extend(rows);
}

/// Write what the workers recorded, in file order.
pub fn write() {
    let Some(Some(path)) = PATH.get() else {
        return;
    };
    let mut rows = std::mem::take(&mut *ROWS.lock().unwrap());
    rows.sort_unstable_by_key(|row| row.0);
    let mut text = String::new();
    for (line, cost, name) in rows {
        text.push_str(&format!("{line}\t{cost}\t{name}\n"));
    }
    if let Err(err) = std::fs::write(path, text) {
        eprintln!("[aitp] cannot write {path}: {err}");
    }
}
