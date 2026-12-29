//! One line on standard error about the run of a large input: how the input
//! was read, what the machine had free, and where the time went.
//!
//! The Arena keeps standard error with each result, and its runners are not
//! the machines at hand: their memory is mostly taken by other files and
//! their processors differ from run to run. `AITP_REPORT=1` prints the line
//! for any input read by the parallel loader, `AITP_REPORT=0` for none.

use std::{sync::Mutex, time::Instant};

/// Inputs of at least this many bytes are reported unasked.
const LARGE: u64 = 1 << 30;

/// The process and the machine at one moment.
#[derive(Clone, Copy, Default)]
struct Moment {
    wall: f64,
    user: f64,
    system: f64,
    major: i64,
    waits: i64,
    /// Pages scanned for reclaim by the kernel's thread and by threads that
    /// waited for memory, over the whole machine.
    scanned: [u64; 2],
}

struct State {
    started: Instant,
    head: String,
    input: String,
    last: Moment,
    phases: Vec<(&'static str, Moment)>,
}

static STATE: Mutex<Option<State>> = Mutex::new(None);

#[cfg(target_os = "linux")]
fn moment(started: Instant) -> Moment {
    // SAFETY: `getrusage` fills the structure it is given.
    let usage = unsafe {
        let mut usage: libc::rusage = std::mem::zeroed();
        libc::getrusage(libc::RUSAGE_SELF, &mut usage);
        usage
    };
    let seconds = |t: libc::timeval| t.tv_sec as f64 + t.tv_usec as f64 / 1e6;
    let mut scanned = [0u64; 2];
    if let Ok(text) = std::fs::read_to_string("/proc/vmstat") {
        for line in text.lines() {
            let Some((key, value)) = line.split_once(' ') else { continue };
            let at = match key {
                "pgscan_kswapd" => 0,
                "pgscan_direct" => 1,
                _ => continue,
            };
            scanned[at] = value.parse().unwrap_or(0);
        }
    }
    Moment {
        wall: started.elapsed().as_secs_f64(),
        user: seconds(usage.ru_utime),
        system: seconds(usage.ru_stime),
        major: usage.ru_majflt,
        waits: usage.ru_nvcsw,
        scanned,
    }
}

#[cfg(not(target_os = "linux"))]
fn moment(started: Instant) -> Moment {
    Moment { wall: started.elapsed().as_secs_f64(), ..Moment::default() }
}

/// A value of `/proc/meminfo`, in MB.
fn meminfo(text: &str, key: &str) -> u64 {
    text.lines()
        .find_map(|line| line.strip_prefix(key)?.strip_prefix(':'))
        .and_then(|rest| rest.split_whitespace().next()?.parse::<u64>().ok())
        .map_or(0, |kb| kb / 1024)
}

fn machine() -> String {
    let read = |path: &str| std::fs::read_to_string(path).map(|s| s.trim().to_owned()).ok();
    let mut out = String::new();
    if let Some(release) = read("/proc/sys/kernel/osrelease") {
        out.push_str(&format!(", Linux {release}"));
    }
    for (level, index) in [(2, 2), (3, 3)] {
        if let Some(size) = read(&format!("/sys/devices/system/cpu/cpu0/cache/index{index}/size")) {
            out.push_str(&format!(", L{level} {size}"));
        }
    }
    if let Some(memory) = read("/proc/meminfo") {
        out.push_str(&format!(
            "; at first {} MB free and {} MB of files",
            meminfo(&memory, "MemFree"),
            meminfo(&memory, "Cached")
        ));
    }
    out
}

/// Begin the report of an input of `bytes` bytes checked on `threads`.
pub(crate) fn start(bytes: u64, threads: usize) {
    let wanted = match std::env::var("AITP_REPORT").as_deref() {
        Ok("0") => false,
        Ok(_) => true,
        Err(_) => bytes >= LARGE,
    };
    if !wanted {
        return;
    }
    let started = Instant::now();
    *STATE.lock().unwrap() = Some(State {
        started,
        head: format!("{} MB, {threads} threads{}", bytes >> 20, machine()),
        input: String::new(),
        last: moment(started),
        phases: Vec::new(),
    });
}

/// How the input is read: past the page cache or through it, and how many of
/// `places` places of it were in memory.
pub(crate) fn input(direct: bool, resident: Option<usize>, places: usize) {
    if let Some(state) = STATE.lock().unwrap().as_mut() {
        let how = if direct { "read past the page cache" } else { "mapped" };
        state.input = match resident {
            Some(n) => format!("; {how}, {n} of {places} places in memory"),
            None => format!("; {how}"),
        };
    }
}

/// End the phase `name`: what was spent since the phase before.
pub(crate) fn phase(name: &'static str) {
    if let Some(state) = STATE.lock().unwrap().as_mut() {
        let now = moment(state.started);
        let last = state.last;
        state.phases.push((
            name,
            Moment {
                wall: now.wall - last.wall,
                user: now.user - last.user,
                system: now.system - last.system,
                major: now.major - last.major,
                waits: now.waits - last.waits,
                scanned: [
                    now.scanned[0].wrapping_sub(last.scanned[0]),
                    now.scanned[1].wrapping_sub(last.scanned[1]),
                ],
            },
        ));
        state.last = now;
    }
}

/// Print the line.
pub(crate) fn finish() {
    let Some(state) = STATE.lock().unwrap().take() else {
        return;
    };
    let mut line = format!("[aitp] {}{}", state.head, state.input);
    for (name, m) in &state.phases {
        line.push_str(&format!(
            "; {name}: {:.3} s, CPU {:.2} + {:.2} s, {} major faults, {} waits, {} + {} pages scanned",
            m.wall, m.user, m.system, m.major, m.waits, m.scanned[0], m.scanned[1]
        ));
    }
    eprintln!("{line}");
}
