//! Runtime diagnostics: progress, the kernel's phase stack, performance
//! counters, stall detection and on-demand snapshots.
//!
//! The kernel publishes its state through atomics that a monitor thread reads
//! without ever waiting for the kernel. Anything that needs the kernel's own
//! data (expressions, caches) is produced by the kernel thread itself when the
//! monitor requests a snapshot: the kernel polls one flag in `tick`.
//!
//! Levels (`AITP_DIAG`): `off` (default), `basic` (progress, current
//! declaration, memory), `detailed` (phase stack, counters, sampled phase
//! times, stall detection, snapshots), `trace` (also exact phase times,
//! per-declaration events and a bounded trace of slow calls). Human-readable
//! output goes to stderr, NDJSON events to `AITP_DIAG_LOG`.

use std::{
    fs::File,
    io::{BufWriter, Write},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, Ordering::Relaxed},
    },
    time::{Duration, Instant},
};

pub const OFF: u8 = 0;
pub const BASIC: u8 = 1;
pub const DETAILED: u8 = 2;
pub const TRACE: u8 = 3;

static LEVEL: AtomicU8 = AtomicU8::new(OFF);
/// Set when the kernel must call `Kernel::diag_tick` from `tick`.
static POLL: AtomicBool = AtomicBool::new(false);

#[inline]
pub fn level() -> u8 {
    LEVEL.load(Relaxed)
}

thread_local! {
    /// Set on parallel checker threads: the phase stack and kernel snapshots
    /// follow only the main checker thread.
    static WORKER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Mark this thread as a parallel worker (see `WORKER`).
pub fn worker_thread() {
    WORKER.with(|worker| worker.set(true));
}

#[inline]
pub fn detailed() -> bool {
    level() >= DETAILED && !WORKER.with(std::cell::Cell::get)
}

#[inline]
pub fn poll() -> bool {
    POLL.load(Relaxed) && !WORKER.with(std::cell::Cell::get)
}

// ---------------------------------------------------------------------------
// Phases

macro_rules! phases {
    ($($variant:ident => $label:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(u8)]
        pub enum Phase { $($variant),* }
        pub const PHASE_NAMES: &[&str] = &[$($label),*];
    };
}

phases! {
    Read => "read",
    Decode => "json_decode",
    Build => "build_expr",
    Intern => "arena_intern",
    Environment => "environment",
    Declaration => "declaration",
    Inductive => "inductive",
    Infer => "infer_type",
    Check => "check",
    Whnf => "whnf",
    CheapWhnf => "whnf_core",
    CoreWhnf => "whnf_core_major",
    DefEq => "is_def_eq",
    Subst => "instantiate",
    LevelEq => "level_compare",
    Recursor => "recursor_reduction",
    Native => "nat_native",
    Eval => "evaluator",
}

const PHASES: usize = PHASE_NAMES.len();

macro_rules! counters {
    ($($variant:ident => $label:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(u8)]
        pub enum Counter { $($variant),* }
        pub const COUNTER_NAMES: &[&str] = &[$($label),*];
    };
}

counters! {
    Beta => "beta",
    Delta => "delta",
    Iota => "iota",
    Zeta => "zeta",
    Proj => "proj",
    Native => "nat_native",
    Quot => "quot",
    Eta => "eta",
    StructEta => "struct_eta",
    ProofIrrelevance => "proof_irrelevance",
    Rewrite => "subst_rebuild",
    InternHit => "intern_hit",
    InternMiss => "intern_miss",
    WhnfHit => "whnf_cache_hit",
    WhnfMiss => "whnf_cache_miss",
    DefEqHit => "defeq_cache_hit",
    DefEqMiss => "defeq_cache_miss",
    InferHit => "infer_cache_hit",
    InferMiss => "infer_cache_miss",
    InstantiateHit => "instantiate_cache_hit",
    InstantiateMiss => "instantiate_cache_miss",
    EnvLookup => "env_lookup",
    LevelsCreated => "symbols_created",
    EvalStep => "eval_steps_x16",
}

const COUNTERS: usize = COUNTER_NAMES.len();

#[allow(clippy::declare_interior_mutable_const)]
const ZERO: AtomicU64 = AtomicU64::new(0);
static COUNTS: [AtomicU64; COUNTERS] = [ZERO; COUNTERS];
static PHASE_CALLS: [AtomicU64; PHASES] = [ZERO; PHASES];
/// Monitor samples (one per millisecond in `detailed`): innermost phase
/// (exclusive) and every phase on the visible stack (inclusive).
static SAMPLES_EXCLUSIVE: [AtomicU64; PHASES] = [ZERO; PHASES];
static SAMPLES_INCLUSIVE: [AtomicU64; PHASES] = [ZERO; PHASES];
static SAMPLES: AtomicU64 = AtomicU64::new(0);
/// Exact nanoseconds per phase in `trace`.
static NANOS_EXCLUSIVE: [AtomicU64; PHASES] = [ZERO; PHASES];
static NANOS_INCLUSIVE: [AtomicU64; PHASES] = [ZERO; PHASES];

#[inline]
pub fn count(counter: Counter) {
    if detailed() {
        COUNTS[counter as usize].fetch_add(1, Relaxed);
    }
}

/// The phase stack. Only the 128 outermost and the 32 innermost frames are
/// kept; the depth counts all of them.
const SLOTS: usize = 160;
const HEAD: usize = 128;
#[allow(clippy::declare_interior_mutable_const)]
const ZERO8: AtomicU8 = AtomicU8::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ZERO32: AtomicU32 = AtomicU32::new(0);
static STACK_DEPTH: AtomicU32 = AtomicU32::new(0);
static FRAME_PHASE: [AtomicU8; SLOTS] = [ZERO8; SLOTS];
static FRAME_EXPR: [AtomicU32; SLOTS] = [ZERO32; SLOTS];
static FRAME_OTHER: [AtomicU32; SLOTS] = [ZERO32; SLOTS];
static FRAME_SERIAL: [AtomicU32; SLOTS] = [ZERO32; SLOTS];
static NEXT_SERIAL: AtomicU32 = AtomicU32::new(1);

fn slot(depth: usize) -> usize {
    if depth < HEAD {
        depth
    } else {
        HEAD + (depth - HEAD) % (SLOTS - HEAD)
    }
}

/// An entered phase; leaving it (on drop) returns to the parent phase.
#[must_use]
pub struct Frame(bool);

#[inline]
pub fn enter(phase: Phase, expr: u32, other: u32) -> Frame {
    if !detailed() {
        return Frame(false);
    }
    enter_slow(phase, expr, other);
    Frame(true)
}

fn enter_slow(phase: Phase, expr: u32, other: u32) {
    let depth = STACK_DEPTH.load(Relaxed) as usize;
    let slot = slot(depth);
    let serial = NEXT_SERIAL.load(Relaxed);
    NEXT_SERIAL.store(serial.wrapping_add(1), Relaxed);
    FRAME_PHASE[slot].store(phase as u8, Relaxed);
    FRAME_EXPR[slot].store(expr, Relaxed);
    FRAME_OTHER[slot].store(other, Relaxed);
    FRAME_SERIAL[slot].store(serial, Relaxed);
    STACK_DEPTH.store(depth as u32 + 1, Relaxed);
    PHASE_CALLS[phase as usize].fetch_add(1, Relaxed);
    if level() >= TRACE {
        trace::enter(phase);
    }
}

impl Drop for Frame {
    #[inline]
    fn drop(&mut self) {
        if self.0 {
            let depth = STACK_DEPTH.load(Relaxed);
            STACK_DEPTH.store(depth.saturating_sub(1), Relaxed);
            if level() >= TRACE {
                trace::exit(depth as usize);
            }
        }
    }
}

/// Exact phase timing for `trace`, on the kernel thread.
mod trace {
    use super::*;
    use std::cell::RefCell;

    struct Open {
        phase: Phase,
        started: Instant,
        children: u64,
    }

    thread_local! {
        static OPEN: RefCell<Vec<Open>> = const { RefCell::new(Vec::new()) };
        static ACTIVE: RefCell<[u32; PHASES]> = const { RefCell::new([0; PHASES]) };
    }

    pub(super) fn enter(phase: Phase) {
        OPEN.with(|open| {
            open.borrow_mut().push(Open {
                phase,
                started: Instant::now(),
                children: 0,
            })
        });
        ACTIVE.with(|active| active.borrow_mut()[phase as usize] += 1);
    }

    pub(super) fn exit(depth: usize) {
        let Some(frame) = OPEN.with(|open| open.borrow_mut().pop()) else {
            return;
        };
        let nanos = frame.started.elapsed().as_nanos() as u64;
        let phase = frame.phase as usize;
        let outermost = ACTIVE.with(|active| {
            let mut active = active.borrow_mut();
            active[phase] -= 1;
            active[phase] == 0
        });
        // Recursive phases count their inclusive time once.
        if outermost {
            NANOS_INCLUSIVE[phase].fetch_add(nanos, Relaxed);
        }
        NANOS_EXCLUSIVE[phase].fetch_add(nanos.saturating_sub(frame.children), Relaxed);
        OPEN.with(|open| {
            if let Some(parent) = open.borrow_mut().last_mut() {
                parent.children += nanos;
            }
        });
        super::slow_call(frame.phase, depth, nanos);
    }
}

// ---------------------------------------------------------------------------
// Progress state

static STARTED: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
static INPUT: Mutex<String> = Mutex::new(String::new());
static INPUT_SIZE: AtomicU64 = AtomicU64::new(0);
static BYTES_READ: AtomicU64 = AtomicU64::new(0);
static LINE: AtomicU64 = AtomicU64::new(0);
static DECLARATIONS: AtomicU64 = AtomicU64::new(0);
/// Nanoseconds since start at which the current declaration began; 0 when
/// none is being checked.
static DECL_STARTED: AtomicU64 = AtomicU64::new(0);
static DECL_LINE: AtomicU64 = AtomicU64::new(0);
static DECL_SERIAL: AtomicU64 = AtomicU64::new(0);
/// The current declaration's (mangled) name and kind (owned because the worker
/// thread's interner frees interned name strings on exit).
static DECL: Mutex<(String, &'static str)> = Mutex::new((String::new(), ""));
static LAST_PROGRESS: AtomicU64 = AtomicU64::new(0);
static ARENA_NODES: AtomicU64 = AtomicU64::new(0);
static RECURSION: AtomicU64 = AtomicU64::new(0);
static MAX_RECURSION: AtomicU64 = AtomicU64::new(0);
static SNAPSHOT_REQUEST: AtomicBool = AtomicBool::new(false);
static SIGNALLED: AtomicBool = AtomicBool::new(false);
static STOP: AtomicBool = AtomicBool::new(false);
static TRACE_EVENTS: AtomicU64 = AtomicU64::new(0);

fn now() -> u64 {
    STARTED
        .get()
        .map_or(0, |started| started.elapsed().as_nanos() as u64)
        .max(1)
}

#[inline]
pub fn read_bytes(bytes: usize, line: u64) {
    if level() >= BASIC {
        BYTES_READ.fetch_add(bytes as u64 + 1, Relaxed);
        LINE.store(line, Relaxed);
    }
}

/// Counters at the start of the current declaration, for per-declaration
/// differences.
pub struct DeclarationStart {
    started: u64,
    counts: [u64; COUNTERS],
    calls: [u64; PHASES],
}

pub fn declaration_start(name: &'static str, kind: &'static str) -> Option<DeclarationStart> {
    if level() < BASIC {
        return None;
    }
    let started = now();
    if let Ok(mut decl) = DECL.lock() {
        decl.0.clear();
        decl.0.push_str(name);
        decl.1 = kind;
    }
    DECL_LINE.store(LINE.load(Relaxed), Relaxed);
    DECL_SERIAL.fetch_add(1, Relaxed);
    DECL_STARTED.store(started, Relaxed);
    LAST_PROGRESS.store(started, Relaxed);
    TRACE_EVENTS.store(0, Relaxed);
    if level() >= TRACE {
        log(serde_json::json!({
            "event": "declaration_start", "t": secs(started), "name": demangle(name),
            "kind": kind, "line": DECL_LINE.load(Relaxed),
        }));
    }
    Some(DeclarationStart {
        started,
        counts: std::array::from_fn(|i| COUNTS[i].load(Relaxed)),
        calls: std::array::from_fn(|i| PHASE_CALLS[i].load(Relaxed)),
    })
}

pub fn declaration_end(start: Option<DeclarationStart>, arena_nodes: usize) {
    let Some(start) = start else {
        return;
    };
    let ended = now();
    DECLARATIONS.fetch_add(1, Relaxed);
    DECL_STARTED.store(0, Relaxed);
    LAST_PROGRESS.store(ended, Relaxed);
    ARENA_NODES.store(arena_nodes as u64, Relaxed);
    let seconds = (ended - start.started) as f64 / 1e9;
    let slow = seconds >= slow_threshold();
    if !slow && level() < TRACE {
        return;
    }
    let (name, kind) = DECL
        .lock()
        .map(|decl| (decl.0.clone(), decl.1))
        .unwrap_or_default();
    let mut event = serde_json::json!({
        "event": if slow { "slow_declaration" } else { "declaration_end" },
        "t": secs(ended), "name": demangle(&name), "kind": kind,
        "line": DECL_LINE.load(Relaxed), "seconds": seconds,
    });
    if detailed() {
        event["counters"] = deltas(&start.counts, &COUNTS, COUNTER_NAMES);
        event["phase_calls"] = deltas(&start.calls, &PHASE_CALLS, PHASE_NAMES);
    }
    if slow {
        eprintln!(
            "[aitp] slow declaration: {kind} {} (line {}) took {seconds:.2}s",
            demangle(&name),
            DECL_LINE.load(Relaxed)
        );
    }
    log(event);
}

fn deltas(before: &[u64], now: &[AtomicU64], names: &[&str]) -> serde_json::Value {
    let mut map = serde_json::Map::new();
    for (i, name) in names.iter().enumerate() {
        let delta = now[i].load(Relaxed).saturating_sub(before[i]);
        if delta > 0 {
            map.insert((*name).into(), delta.into());
        }
    }
    map.into()
}

fn slow_threshold() -> f64 {
    std::env::var("AITP_DIAG_SLOW")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1.0)
}

/// Kernel-side state published from `tick` in `detailed`.
#[inline]
pub fn publish_tick(depth: usize, arena_nodes: usize) -> bool {
    RECURSION.store(depth as u64, Relaxed);
    if depth as u64 > MAX_RECURSION.load(Relaxed) {
        MAX_RECURSION.store(depth as u64, Relaxed);
    }
    ARENA_NODES.store(arena_nodes as u64, Relaxed);
    SNAPSHOT_REQUEST.load(Relaxed)
}

pub fn snapshot_taken() {
    SNAPSHOT_REQUEST.store(false, Relaxed);
    if level() < DETAILED {
        POLL.store(false, Relaxed);
    }
}

/// The frames of the phase stack, outermost first, as (depth, phase, expr,
/// other expr); `None` marks frames that are not kept.
/// A kept frame: (depth, phase, expression, other expression).
pub type FrameView = (usize, Phase, u32, u32);

pub fn frames() -> (usize, Vec<Option<FrameView>>) {
    let depth = STACK_DEPTH.load(Relaxed) as usize;
    let mut frames = Vec::new();
    let read = |d: usize| {
        let slot = slot(d);
        let phase = FRAME_PHASE[slot].load(Relaxed) as usize;
        let phase = PHASES_LIST[phase.min(PHASES - 1)];
        (
            d,
            phase,
            FRAME_EXPR[slot].load(Relaxed),
            FRAME_OTHER[slot].load(Relaxed),
        )
    };
    for d in 0..depth.min(HEAD) {
        frames.push(Some(read(d)));
    }
    if depth > HEAD {
        let tail = (depth - HEAD).min(SLOTS - HEAD);
        if depth - tail > HEAD {
            frames.push(None);
        }
        for d in depth - tail..depth {
            frames.push(Some(read(d)));
        }
    }
    (depth, frames)
}

const PHASES_LIST: [Phase; PHASES] = [
    Phase::Read,
    Phase::Decode,
    Phase::Build,
    Phase::Intern,
    Phase::Environment,
    Phase::Declaration,
    Phase::Inductive,
    Phase::Infer,
    Phase::Check,
    Phase::Whnf,
    Phase::CheapWhnf,
    Phase::CoreWhnf,
    Phase::DefEq,
    Phase::Subst,
    Phase::LevelEq,
    Phase::Recursor,
    Phase::Native,
    Phase::Eval,
];

// ---------------------------------------------------------------------------
// Bounded trace of slow calls (`trace`)

fn slow_call(phase: Phase, depth: usize, nanos: u64) {
    let threshold = 1_000_000 * trace_threshold_ms();
    if nanos < threshold || TRACE_EVENTS.fetch_add(1, Relaxed) >= 10_000 {
        return;
    }
    log(serde_json::json!({
        "event": "call", "t": secs(now()), "phase": PHASE_NAMES[phase as usize],
        "depth": depth, "ms": nanos as f64 / 1e6,
    }));
}

fn trace_threshold_ms() -> u64 {
    std::env::var("AITP_DIAG_TRACE_MS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(10)
}

// ---------------------------------------------------------------------------
// Log

static LOG: Mutex<Option<BufWriter<File>>> = Mutex::new(None);

pub fn log(event: serde_json::Value) {
    if let Ok(mut log) = LOG.lock()
        && let Some(writer) = log.as_mut()
    {
        let _ = serde_json::to_writer(&mut *writer, &event);
        let _ = writer.write_all(b"\n");
    }
}

fn flush() {
    if let Ok(mut log) = LOG.lock()
        && let Some(writer) = log.as_mut()
    {
        let _ = writer.flush();
    }
}

fn secs(nanos: u64) -> f64 {
    nanos as f64 / 1e9
}

// ---------------------------------------------------------------------------
// Names

/// `s4:Nats3:add` → `Nat.add`.
pub fn demangle(name: &str) -> String {
    let mut parts = Vec::new();
    let mut rest = name;
    while let Some(tag) = rest.chars().next() {
        let digits = rest[1..].bytes().take_while(u8::is_ascii_digit).count();
        let Ok(number) = rest[1..1 + digits].parse::<usize>() else {
            break;
        };
        match tag {
            's' => {
                let start = 2 + digits;
                let Some(part) = rest.get(start..start + number) else {
                    break;
                };
                parts.push(part.to_string());
                rest = &rest[start + number..];
            }
            'n' => {
                parts.push(number.to_string());
                rest = &rest[(2 + digits).min(rest.len())..];
            }
            _ => break,
        }
    }
    if parts.is_empty() {
        name.to_string()
    } else {
        parts.join(".")
    }
}

// ---------------------------------------------------------------------------
// Memory

struct Memory {
    rss: u64,
    peak: u64,
    heap: u64,
    mapped: u64,
}

#[cfg(target_env = "gnu")]
#[repr(C)]
struct MallInfo2 {
    arena: usize,
    ordblks: usize,
    smblks: usize,
    hblks: usize,
    hblkhd: usize,
    usmblks: usize,
    fsmblks: usize,
    uordblks: usize,
    fordblks: usize,
    keepcost: usize,
}

unsafe extern "C" {
    #[cfg(target_env = "gnu")]
    fn mallinfo2() -> MallInfo2;
    fn signal(signum: i32, handler: usize) -> usize;
}

fn memory(include_malloc: bool) -> Memory {
    let _ = include_malloc; // only sampled on glibc targets below
    let mut memory = Memory {
        rss: 0,
        peak: 0,
        heap: 0,
        mapped: 0,
    };
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            let value = || {
                line.split_whitespace()
                    .nth(1)
                    .and_then(|v| v.parse::<u64>().ok())
                    .unwrap_or(0)
                    * 1024
            };
            if line.starts_with("VmRSS:") {
                memory.rss = value();
            } else if line.starts_with("VmHWM:") {
                memory.peak = value();
            }
        }
    }
    // `mallinfo2()` acquires glibc's malloc arena locks and walks every heap
    // chunk, which can stall worker threads for seconds on fragmented heaps.
    // Only sample it when detailed diagnostics or a final summary asks for it.
    #[cfg(target_env = "gnu")]
    if include_malloc {
        // SAFETY: mallinfo2 has no preconditions; it reads allocator statistics.
        let info = unsafe { mallinfo2() };
        memory.heap = info.uordblks as u64;
        memory.mapped = info.hblkhd as u64;
    }
    memory
}

fn megabytes(bytes: u64) -> String {
    format!("{:.0} MB", bytes as f64 / 1e6)
}

// ---------------------------------------------------------------------------
// Monitor

extern "C" fn on_signal(_: i32) {
    // Only an atomic store: safe in a signal handler.
    SIGNALLED.store(true, Relaxed);
}

/// Start diagnostics according to `AITP_DIAG`; returns the monitor thread.
pub fn start(input: Option<&std::path::Path>) -> Option<std::thread::JoinHandle<()>> {
    let level = match std::env::var("AITP_DIAG").as_deref() {
        Ok("basic") => BASIC,
        Ok("detailed") => DETAILED,
        Ok("trace") => TRACE,
        _ => OFF,
    };
    if level == OFF {
        return None;
    }
    let _ = STARTED.set(Instant::now());
    LEVEL.store(level, Relaxed);
    POLL.store(level >= DETAILED, Relaxed);
    if let Some(input) = input {
        if let Ok(mut name) = INPUT.lock() {
            *name = input.display().to_string();
        }
        INPUT_SIZE.store(std::fs::metadata(input).map_or(0, |m| m.len()), Relaxed);
    }
    let path = std::env::var("AITP_DIAG_LOG")
        .unwrap_or_else(|_| format!("aitp-diag-{}.ndjson", std::process::id()));
    match File::create(&path) {
        Ok(file) => {
            if let Ok(mut log) = LOG.lock() {
                *log = Some(BufWriter::new(file));
            }
            eprintln!("[aitp] diagnostics level {level}, log {path}");
        }
        Err(err) => eprintln!("[aitp] cannot open diagnostics log {path}: {err}"),
    }
    // SAFETY: the handler only stores to an atomic. SIGUSR1 is 10 on Linux.
    unsafe {
        signal(10, on_signal as *const () as usize);
    }
    std::thread::Builder::new()
        .name("aitp-diag".into())
        .spawn(monitor)
        .ok()
}

struct Rates {
    at: u64,
    bytes: u64,
    declarations: u64,
    counts: [u64; COUNTERS],
    calls: [u64; PHASES],
    rss: u64,
    nodes: u64,
}

impl Rates {
    fn take(rss: u64) -> Self {
        Self {
            at: now(),
            bytes: BYTES_READ.load(Relaxed),
            declarations: DECLARATIONS.load(Relaxed),
            counts: std::array::from_fn(|i| COUNTS[i].load(Relaxed)),
            calls: std::array::from_fn(|i| PHASE_CALLS[i].load(Relaxed)),
            rss,
            nodes: ARENA_NODES.load(Relaxed),
        }
    }
}

fn monitor() {
    let tick = if detailed() {
        Duration::from_millis(1)
    } else {
        Duration::from_millis(50)
    };
    let mut last_report = Instant::now();
    let mut previous = Rates::take(0);
    let mut stall_serial = 0;
    let mut stall_next = 0u64;
    while !STOP.load(Relaxed) {
        std::thread::sleep(tick);
        if detailed() {
            sample();
        }
        if SIGNALLED.swap(false, Relaxed) {
            let memory = memory(detailed());
            report_stall("snapshot", &previous, &memory);
            SNAPSHOT_REQUEST.store(true, Relaxed);
            POLL.store(true, Relaxed);
            flush();
        }
        if last_report.elapsed() < Duration::from_secs(1) {
            continue;
        }
        last_report = Instant::now();
        let memory = memory(detailed());
        report_progress(&previous, &memory);
        if detailed() {
            let started = DECL_STARTED.load(Relaxed);
            let serial = DECL_SERIAL.load(Relaxed);
            let running = if started == 0 { 0 } else { now() - started };
            if started != 0 && running >= 1_000_000_000 {
                if serial != stall_serial {
                    stall_serial = serial;
                    stall_next = 0;
                }
                if running >= stall_next {
                    report_stall("stall", &previous, &memory);
                    SNAPSHOT_REQUEST.store(true, Relaxed);
                    stall_next = running + 5_000_000_000;
                }
            }
        }
        previous = Rates::take(memory.rss);
        flush();
    }
    flush();
}

fn sample() {
    let (_, frames) = frames();
    let Some(Some(innermost)) = frames.last() else {
        return;
    };
    SAMPLES.fetch_add(1, Relaxed);
    SAMPLES_EXCLUSIVE[innermost.1 as usize].fetch_add(1, Relaxed);
    let mut seen = [false; PHASES];
    for frame in frames.iter().flatten() {
        seen[frame.1 as usize] = true;
    }
    for (phase, seen) in seen.iter().enumerate() {
        if *seen {
            SAMPLES_INCLUSIVE[phase].fetch_add(1, Relaxed);
        }
    }
}

fn current_declaration() -> (String, &'static str, u64, f64) {
    let (name, kind) = DECL
        .try_lock()
        .map(|decl| (demangle(&decl.0), decl.1))
        .unwrap_or_else(|_| ("?".to_owned(), "?"));
    let started = DECL_STARTED.load(Relaxed);
    let running = if started == 0 {
        0.0
    } else {
        (now() - started) as f64 / 1e9
    };
    (name, kind, DECL_LINE.load(Relaxed), running)
}

fn report_progress(previous: &Rates, memory: &Memory) {
    let t = now();
    let interval = (t - previous.at).max(1) as f64 / 1e9;
    let bytes = BYTES_READ.load(Relaxed);
    let size = INPUT_SIZE.load(Relaxed);
    let declarations = DECLARATIONS.load(Relaxed);
    let bytes_rate = (bytes - previous.bytes) as f64 / interval;
    let decl_rate = (declarations - previous.declarations) as f64 / interval;
    let (name, kind, line, running) = current_declaration();
    let nodes = ARENA_NODES.load(Relaxed);
    let displayed_bytes = if size == 0 { bytes } else { bytes.min(size) };
    let percent = if size == 0 {
        0.0
    } else {
        (displayed_bytes as f64 * 100.0 / size as f64).min(100.0)
    };
    let input = INPUT.try_lock().map(|i| i.clone()).unwrap_or_default();
    let mut phase = String::new();
    if detailed() {
        let (depth, frames) = frames();
        if let Some(Some(frame)) = frames.last() {
            phase = format!(" | {} (depth {depth})", PHASE_NAMES[frame.1 as usize]);
        }
    }
    eprintln!(
        "[aitp {:.0}s] {} {percent:.1}% {}/{} | {:.1} MB/s | decls {declarations} ({decl_rate:.0}/s) | {kind} {name} line {line} {running:.1}s{phase} | rss {} peak {} | arena {:.2}M nodes",
        secs(t),
        std::path::Path::new(&input)
            .file_name()
            .map_or_else(|| input.clone(), |f| f.to_string_lossy().into_owned()),
        megabytes(displayed_bytes),
        megabytes(size),
        bytes_rate / 1e6,
        megabytes(memory.rss),
        megabytes(memory.peak),
        nodes as f64 / 1e6,
    );
    log(serde_json::json!({
        "event": "progress", "t": secs(t), "input": input, "bytes": bytes, "size": size,
        "percent": percent, "declarations": declarations, "bytes_per_s": bytes_rate,
        "declarations_per_s": decl_rate, "current": {"name": name, "kind": kind,
        "line": line, "seconds": running}, "rss": memory.rss, "peak_rss": memory.peak,
        "heap": memory.heap, "mmapped": memory.mapped, "arena_nodes": nodes,
    }));
}

fn report_stall(event: &str, previous: &Rates, memory: &Memory) {
    let t = now();
    let interval = (t - previous.at).max(1) as f64 / 1e9;
    let (name, kind, line, running) = current_declaration();
    let since_progress = (t - LAST_PROGRESS.load(Relaxed)) as f64 / 1e9;
    let (depth, frames) = frames();
    let mut stack = Vec::new();
    let mut human = Vec::new();
    for frame in &frames {
        match frame {
            None => {
                stack.push(serde_json::json!("…"));
                human.push("…".to_string());
            }
            Some((d, phase, expr, other)) => {
                stack.push(
                    serde_json::json!({"depth": d, "phase": PHASE_NAMES[*phase as usize],
                    "expr": expr, "other": other}),
                );
                human.push(PHASE_NAMES[*phase as usize].to_string());
            }
        }
    }
    human.dedup();
    let rate = |now: u64, before: u64| (now.saturating_sub(before)) as f64 / interval;
    let mut calls = serde_json::Map::new();
    let mut busiest = Vec::new();
    for (i, name) in PHASE_NAMES.iter().enumerate() {
        let total = PHASE_CALLS[i].load(Relaxed);
        if total > 0 {
            let per_second = rate(total, previous.calls[i]);
            calls.insert(
                (*name).into(),
                serde_json::json!({"total": total, "per_s": per_second}),
            );
            busiest.push((per_second, *name));
        }
    }
    busiest.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut counters = serde_json::Map::new();
    for (i, name) in COUNTER_NAMES.iter().enumerate() {
        let total = COUNTS[i].load(Relaxed);
        if total > 0 {
            counters.insert(
                (*name).into(),
                serde_json::json!({"total": total, "per_s": rate(total, previous.counts[i])}),
            );
        }
    }
    let nodes = ARENA_NODES.load(Relaxed);
    eprintln!(
        "[aitp {event}] {kind} {name} (line {line}) running {running:.1}s, last progress {since_progress:.1}s ago",
    );
    eprintln!("  stack depth {depth}: {}", human.join(" > "));
    eprintln!(
        "  recursion depth {} (max {}) | busiest: {}",
        RECURSION.load(Relaxed),
        MAX_RECURSION.load(Relaxed),
        busiest
            .iter()
            .take(5)
            .map(|(rate, name)| format!("{name} {rate:.0}/s"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    eprintln!(
        "  rss {} (+{}/s) | arena {:.2}M nodes (+{:.0}/s)",
        megabytes(memory.rss),
        megabytes((memory.rss.saturating_sub(previous.rss) as f64 / interval) as u64),
        nodes as f64 / 1e6,
        rate(nodes, previous.nodes)
    );
    log(serde_json::json!({
        "event": event, "t": secs(t), "name": name, "kind": kind, "line": line,
        "seconds": running, "since_progress": since_progress, "stack_depth": depth,
        "stack": stack, "recursion_depth": RECURSION.load(Relaxed),
        "max_recursion_depth": MAX_RECURSION.load(Relaxed), "phase_calls": calls,
        "counters": counters, "rss": memory.rss, "rss_per_s":
        memory.rss.saturating_sub(previous.rss) as f64 / interval,
        "arena_nodes": nodes, "arena_nodes_per_s": rate(nodes, previous.nodes),
    }));
}

/// Stop the monitor and write the summary. `error` is the failure message
/// together with its stable `ErrKind` code (`error.rs`), when classified.
pub fn finish(
    monitor: Option<std::thread::JoinHandle<()>>,
    error: Option<(&str, Option<&'static str>)>,
) {
    let Some(monitor) = monitor else {
        return;
    };
    STOP.store(true, Relaxed);
    let _ = monitor.join();
    let t = now();
    let memory = memory(detailed());
    if let Some((error, error_kind)) = error {
        let (name, kind, line, _) = current_declaration();
        // `error_kind` is the machine-readable rejection category. For
        // classified errors it also fills `kind` (the declaration kind stays
        // available as `decl_kind`), so consumers can read either field.
        log(
            serde_json::json!({"event": "error", "t": secs(t), "message": error,
            "name": name, "kind": error_kind.unwrap_or(kind), "decl_kind": kind,
            "error_kind": error_kind, "line": line}),
        );
    }
    let mut phases = serde_json::Map::new();
    let samples = SAMPLES.load(Relaxed).max(1) as f64;
    for (i, name) in PHASE_NAMES.iter().enumerate() {
        let calls = PHASE_CALLS[i].load(Relaxed);
        if calls == 0 {
            continue;
        }
        let mut entry = serde_json::json!({"calls": calls});
        if detailed() {
            entry["sampled_inclusive_share"] =
                (SAMPLES_INCLUSIVE[i].load(Relaxed) as f64 / samples).into();
            entry["sampled_exclusive_share"] =
                (SAMPLES_EXCLUSIVE[i].load(Relaxed) as f64 / samples).into();
        }
        if level() >= TRACE {
            entry["inclusive_s"] = secs(NANOS_INCLUSIVE[i].load(Relaxed)).into();
            entry["exclusive_s"] = secs(NANOS_EXCLUSIVE[i].load(Relaxed)).into();
        }
        phases.insert((*name).into(), entry);
    }
    let mut counters = serde_json::Map::new();
    for (i, name) in COUNTER_NAMES.iter().enumerate() {
        let total = COUNTS[i].load(Relaxed);
        if total > 0 {
            counters.insert((*name).into(), total.into());
        }
    }
    let summary = serde_json::json!({
        "event": "summary", "t": secs(t), "declarations": DECLARATIONS.load(Relaxed),
        "bytes": BYTES_READ.load(Relaxed), "max_recursion_depth": MAX_RECURSION.load(Relaxed),
        "arena_nodes": ARENA_NODES.load(Relaxed), "rss": memory.rss, "peak_rss": memory.peak,
        "heap": memory.heap, "phases": phases, "counters": counters,
    });
    eprintln!(
        "[aitp summary] {:.1}s, {} declarations, peak rss {}",
        secs(t),
        DECLARATIONS.load(Relaxed),
        megabytes(memory.peak)
    );
    #[cfg(feature = "conv")]
    eprintln!("[aitp conv]{}", crate::kernel::conv_statistics());
    if detailed() {
        let mut shares = (0..PHASES)
            .map(|i| (SAMPLES_EXCLUSIVE[i].load(Relaxed), PHASE_NAMES[i]))
            .filter(|(s, _)| *s > 0)
            .collect::<Vec<_>>();
        shares.sort_by(|a, b| b.cmp(a));
        eprintln!(
            "  time by phase (sampled, exclusive): {}",
            shares
                .iter()
                .take(8)
                .map(|(s, name)| format!("{name} {:.1}%", *s as f64 * 100.0 / samples))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    log(summary);
    flush();
}

/// A progress line for the parallel checking phase, in the format of the
/// periodic progress lines.
pub fn parallel_progress(done: usize, total: usize, failed: bool) {
    if level() < BASIC {
        return;
    }
    let seconds = STARTED.get().map_or(0, |start| start.elapsed().as_secs());
    let memory = memory(false);
    eprintln!(
        "[aitp {seconds}s] parallel check {done}/{total} declarations{} | rss {} MB peak {} MB",
        if failed { " (a failure was found)" } else { "" },
        memory.rss / 1_000_000,
        memory.peak / 1_000_000,
    );
}
