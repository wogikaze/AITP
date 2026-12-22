//! Built-in low-overhead profiler inspired by `ox_content_profiler`.
//!
//! Three independent, composable layers, gated behind the Cargo `profile`
//! feature so default release builds incur zero overhead:
//!
//! 1. [`CountingAllocator`]: `#[global_allocator]` wrapper around
//!    `std::alloc::System` tracking allocation/deallocation/realloc counts,
//!    total & live & peak live bytes, and a power-of-two size-class histogram.
//! 2. Hierarchical timing & allocation spans ([`profile_span!`], [`enter_span`]),
//!    thread-local hot-path counters ([`Counter`]), and per-declaration latency
//!    samples, aggregated across all worker threads via [`flush_thread`].
//! 3. [`Report`]: structured report rendered as an aligned monospace table or
//!    single-line JSON (`AITP_PROF=table|json|0`, `AITP_PROF_OUT=<path>`,
//!    `AITP_PROF_JSON=<path>`).
//! 4. Optional per-thread span timeline export in Chrome trace JSON format
//!    (loadable by Perfetto UI / chrome://tracing) when
//!    `AITP_PERFETTO_TRACE=<path>` is set.

use serde::Serialize;
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    fmt::Write as _,
    sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering::Relaxed},
};
#[cfg(feature = "profile")]
use std::{
    sync::{Mutex, OnceLock},
    time::Instant,
};

// ---------------------------------------------------------------------------
// Layer 1: CountingAllocator

/// Number of power-of-two allocation size-class buckets (`<=16B` .. `>256KB`).
pub const SIZE_CLASS_COUNT: usize = 16;

pub const SIZE_CLASS_LABELS: [&str; SIZE_CLASS_COUNT] = [
    "<=16 B",
    "17..32 B",
    "33..64 B",
    "65..128 B",
    "129..256 B",
    "257..512 B",
    "513B..1 KB",
    "1..2 KB",
    "2..4 KB",
    "4..8 KB",
    "8..16 KB",
    "16..32 KB",
    "32..64 KB",
    "64..128 KB",
    "128..256 KB",
    ">256 KB",
];

static ALLOC_ENABLED: AtomicBool = AtomicBool::new(false);
static ALLOC_COUNT: AtomicU64 = AtomicU64::new(0);
static DEALLOC_COUNT: AtomicU64 = AtomicU64::new(0);
static REALLOC_COUNT: AtomicU64 = AtomicU64::new(0);
static BYTES_ALLOCATED: AtomicU64 = AtomicU64::new(0);
static BYTES_DEALLOCATED: AtomicU64 = AtomicU64::new(0);
static LIVE_BYTES: AtomicI64 = AtomicI64::new(0);
static PEAK_LIVE_BYTES: AtomicI64 = AtomicI64::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ZERO_U64: AtomicU64 = AtomicU64::new(0);
static SIZE_CLASSES: [AtomicU64; SIZE_CLASS_COUNT] = [ZERO_U64; SIZE_CLASS_COUNT];

thread_local! {
    /// Const-initialized static TLS counters (`.tbss`, zero heap allocation,
    /// safe inside `GlobalAlloc`) for exact per-thread span allocation deltas.
    static TL_ALLOCS: Cell<u64> = const { Cell::new(0) };
    static TL_BYTES: Cell<u64> = const { Cell::new(0) };
}

#[inline]
pub fn size_class_bucket(size: usize) -> usize {
    if size <= 16 {
        0
    } else {
        let bits = usize::BITS as usize - (size - 1).leading_zeros() as usize;
        bits.saturating_sub(4).min(SIZE_CLASS_COUNT - 1)
    }
}

#[inline]
fn record_alloc(size: usize) {
    let s = size as u64;
    ALLOC_COUNT.fetch_add(1, Relaxed);
    BYTES_ALLOCATED.fetch_add(s, Relaxed);
    SIZE_CLASSES[size_class_bucket(size)].fetch_add(1, Relaxed);
    let live = LIVE_BYTES.fetch_add(size as i64, Relaxed) + size as i64;
    PEAK_LIVE_BYTES.fetch_max(live, Relaxed);
    TL_ALLOCS.with(|c| c.set(c.get().wrapping_add(1)));
    TL_BYTES.with(|c| c.set(c.get().wrapping_add(s)));
}

#[inline]
fn record_dealloc(size: usize) {
    DEALLOC_COUNT.fetch_add(1, Relaxed);
    BYTES_DEALLOCATED.fetch_add(size as u64, Relaxed);
    LIVE_BYTES.fetch_sub(size as i64, Relaxed);
}

#[inline]
fn record_realloc(old_size: usize, new_size: usize) {
    let s = new_size as u64;
    REALLOC_COUNT.fetch_add(1, Relaxed);
    BYTES_ALLOCATED.fetch_add(s, Relaxed);
    BYTES_DEALLOCATED.fetch_add(old_size as u64, Relaxed);
    SIZE_CLASSES[size_class_bucket(new_size)].fetch_add(1, Relaxed);
    let diff = new_size as i64 - old_size as i64;
    let live = LIVE_BYTES.fetch_add(diff, Relaxed) + diff;
    if diff > 0 {
        PEAK_LIVE_BYTES.fetch_max(live, Relaxed);
    }
    TL_ALLOCS.with(|c| c.set(c.get().wrapping_add(1)));
    TL_BYTES.with(|c| c.set(c.get().wrapping_add(s)));
}

/// Global allocator wrapper over `std::alloc::System` that tracks counts,
/// bytes, peak live bytes, and size-class histograms with lock-free atomics.
pub struct CountingAllocator;

unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() && ALLOC_ENABLED.load(Relaxed) {
            record_alloc(layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() && ALLOC_ENABLED.load(Relaxed) {
            record_alloc(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) };
        if ALLOC_ENABLED.load(Relaxed) {
            record_dealloc(layout.size());
        }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() && ALLOC_ENABLED.load(Relaxed) {
            record_realloc(layout.size(), new_size);
        }
        new_ptr
    }
}

/// Point-in-time snapshot of [`CountingAllocator`] metrics.
#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct AllocSnapshot {
    pub alloc_count: u64,
    pub dealloc_count: u64,
    pub realloc_count: u64,
    pub bytes_allocated: u64,
    pub bytes_deallocated: u64,
    pub live_bytes: i64,
    pub peak_live_bytes: i64,
    pub size_classes: [u64; SIZE_CLASS_COUNT],
}

impl AllocSnapshot {
    pub fn take() -> Self {
        let mut size_classes = [0u64; SIZE_CLASS_COUNT];
        for (dst, src) in size_classes.iter_mut().zip(SIZE_CLASSES.iter()) {
            *dst = src.load(Relaxed);
        }
        Self {
            alloc_count: ALLOC_COUNT.load(Relaxed),
            dealloc_count: DEALLOC_COUNT.load(Relaxed),
            realloc_count: REALLOC_COUNT.load(Relaxed),
            bytes_allocated: BYTES_ALLOCATED.load(Relaxed),
            bytes_deallocated: BYTES_DEALLOCATED.load(Relaxed),
            live_bytes: LIVE_BYTES.load(Relaxed),
            peak_live_bytes: PEAK_LIVE_BYTES.load(Relaxed),
            size_classes,
        }
    }
}

pub fn reset_alloc_counters() {
    ALLOC_COUNT.store(0, Relaxed);
    DEALLOC_COUNT.store(0, Relaxed);
    REALLOC_COUNT.store(0, Relaxed);
    BYTES_ALLOCATED.store(0, Relaxed);
    BYTES_DEALLOCATED.store(0, Relaxed);
    LIVE_BYTES.store(0, Relaxed);
    PEAK_LIVE_BYTES.store(0, Relaxed);
    for slot in &SIZE_CLASSES {
        slot.store(0, Relaxed);
    }
}

#[cfg(feature = "profile")]
#[inline]
fn fast_alloc_pair() -> (u64, u64) {
    (TL_ALLOCS.with(Cell::get), TL_BYTES.with(Cell::get))
}

// ---------------------------------------------------------------------------
// Layer 2: Hierarchical Spans, Thread-Local Counters, Declaration Latencies

macro_rules! define_counters {
    ($($variant:ident => $label:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(usize)]
        pub enum Counter { $($variant),* }
        pub const COUNTER_LABELS: &[&str] = &[$($label),*];
    };
}

define_counters! {
    HcAccept => "hc_accept",
    HcStop => "hc_stop",
    HcSteps => "hc_steps",
    HcClear => "hc_clear",
    HcPartialClear => "hc_partial_clear",
    TopHit => "top.hit",
    ConvIdentical => "conv.identical",
    Beta => "beta",
    Iota => "iota",
    Proj => "proj",
    Delta => "delta",
    Unfold => "unfold",
    ProofIrrelevance => "proof_irrelevance",
    Eta => "eta",
    StructEtaAttempt => "struct_eta_attempt",
    StructEta => "struct_eta",
    Nat => "nat",
    IdsHit => "ids.hit",
    IdsMiss => "ids.miss",
    EidsHit => "eids.hit",
    EidsMiss => "eids.miss",
    EvalHit => "eval.hit",
    EvalMiss => "eval.miss",
    FreeHit => "free.hit",
    FreeMiss => "free.miss",
    DeriveRules => "derive.rules",
    DeriveFires => "derive.fires",
    DeriveFail => "derive.fail",
    TyHit => "ty.hit",
    TyMiss => "ty.miss",
    CoreHit => "core.hit",
    CoreMiss => "core.miss",
    WhHit => "wh.hit",
    WhMiss => "wh.miss",
    OriginHit => "origin.hit",
    OriginMiss => "origin.miss",
    DeltaHit => "delta.hit",
    DeltaMiss => "delta.miss",
    EqualHit => "equal.hit",
    EqualMiss => "equal.miss",
    ReplacedHit => "replaced.hit",
    ReplacedMiss => "replaced.miss",
    CheckedBindersHit => "checked_binders.hit",
    CheckedBindersMiss => "checked_binders.miss",
    UnivDoneHit => "univ_done.hit",
    UnivDoneMiss => "univ_done.miss",
    LevelsDoneHit => "levels_done.hit",
    LevelsDoneMiss => "levels_done.miss",
    UnivEqHit => "univ_eq.hit",
    UnivEqMiss => "univ_eq.miss",
    SubsMapHit => "subs_map.hit",
    SubsMapMiss => "subs_map.miss",
    CtorsHit => "ctors.hit",
    CtorsMiss => "ctors.miss",
}

pub const NUM_COUNTERS: usize = COUNTER_LABELS.len();

/// Aggregated statistics for a named timing/allocation span.
#[derive(Clone, Debug, Default, Serialize)]
pub struct SpanSummary {
    pub name: String,
    pub calls: u64,
    pub self_ns: u64,
    pub inclusive_ns: u64,
    pub max_ns: u64,
    pub self_allocs: u64,
    pub inclusive_allocs: u64,
    pub self_bytes: u64,
    pub inclusive_bytes: u64,
}

#[cfg(feature = "profile")]
impl SpanSummary {
    fn merge(&mut self, other: &Self) {
        self.calls += other.calls;
        self.self_ns += other.self_ns;
        self.inclusive_ns += other.inclusive_ns;
        self.max_ns = self.max_ns.max(other.max_ns);
        self.self_allocs += other.self_allocs;
        self.inclusive_allocs += other.inclusive_allocs;
        self.self_bytes += other.self_bytes;
        self.inclusive_bytes += other.inclusive_bytes;
    }
}

/// Summary of declaration check latencies.
#[derive(Clone, Debug, Default, Serialize)]
pub struct LatencySummary {
    pub count: u64,
    pub total_ns: u64,
    pub mean_us: f64,
    pub p50_us: f64,
    pub p90_us: f64,
    pub p95_us: f64,
    pub p99_us: f64,
    pub max_us: f64,
}

/// Structured profiling report rendered as table or single-line JSON.
#[derive(Clone, Debug, Default, Serialize)]
pub struct Report {
    pub wall_ns: u64,
    pub total_span_self_ns: u64,
    pub alloc: AllocSnapshot,
    pub alloc_tracked: bool,
    pub declarations: LatencySummary,
    pub spans: Vec<SpanSummary>,
    pub counters: Vec<(String, u64)>,
}

/// Enter a hierarchical profiling span; compiles to a no-op when the
/// `profile` Cargo feature is disabled.
#[macro_export]
macro_rules! profile_span {
    ($name:expr) => {
        #[cfg(feature = "profile")]
        let _aitp_profile_span_guard = $crate::profiler::enter_span($name);
    };
}

static ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(feature = "profile")]
static STARTED: OnceLock<Mutex<Option<Instant>>> = OnceLock::new();

#[cfg(feature = "profile")]
mod inner {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::sync::atomic::AtomicU32;
    use std::collections::HashMap;

    const MAX_SAMPLES_PER_THREAD: usize = 65_536;

    struct OpenSpan {
        name: &'static str,
        start: Instant,
        start_allocs: u64,
        start_bytes: u64,
        child_ns: u64,
        child_allocs: u64,
        child_bytes: u64,
    }

    /// One completed span instance for the Perfetto/Chrome timeline export.
    pub(super) struct TraceEvent {
        tid: u32,
        start_ns: u64,
        dur_ns: u64,
        name: &'static str,
    }

    pub(super) static TRACE_EVENTS: OnceLock<Mutex<Vec<TraceEvent>>> = OnceLock::new();
    pub(super) static TRACE_ENABLED: AtomicBool = AtomicBool::new(false);
    pub(super) static TRACE_EPOCH: OnceLock<Instant> = OnceLock::new();
    pub(super) static NEXT_TID: AtomicU32 = AtomicU32::new(1);
    pub(super) const TRACE_MAX_PER_THREAD: usize = 150_000;

    pub(super) fn trace_start() {
        let _ = TRACE_EPOCH.set(Instant::now());
        if let Some(global) = TRACE_EVENTS.get() {
            global.lock().unwrap().clear();
        }
        TRACE_ENABLED.store(true, Relaxed);
    }

    pub(super) fn trace_stop() {
        TRACE_ENABLED.store(false, Relaxed);
    }

    /// Write collected span instances as Chrome trace JSON (Perfetto UI
    /// compatible: open https://ui.perfetto.dev and load the file).
    pub(super) fn write_perfetto_trace(path: &str) {
        let events = {
            let global = TRACE_EVENTS.get_or_init(|| Mutex::new(Vec::new()));
            std::mem::take(&mut *global.lock().unwrap())
        };
        if events.is_empty() {
            return;
        }
        let pid = std::process::id();
        let mut tids: Vec<u32> = events.iter().map(|e| e.tid).collect();
        tids.sort_unstable();
        tids.dedup();
        let mut out = String::with_capacity(events.len() * 128 + tids.len() * 128);
        out.push_str("{\"traceEvents\":[");
        out.push_str(&format!(
            "{{\"pid\":{pid},\"tid\":0,\"ph\":\"M\",\"name\":\"process_name\",\"args\":{{\"name\":\"aitp\"}}}}"
        ));
        for &tid in &tids {
            out.push_str(&format!(
                ",{{\"pid\":{pid},\"tid\":{tid},\"ph\":\"M\",\"name\":\"thread_name\",\"args\":{{\"name\":\"aitp-{tid}\"}}}}"
            ));
        }
        for e in &events {
            out.push_str(&format!(
                ",{{\"pid\":{pid},\"tid\":{},\"ph\":\"X\",\"cat\":\"aitp\",\"name\":\"{}\",\"ts\":{:.3},\"dur\":{:.3},\"args\":{{}}}}",
                e.tid,
                e.name,
                e.start_ns as f64 / 1000.0,
                e.dur_ns as f64 / 1000.0,
            ));
        }
        out.push_str("],\"displayTimeUnit\":\"ms\"}");
        let _ = std::fs::write(path, out);
    }

    struct ThreadState {
        stack: Vec<OpenSpan>,
        active: HashMap<&'static str, u32>,
        spans: HashMap<&'static str, SpanSummary>,
        decl_count: u64,
        decl_total_ns: u64,
        decl_max_ns: u64,
        decl_samples: Vec<u64>,
        rng: u64,
        tid: u32,
        trace: Vec<TraceEvent>,
    }

    impl Default for ThreadState {
        fn default() -> Self {
            Self {
                stack: Vec::new(),
                active: HashMap::new(),
                spans: HashMap::new(),
                decl_count: 0,
                decl_total_ns: 0,
                decl_max_ns: 0,
                decl_samples: Vec::new(),
                rng: 0x9e37_79b9_7f4a_7c15,
                tid: NEXT_TID.fetch_add(1, Relaxed),
                trace: Vec::new(),
            }
        }
    }

    impl ThreadState {
        fn next_rand(&mut self) -> u64 {
            let mut x = self.rng;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.rng = x;
            x
        }

        fn record_decl(&mut self, ns: u64) {
            self.decl_count += 1;
            self.decl_total_ns += ns;
            if ns > self.decl_max_ns {
                self.decl_max_ns = ns;
            }
            if self.decl_samples.len() < MAX_SAMPLES_PER_THREAD {
                self.decl_samples.push(ns);
            } else {
                // Reservoir sampling so percentiles stay representative on 700k+ decls.
                let slot = (self.next_rand() % self.decl_count) as usize;
                if slot < MAX_SAMPLES_PER_THREAD {
                    self.decl_samples[slot] = ns;
                }
            }
        }
    }

    pub(super) struct GlobalState {
        pub(super) spans: HashMap<&'static str, SpanSummary>,
        pub(super) counters: [u64; NUM_COUNTERS],
        pub(super) decl_count: u64,
        pub(super) decl_total_ns: u64,
        pub(super) decl_max_ns: u64,
        pub(super) decl_samples: Vec<u64>,
    }

    impl Default for GlobalState {
        fn default() -> Self {
            Self {
                spans: HashMap::new(),
                counters: [0; NUM_COUNTERS],
                decl_count: 0,
                decl_total_ns: 0,
                decl_max_ns: 0,
                decl_samples: Vec::new(),
            }
        }
    }

    pub(super) static GLOBAL: OnceLock<Mutex<GlobalState>> = OnceLock::new();

    thread_local! {
        static STATE: RefCell<ThreadState> = RefCell::new(ThreadState::default());
        static TL_COUNTERS: [Cell<u64>; NUM_COUNTERS] = [const { Cell::new(0) }; NUM_COUNTERS];
    }

    pub struct SpanGuard(bool);

    #[inline]
    pub fn enter_span(name: &'static str) -> SpanGuard {
        if !ENABLED.load(Relaxed) {
            return SpanGuard(false);
        }
        let (start_allocs, start_bytes) = fast_alloc_pair();
        let start = Instant::now();
        STATE.with(|cell| {
            let mut state = cell.borrow_mut();
            *state.active.entry(name).or_insert(0) += 1;
            state.stack.push(OpenSpan {
                name,
                start,
                start_allocs,
                start_bytes,
                child_ns: 0,
                child_allocs: 0,
                child_bytes: 0,
            });
        });
        SpanGuard(true)
    }

    impl Drop for SpanGuard {
        #[inline]
        fn drop(&mut self) {
            if !self.0 {
                return;
            }
            let end = Instant::now();
            let (end_allocs, end_bytes) = fast_alloc_pair();
            STATE.with(|cell| {
                let mut state = cell.borrow_mut();
                let Some(open) = state.stack.pop() else {
                    return;
                };
                let elapsed_ns = end.saturating_duration_since(open.start).as_nanos() as u64;
                let delta_allocs = end_allocs.saturating_sub(open.start_allocs);
                let delta_bytes = end_bytes.saturating_sub(open.start_bytes);
                let self_ns = elapsed_ns.saturating_sub(open.child_ns);
                let self_allocs = delta_allocs.saturating_sub(open.child_allocs);
                let self_bytes = delta_bytes.saturating_sub(open.child_bytes);

                let depth = state.active.get_mut(open.name).map(|d| {
                    *d = d.saturating_sub(1);
                    *d
                });
                let outermost = depth == Some(0);

                let entry = state.spans.entry(open.name).or_insert_with(|| SpanSummary {
                    name: open.name.to_owned(),
                    ..SpanSummary::default()
                });
                entry.calls += 1;
                entry.self_ns += self_ns;
                entry.self_allocs += self_allocs;
                entry.self_bytes += self_bytes;
                if outermost {
                    entry.inclusive_ns += elapsed_ns;
                    entry.inclusive_allocs += delta_allocs;
                    entry.inclusive_bytes += delta_bytes;
                    if elapsed_ns > entry.max_ns {
                        entry.max_ns = elapsed_ns;
                    }
                }
                if let Some(parent) = state.stack.last_mut() {
                    parent.child_ns += elapsed_ns;
                    parent.child_allocs += delta_allocs;
                    parent.child_bytes += delta_bytes;
                }
                if TRACE_ENABLED.load(Relaxed) && state.trace.len() < TRACE_MAX_PER_THREAD {
                    let start_ns = TRACE_EPOCH
                        .get()
                        .map_or(0, |epoch| open.start.duration_since(*epoch).as_nanos() as u64);
                    let tid = state.tid;
                    state.trace.push(TraceEvent {
                        tid,
                        start_ns,
                        dur_ns: elapsed_ns,
                        name: open.name,
                    });
                }
            });
        }
    }

    #[inline]
    pub fn count(counter: Counter, n: u64) {
        // flush_thread gates publication. Keep the hot path thread-local.
        TL_COUNTERS.with(|arr| {
            let slot = &arr[counter as usize];
            slot.set(slot.get().wrapping_add(n));
        });
    }

    #[inline]
    pub fn record_decl_ns(ns: u64) {
        if ENABLED.load(Relaxed) {
            STATE.with(|cell| cell.borrow_mut().record_decl(ns));
        }
    }

    pub fn flush_thread() {
        if !ENABLED.load(Relaxed) {
            return;
        }
        let mut local_counts = [0u64; NUM_COUNTERS];
        TL_COUNTERS.with(|arr| {
            for (dst, src) in local_counts.iter_mut().zip(arr.iter()) {
                *dst = src.replace(0);
            }
        });
        let (spans, decl_count, decl_total_ns, decl_max_ns, decl_samples, trace) =
            STATE.with(|cell| {
                let mut state = cell.borrow_mut();
                let spans = std::mem::take(&mut state.spans);
                let decl_count = std::mem::take(&mut state.decl_count);
                let decl_total_ns = std::mem::take(&mut state.decl_total_ns);
                let decl_max_ns = std::mem::take(&mut state.decl_max_ns);
                let decl_samples = std::mem::take(&mut state.decl_samples);
                let trace = std::mem::take(&mut state.trace);
                (
                    spans,
                    decl_count,
                    decl_total_ns,
                    decl_max_ns,
                    decl_samples,
                    trace,
                )
            });
        let global = GLOBAL.get_or_init(|| Mutex::new(GlobalState::default()));
        let mut g = global.lock().unwrap();
        for (dst, src) in g.counters.iter_mut().zip(local_counts.iter()) {
            *dst += *src;
        }
        for (name, summary) in spans {
            g.spans
                .entry(name)
                .and_modify(|existing| existing.merge(&summary))
                .or_insert(summary);
        }
        g.decl_count += decl_count;
        g.decl_total_ns += decl_total_ns;
        g.decl_max_ns = g.decl_max_ns.max(decl_max_ns);
        g.decl_samples.extend_from_slice(&decl_samples);
        drop(g);
        if !trace.is_empty() {
            let global = TRACE_EVENTS.get_or_init(|| Mutex::new(Vec::new()));
            global.lock().unwrap().extend(trace);
        }
    }

    pub fn collect_report(wall_ns: u64) -> Report {
        flush_thread();
        let alloc = AllocSnapshot::take();
        let global = GLOBAL.get_or_init(|| Mutex::new(GlobalState::default()));
        let g = global.lock().unwrap();

        let mut spans: Vec<SpanSummary> = g.spans.values().cloned().collect();
        spans.sort_by(|a, b| b.self_ns.cmp(&a.self_ns).then_with(|| a.name.cmp(&b.name)));
        let total_span_self_ns: u64 = spans.iter().map(|s| s.self_ns).sum();

        let mut samples = g.decl_samples.clone();
        samples.sort_unstable();
        let pct = |p: f64| -> f64 {
            if samples.is_empty() {
                return 0.0;
            }
            let idx = ((samples.len() - 1) as f64 * p).round() as usize;
            samples[idx.min(samples.len() - 1)] as f64 / 1_000.0
        };
        let declarations = LatencySummary {
            count: g.decl_count,
            total_ns: g.decl_total_ns,
            mean_us: if g.decl_count > 0 {
                (g.decl_total_ns as f64 / g.decl_count as f64) / 1_000.0
            } else {
                0.0
            },
            p50_us: pct(0.50),
            p90_us: pct(0.90),
            p95_us: pct(0.95),
            p99_us: pct(0.99),
            max_us: g.decl_max_ns as f64 / 1_000.0,
        };

        let counters: Vec<(String, u64)> = COUNTER_LABELS
            .iter()
            .zip(g.counters.iter())
            .map(|(&name, &val)| (name.to_owned(), val))
            .collect();

        Report {
            wall_ns,
            total_span_self_ns,
            alloc,
            alloc_tracked: ALLOC_ENABLED.load(Relaxed),
            declarations,
            spans,
            counters,
        }
    }

    pub fn reset_global() {
        let global = GLOBAL.get_or_init(|| Mutex::new(GlobalState::default()));
        *global.lock().unwrap() = GlobalState::default();
    }
}

#[cfg(not(feature = "profile"))]
mod inner {
    use super::*;

    pub struct SpanGuard;

    #[inline(always)]
    pub fn enter_span(_name: &'static str) -> SpanGuard {
        SpanGuard
    }

    #[inline(always)]
    pub fn count(_counter: Counter, _n: u64) {}

    #[inline(always)]
    pub fn record_decl_ns(_ns: u64) {}

    #[inline(always)]
    pub fn flush_thread() {}

    pub fn collect_report(wall_ns: u64) -> Report {
        Report {
            wall_ns,
            ..Report::default()
        }
    }
}

pub use inner::{SpanGuard, collect_report, count, enter_span, flush_thread, record_decl_ns};

#[inline]
pub fn is_enabled() -> bool {
    ENABLED.load(Relaxed)
}

/// Start a profiling session (only active when built with `--features profile`
/// and `AITP_PROF` is not `"0"`).
pub fn start() {
    #[cfg(feature = "profile")]
    {
        if std::env::var("AITP_PROF").is_ok_and(|v| v == "0" || v.eq_ignore_ascii_case("off")) {
            ENABLED.store(false, Relaxed);
            ALLOC_ENABLED.store(false, Relaxed);
            return;
        }
        reset_alloc_counters();
        inner::reset_global();
        *STARTED.get_or_init(|| Mutex::new(None)).lock().unwrap() = Some(Instant::now());
        ALLOC_ENABLED.store(true, Relaxed);
        ENABLED.store(true, Relaxed);
        if std::env::var_os("AITP_PERFETTO_TRACE").is_some_and(|v| !v.is_empty()) {
            inner::trace_start();
        }
    }
}

/// Finish the profiling session and emit the formatted report.
pub fn finish() {
    #[cfg(feature = "profile")]
    {
        if !ENABLED.load(Relaxed) {
            return;
        }
        let wall_ns = STARTED
            .get()
            .and_then(|m| m.lock().unwrap().take())
            .map_or(0, |t| t.elapsed().as_nanos() as u64);
        let report = collect_report(wall_ns);
        ENABLED.store(false, Relaxed);
        ALLOC_ENABLED.store(false, Relaxed);
        if let Ok(trace_path) = std::env::var("AITP_PERFETTO_TRACE")
            && !trace_path.is_empty()
        {
            inner::write_perfetto_trace(&trace_path);
            inner::trace_stop();
        }

        if let Ok(json_path) = std::env::var("AITP_PROF_JSON") {
            let _ = std::fs::write(json_path, format!("{}\n", report.format_json()));
        }

        let mode = std::env::var("AITP_PROF").unwrap_or_else(|_| "table".to_owned());
        let output = if mode.eq_ignore_ascii_case("json") {
            format!("{}\n", report.format_json())
        } else {
            report.format_table()
        };

        if let Ok(out_path) = std::env::var("AITP_PROF_OUT") {
            let _ = std::fs::write(out_path, output);
        } else {
            eprint!("{output}");
        }
    }
}

// ---------------------------------------------------------------------------
// Layer 3: Report Formatting (Table & Single-Line JSON)

fn fmt_bytes(bytes: u64) -> String {
    const KB: f64 = 1024.0;
    const MB: f64 = 1024.0 * 1024.0;
    const GB: f64 = 1024.0 * 1024.0 * 1024.0;
    let b = bytes as f64;
    if b >= GB {
        format!("{:.2} GB", b / GB)
    } else if b >= MB {
        format!("{:.2} MB", b / MB)
    } else if b >= KB {
        format!("{:.1} KB", b / KB)
    } else {
        format!("{bytes} B")
    }
}

fn fmt_signed_bytes(bytes: i64) -> String {
    if bytes < 0 {
        format!("-{}", fmt_bytes(bytes.unsigned_abs()))
    } else {
        fmt_bytes(bytes as u64)
    }
}

impl Report {
    /// Render as a single-line JSON string suitable for CI or benchmark diffs.
    pub fn format_json(&self) -> String {
        serde_json::to_string(self).unwrap_or_else(|_| "{}".to_owned())
    }

    /// Render as an aligned monospace table report.
    pub fn format_table(&self) -> String {
        let mut out = String::new();
        let wall_ms = self.wall_ns as f64 / 1_000_000.0;
        let _ = writeln!(out, "\n=== AITP Profiler Report ===");
        let _ = writeln!(out, "Wall time:        {wall_ms:.2} ms");
        if self.declarations.count > 0 {
            let d = &self.declarations;
            let wall_s = (self.wall_ns as f64 / 1e9).max(1e-9);
            let throughput = d.count as f64 / wall_s;
            let _ = writeln!(
                out,
                "Declarations:     {} ({throughput:.0} decl/s)",
                d.count
            );
            let _ = writeln!(
                out,
                "Decl latency:     mean {:.1} us | p50 {:.1} us | p90 {:.1} us | p95 {:.1} us | p99 {:.1} us | max {:.1} us",
                d.mean_us, d.p50_us, d.p90_us, d.p95_us, d.p99_us, d.max_us
            );
        }

        if self.alloc_tracked {
            let a = &self.alloc;
            let total_ops = a.alloc_count + a.realloc_count;
            let avg = if total_ops > 0 {
                a.bytes_allocated / total_ops
            } else {
                0
            };
            let _ = writeln!(out, "\n-- Allocator Summary --");
            let _ = writeln!(
                out,
                "  allocs: {:>12}  deallocs: {:>12}  reallocs: {:>10}",
                a.alloc_count, a.dealloc_count, a.realloc_count
            );
            let _ = writeln!(
                out,
                "  total:  {:>12}  peak live: {:>11}  final live: {:>10}  avg: {} B/op",
                fmt_bytes(a.bytes_allocated),
                fmt_signed_bytes(a.peak_live_bytes),
                fmt_signed_bytes(a.live_bytes),
                avg
            );

            let hist_total: u64 = a.size_classes.iter().sum();
            if hist_total > 0 {
                let _ = writeln!(out, "\n-- Allocation Size Classes --");
                for (label, &count) in SIZE_CLASS_LABELS.iter().zip(a.size_classes.iter()) {
                    if count == 0 {
                        continue;
                    }
                    let pct = 100.0 * count as f64 / hist_total as f64;
                    let bars = ((pct / 2.5).round() as usize).min(40);
                    let _ = writeln!(
                        out,
                        "  {:>12}  {:>12}  {:5.1}%  {}",
                        label,
                        count,
                        pct,
                        "#".repeat(bars)
                    );
                }
            }
        }

        if !self.spans.is_empty() {
            let denom = self.total_span_self_ns.max(1) as f64;
            let _ = writeln!(out, "\n-- Hierarchical Spans (sorted by self time) --");
            let _ = writeln!(
                out,
                "  {:<22} {:>10} {:>10} {:>7} {:>10} {:>10} {:>12} {:>12}",
                "span",
                "calls",
                "self ms",
                "self%",
                "incl ms",
                "self allocs",
                "self bytes",
                "incl bytes"
            );
            for s in &self.spans {
                let self_ms = s.self_ns as f64 / 1_000_000.0;
                let incl_ms = s.inclusive_ns as f64 / 1_000_000.0;
                let self_pct = 100.0 * s.self_ns as f64 / denom;
                let _ = writeln!(
                    out,
                    "  {:<22} {:>10} {:>10.2} {:>6.1}% {:>10.2} {:>10} {:>12} {:>12}",
                    s.name,
                    s.calls,
                    self_ms,
                    self_pct,
                    incl_ms,
                    s.self_allocs,
                    fmt_bytes(s.self_bytes),
                    fmt_bytes(s.inclusive_bytes)
                );
            }
        }

        if !self.counters.is_empty() {
            let lookup = |name: &str| -> u64 {
                self.counters
                    .iter()
                    .find(|(k, _)| k == name)
                    .map_or(0, |(_, v)| *v)
            };
            let accept = lookup("hc_accept");
            let stop = lookup("hc_stop");
            if accept + stop > 0 {
                let _ = writeln!(out, "\n-- HC --");
                let _ = writeln!(out, "  accept: {accept} | stop: {stop} | steps: {} | clears: {} | partial clears: {}",
                                 lookup("hc_steps"), lookup("hc_clear"), lookup("hc_partial_clear"));
                for name in ["beta", "iota", "proj", "delta", "unfold", "proof_irrelevance",
                             "eta", "struct_eta", "struct_eta_attempt", "nat", "top.hit", "conv.identical"] {
                    let _ = writeln!(out, "  {name}: {}", lookup(name));
                }
                let cache_pairs = [
                    ("ids", "ids.hit", "ids.miss"),
                    ("eids", "eids.hit", "eids.miss"),
                    ("eval", "eval.hit", "eval.miss"),
                    ("free", "free.hit", "free.miss"),
                    ("ty", "ty.hit", "ty.miss"),
                    ("core", "core.hit", "core.miss"),
                    ("wh", "wh.hit", "wh.miss"),
                    ("origin", "origin.hit", "origin.miss"),
                    ("delta", "delta.hit", "delta.miss"),
                    ("equal", "equal.hit", "equal.miss"),
                    ("replaced", "replaced.hit", "replaced.miss"),
                    ("checked_binders", "checked_binders.hit", "checked_binders.miss"),
                    ("univ_done", "univ_done.hit", "univ_done.miss"),
                    ("levels_done", "levels_done.hit", "levels_done.miss"),
                    ("univ_eq", "univ_eq.hit", "univ_eq.miss"),
                    ("subs_map", "subs_map.hit", "subs_map.miss"),
                    ("ctors", "ctors.hit", "ctors.miss"),
                ];
                let _ = writeln!(
                    out,
                    "  {:<16} {:>12} {:>12} {:>8}",
                    "cache", "hits", "misses", "hit%"
                );
                for (label, h, m) in cache_pairs {
                    let hits = lookup(h);
                    let misses = lookup(m);
                    let tot = hits + misses;
                    if tot == 0 {
                        continue;
                    }
                    let pct = 100.0 * hits as f64 / tot as f64;
                    let _ = writeln!(out, "  {:<16} {:>12} {:>12} {:>7.1}%", label, hits, misses, pct);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn size_class_buckets_cover_powers_of_two() {
        assert_eq!(size_class_bucket(0), 0);
        assert_eq!(size_class_bucket(1), 0);
        assert_eq!(size_class_bucket(16), 0);
        assert_eq!(size_class_bucket(17), 1);
        assert_eq!(size_class_bucket(32), 1);
        assert_eq!(size_class_bucket(33), 2);
        assert_eq!(size_class_bucket(64), 2);
        assert_eq!(size_class_bucket(1024), 6);
        assert_eq!(size_class_bucket(256 * 1024), 14);
        assert_eq!(size_class_bucket(256 * 1024 + 1), 15);
        assert_eq!(size_class_bucket(10 * 1024 * 1024), 15);
    }

    #[test]
    fn report_formats_table_and_single_line_json() {
        let report = Report {
            wall_ns: 12_345_678,
            total_span_self_ns: 10_000_000,
            alloc: AllocSnapshot {
                alloc_count: 100,
                dealloc_count: 90,
                realloc_count: 5,
                bytes_allocated: 65536,
                bytes_deallocated: 60000,
                live_bytes: 5536,
                peak_live_bytes: 32768,
                size_classes: [50, 20, 10, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            },
            alloc_tracked: true,
            declarations: LatencySummary {
                count: 10,
                total_ns: 10_000_000,
                mean_us: 1000.0,
                p50_us: 800.0,
                p90_us: 1500.0,
                p95_us: 1800.0,
                p99_us: 2000.0,
                max_us: 2100.0,
            },
            spans: vec![SpanSummary {
                name: "hc_check".into(),
                calls: 10,
                self_ns: 10_000_000,
                inclusive_ns: 10_000_000,
                max_ns: 2_100_000,
                self_allocs: 42,
                inclusive_allocs: 42,
                self_bytes: 4096,
                inclusive_bytes: 4096,
            }],
            counters: vec![
                ("hc_accept".into(), 10),
                ("hc_stop".into(), 0),
                ("hc_steps".into(), 500),
            ],
        };
        let table = report.format_table();
        assert!(table.contains("AITP Profiler Report"));
        assert!(table.contains("hc_check"));
        assert!(table.contains("Allocator Summary"));
        let json = report.format_json();
        assert!(!json.contains('\n'));
        let parsed: serde_json::Value = serde_json::from_str(&json).unwrap();
        assert_eq!(parsed["wall_ns"], 12_345_678);
        assert_eq!(parsed["alloc"]["alloc_count"], 100);
    }

    #[cfg(feature = "profile")]
    #[test]
    fn perfetto_trace_records_spans() {
        super::ENABLED.store(true, Relaxed);
        super::inner::trace_start();
        {
            let _guard = super::enter_span("trace_test_span");
        }
        super::flush_thread();
        let path = std::env::temp_dir().join("aitp-trace-test.json");
        super::inner::write_perfetto_trace(path.to_str().unwrap());
        let text = std::fs::read_to_string(&path).unwrap();
        super::inner::trace_stop();
        super::ENABLED.store(false, Relaxed);
        let _ = std::fs::remove_file(&path);
        assert!(text.contains("\"traceEvents\""), "missing traceEvents: {text}");
        assert!(text.contains("\"ph\":\"X\""), "missing complete events: {text}");
        assert!(
            text.contains("\"name\":\"trace_test_span\""),
            "missing recorded span: {text}"
        );
        let parsed: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert!(parsed["traceEvents"].is_array());
    }
}
