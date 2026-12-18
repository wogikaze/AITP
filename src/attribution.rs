//! Streaming attribution for a single checker process. All files share a
//! monotonic time origin. Process RSS is never charged to an individual table.
use crate::declcost::Counter;
use serde_json::{Value, json};
use std::{
    cell::{Cell, RefCell},
    fs::File,
    io::Write,
    sync::{Mutex, OnceLock, atomic::{AtomicU64, Ordering::Relaxed}, mpsc},
    time::{Duration, Instant},
};

struct Output {
    start: Instant,
    decls: Mutex<File>,
    memory: Mutex<File>,
    trace: Mutex<File>,
    target: Option<String>,
    stats: bool,
    addresses: bool,
    peak: AtomicU64,
    retries: Mutex<crate::hash::HashMap<(usize, &'static str), Value>>,
}

static OUTPUT: OnceLock<Option<Output>> = OnceLock::new();
static MAPPED: AtomicU64 = AtomicU64::new(0);

pub(crate) fn enabled() -> bool { output().is_some() }

fn output() -> Option<&'static Output> {
    OUTPUT.get_or_init(|| {
        let dir = std::env::var_os("AITP_ATTR_DIR").map(std::path::PathBuf::from)?;
        std::fs::create_dir_all(&dir).expect("create AITP_ATTR_DIR");
        let file = |name: &str| Mutex::new(File::create(dir.join(name)).expect("create profile file"));
        Some(Output {
            start: Instant::now(),
            decls: file("decls.ndjson"),
            memory: file("memory.ndjson"),
            trace: file("trace.ndjson"),
            target: std::env::var("AITP_HC_TRACE_DECL").ok(),
            addresses: std::env::var_os("AITP_ADDRESS_MAP").is_some(),
            stats: std::env::var_os("AITP_HC_STATS").is_some(),
            peak: AtomicU64::new(0),
            retries: Mutex::default(),
        })
    }).as_ref()
}

fn emit(file: &Mutex<File>, row: Value) {
    let mut bytes = serde_json::to_vec(&row).unwrap();
    bytes.push(b'\n');
    file.lock().unwrap().write_all(&bytes).expect("write attribution");
}

pub(crate) fn mapping(bytes: usize, added: bool) {
    if added {
        MAPPED.fetch_add(bytes as u64, Relaxed);
    } else {
        MAPPED.fetch_sub(bytes as u64, Relaxed);
    }
}

pub(crate) fn addresses() -> bool {
    output().is_some_and(|out| out.addresses)
}

pub(crate) fn detailed() -> bool {
    output().is_some_and(|out| out.stats)
}

pub fn monotonic_ns() -> u64 {
    #[cfg(target_os = "linux")]
    unsafe {
        let mut ts: libc::timespec = std::mem::zeroed();
        libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts);
        return ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64;
    }
    #[cfg(not(target_os = "linux"))]
    0
}

pub(crate) fn vector<T>(v: &Vec<T>) -> Value {
    let bytes = v.capacity() * size_of::<T>();
    let mut row = json!({"len":v.len(), "capacity":v.capacity(), "payload_bytes":bytes});
    crate::residency::describe(&mut row, v.as_ptr() as usize, bytes);
    row
}

pub(crate) fn memory(mut row: Value) {
    if let Some(out) = output() {
        row["mono_ns"] = json!(monotonic_ns());
        row["ts_ns"] = json!(out.start.elapsed().as_nanos() as u64);
        row["input_mmap_bytes"] = json!(MAPPED.load(Relaxed));
        emit(&out.memory, row);
    }
}

fn rss(phase: &str) {
    let mut row = json!({"event":"rss", "phase":phase, "unit":"KiB"});
    row["heap"] = crate::heap_profile::snapshot();
    // Linux exposes the RSS breakdown in status, PSS and THP in smaps_rollup.
    for file in ["/proc/self/status", "/proc/self/smaps_rollup"] {
        if let Ok(text) = std::fs::read_to_string(file) {
            for line in text.lines() {
                let Some((key, rest)) = line.split_once(':') else { continue };
                if matches!(key, "VmRSS" | "VmHWM" | "RssAnon" | "RssFile" | "RssShmem"
                    | "Rss" | "Pss" | "Pss_Anon" | "Pss_File" | "Pss_Shmem" | "AnonHugePages")
                {
                    row[key] = json!(rest.split_whitespace().next().and_then(|v| v.parse::<u64>().ok()));
                }
            }
        }
    }
    // Mapped address space and resident input pages are different quantities.
    if let Some(input) = std::env::args_os().nth(1).and_then(|path| std::fs::canonicalize(path).ok())
        && let Ok(maps) = std::fs::read_to_string("/proc/self/smaps")
    {
        let mut selected = false;
        let mut resident = 0u64;
        for line in maps.lines() {
            if line.split_whitespace().next().is_some_and(|word| word.contains('-')) {
                selected = line.ends_with(input.to_string_lossy().as_ref());
            } else if selected && let Some(kb) = line.strip_prefix("Rss:") {
                resident += kb.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()).unwrap_or(0);
            }
        }
        row["input_rss_kib"] = json!(resident);
    }
    memory(row);
}

pub(crate) struct Monitor(mpsc::Sender<()>, Option<std::thread::JoinHandle<()>>);

pub(crate) fn start() -> Option<Monitor> {
    output()?;
    rss("start");
    let (tx, rx) = mpsc::channel();
    let handle = std::thread::spawn(move || {
        while let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_millis(50)) {
            rss("sample");
        }
    });
    Some(Monitor(tx, Some(handle)))
}

impl Drop for Monitor {
    fn drop(&mut self) {
        let _ = self.0.send(());
        self.1.take().unwrap().join().unwrap();
        let out = output().unwrap();
        for (_, mut pending) in out.retries.lock().unwrap().drain() {
            pending["outcome"] = json!("retry_cancelled");
            emit(&out.decls, pending);
        }
        rss("finish");
    }
}

thread_local! {
    static COUNTER: Counter = Counter::new();
    static WORKER: Cell<Option<usize>> = const { Cell::new(None) };
    static CURRENT: RefCell<Option<Stats>> = const { RefCell::new(None) };
}

pub(crate) fn worker(id: usize) {
    WORKER.set(Some(id));
    QUEUE.with_borrow_mut(|q| q.start = monotonic_ns());
}

#[derive(Default)]
pub(crate) struct Stats {
    pub path: &'static str,
    pub steps: u64,
    pub clears: Vec<Value>,
    pub counts: crate::hash::HashMap<&'static str, u64>,
    pub hist: crate::hash::HashMap<&'static str, crate::hash::HashMap<&'static str, u64>>,
    pub sizes: crate::hash::HashMap<&'static str, crate::hash::HashMap<usize, u64>>,
    pub(crate) detailed: bool,
    trace: bool,
    active: u64,
    serial: u64,
    events: std::collections::VecDeque<Value>,
    omitted: u64,
}

pub(crate) fn update(f: impl FnOnce(&mut Stats)) {
    CURRENT.with_borrow_mut(|current| {
        if let Some(s) = current { f(s) }
    });
}

#[inline]
pub(crate) fn count(label: &'static str) {
    update(|s| if s.detailed { *s.counts.entry(label).or_default() += 1 });
}

pub(crate) fn hist(label: &'static str, key: impl FnOnce() -> &'static str) {
    update(|s| if s.detailed {
        *s.hist.entry(label).or_default().entry(key()).or_default() += 1;
    });
}

pub(crate) fn size(label: &'static str, n: usize) {
    update(|s| if s.detailed {
        *s.sizes.entry(label).or_default().entry(n).or_default() += 1;
    });
}

pub(crate) fn binding_depth(depth: impl FnOnce() -> usize) {
    update(|s| if s.detailed {
        *s.sizes.entry("binding_depth").or_default().entry(depth()).or_default() += 1;
    });
}

pub(crate) fn trace(event: impl FnOnce() -> Value) {
    update(|s| if s.trace {
        if s.events.len() == 4096 {
            s.events.pop_front();
            s.omitted += 1;
        }
        let mut row = event();
        row["interval"] = json!(s.active);
        row["mono_ns"] = json!(monotonic_ns());
        row["instructions"] = json!(COUNTER.with(Counter::instructions));
        s.events.push_back(row);
    });
}

pub(crate) struct Span {
    line: usize,
    name: &'static str,
    kind: &'static str,
    before: usize,
    before_tables: Option<Value>,
    allocated: (u64, i64),
    mono_start: u64,
    start: Instant,
    instr: Option<u64>,
}

pub(crate) fn begin(line: usize, name: &'static str, kind: &'static str,
                    path: &'static str, kernel: &crate::kernel::Kernel) -> Option<Span> {
    let out = output()?;
    if CURRENT.with_borrow(Option::is_some) { return None; }
    let trace = out.target.as_ref().is_some_and(|q| q == name || q.parse::<usize>() == Ok(line));
    CURRENT.with_borrow_mut(|c| *c = Some(Stats {
        path, detailed: out.stats, trace, ..Stats::default()
    }));
    let before = kernel.checkpoint();
    let before_tables = out.addresses.then(|| kernel.profile_tables());
    let allocated = crate::heap_profile::totals();
    let mono_start = monotonic_ns();
    let instr = COUNTER.with(Counter::instructions);
    Some(Span { line, name, kind, before, before_tables, allocated, mono_start, start: Instant::now(), instr })
}

impl Span {
    pub(crate) fn finish(self, outcome: &str, after: usize, tables: impl FnOnce() -> Value) {
        let ns = self.start.elapsed().as_nanos() as u64;
        let instr = self.instr.and_then(|a| COUNTER.with(Counter::instructions)?.checked_sub(a));
        let mono_end = monotonic_ns();
        let (gross, net) = crate::heap_profile::totals();
        let out = output().unwrap();
        let ts = out.start.elapsed().as_nanos() as u64;
        let s = CURRENT.with_borrow_mut(Option::take).unwrap();
        #[cfg(target_os = "linux")]
        let (tid, peak) = unsafe {
            let mut usage = std::mem::zeroed();
            libc::getrusage(libc::RUSAGE_SELF, &mut usage);
            (libc::syscall(libc::SYS_gettid), usage.ru_maxrss as u64)
        };
        #[cfg(not(target_os = "linux"))]
        let (tid, peak) = (0, 0u64);
        let new_peak = out.peak.fetch_max(peak, Relaxed) < peak;
        let worker = WORKER.get();
        if worker.is_some() && outcome != "skipped" {
            QUEUE.with_borrow_mut(|q| {
                q.checked += 1;
                q.work_ns += ns;
                if ns > q.longest.0 { q.longest = (ns, self.line); }
            });
        }
        let tables = crate::residency::at_boundary(new_peak, tables);
        let mut decl = json!({
            "event":"decl", "ts_ns":ts, "line":self.line, "name":self.name, "kind":self.kind,
            "path":s.path, "outcome":outcome, "worker":worker, "tid":tid,
            "instr":instr, "unit":if instr.is_some() {"instructions:u"} else {"ns"},
            "alloc_bytes":gross.wrapping_sub(self.allocated.0),
            "net_requested_bytes":net.wrapping_sub(self.allocated.1),
            "ns":ns, "steps":s.steps, "arena_before":self.before, "arena_after":after,
            "val":tables["val"]["len"], "memo":tables["memo"]["len"], "env":tables["env"]["len"],
            "cleared":!s.clears.is_empty(), "trace_dropped":s.omitted,
        });
        if s.detailed {
            decl["hc"] = json!({"counts":s.counts, "hist":s.hist, "sizes":s.sizes});
        }
        let key = (self.line, self.name);
        // Retry on a larger stack uses a different worker. Retain the two
        // measurements separately inside one final declaration record.
        if outcome == "retry" {
            out.retries.lock().unwrap().insert(key, decl);
        } else {
            if let Some(first) = out.retries.lock().unwrap().remove(&key) {
                decl["first_attempt"] = first;
            }
            emit(&out.decls, decl);
        }
        emit(&out.memory, json!({
            "event":"tables", "ts_ns":ts, "line":self.line, "name":self.name,
            "start_mono_ns":self.mono_start, "end_mono_ns":mono_end,
            "worker":worker, "tid":tid, "tables":tables, "before_tables":self.before_tables, "clears":s.clears,
            "input_mmap_bytes":MAPPED.load(Relaxed), "hwm_kib":peak, "new_hwm":new_peak,
        }));
        for mut event in s.events {
            event["line"] = json!(self.line);
            event["name"] = json!(self.name);
            event["tid"] = json!(tid);
            emit(&out.trace, event);
        }
    }
}

/// A nested trace interval. Inclusive measurements include instrumentation.
/// Parent IDs remain stable when earlier events roll out of the bounded ring.
pub(crate) struct Interval {
    parent: u64,
    id: u64,
    step: u64,
    since: Instant,
    instr: Option<u64>,
}

pub(crate) fn interval(step: u64) -> Option<Interval> {
    CURRENT.with_borrow_mut(|current| {
        let s = current.as_mut().filter(|s| s.trace)?;
        let parent = s.active;
        s.serial += 1;
        s.active = s.serial;
        Some(Interval { parent, id:s.active, step, since:Instant::now(),
                        instr:COUNTER.with(Counter::instructions) })
    })
}

impl Interval {
    pub(crate) fn finish(self, step: u64, describe: impl FnOnce() -> Value) {
        let instr = self.instr.and_then(|i| COUNTER.with(Counter::instructions)?.checked_sub(i));
        let ns = self.since.elapsed().as_nanos() as u64;
        let mut row = describe();
        row["event"] = json!("cost");
        row["parent"] = json!(self.parent);
        row["start_step"] = json!(self.step);
        row["step"] = json!(step);
        row["inclusive_steps"] = json!(step.saturating_sub(self.step));
        row["inclusive_ns"] = json!(ns);
        row["inclusive_instr"] = json!(instr);
        trace(|| row);
        update(|s| {
            debug_assert_eq!(s.active, self.id);
            s.active = self.parent;
        });
    }
}

#[derive(Default)]
struct Queue {
    start: u64,
    wait: u64,
    claim: u64,
    steals: usize,
    checked: usize,
    chunks: std::collections::BTreeMap<usize, usize>,
    longest: (u64, usize),
    work_ns: u64,
}

thread_local! {
    static QUEUE: RefCell<Queue> = RefCell::new(Queue::default());
}

pub(crate) fn queued(ns: u64) {
    QUEUE.with_borrow_mut(|q| q.wait += ns);
}

pub(crate) fn stolen() {
    QUEUE.with_borrow_mut(|q| q.steals += 1);
}

pub(crate) fn claimed(n: usize, ns: u64) {
    QUEUE.with_borrow_mut(|q| {
        q.claim += ns;
        if n > 0 { *q.chunks.entry(n).or_default() += 1; }
    });
}

pub(crate) fn worker_done() {
    if output().is_none() { return; }
    QUEUE.with_borrow(|q| {
        let end = monotonic_ns();
        memory(json!({
            "event":"worker", "worker":WORKER.get(), "start_mono_ns":q.start, "end_mono_ns":end,
            "lifetime_ns":end.saturating_sub(q.start), "queue_wait_ns":q.wait,
            "claim_ns":q.claim, "steals":q.steals, "chunk_sizes":q.chunks, "checked":q.checked,
            "check_ns":q.work_ns, "longest_ns":q.longest.0, "longest_line":q.longest.1
        }));
    });
}

static MAP_COUNT: AtomicU64 = AtomicU64::new(0);
static MAP_NS: AtomicU64 = AtomicU64::new(0);

pub(crate) fn timed_map(ns: u64) {
    MAP_COUNT.fetch_add(1, Relaxed);
    MAP_NS.fetch_add(ns, Relaxed);
}

pub fn take_map_stats() -> (u64, u64) {
    (MAP_COUNT.swap(0, Relaxed), MAP_NS.swap(0, Relaxed))
}
