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
    peak: AtomicU64,
    retries: Mutex<crate::hash::HashMap<(usize, &'static str), Value>>,
}

static OUTPUT: OnceLock<Option<Output>> = OnceLock::new();
static MAPPED: AtomicU64 = AtomicU64::new(0);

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

pub(crate) fn vector<T>(v: &Vec<T>) -> Value {
    json!({"len":v.len(), "capacity":v.capacity(), "payload_bytes":v.capacity() * size_of::<T>()})
}

pub(crate) fn memory(mut row: Value) {
    if let Some(out) = output() {
        row["ts_ns"] = json!(out.start.elapsed().as_nanos() as u64);
        row["input_mmap_bytes"] = json!(MAPPED.load(Relaxed));
        emit(&out.memory, row);
    }
}

fn rss(phase: &str) {
    let mut row = json!({"event":"rss", "phase":phase, "unit":"KiB"});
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
}

#[derive(Default)]
pub(crate) struct Stats {
    pub path: &'static str,
    pub steps: u64,
    pub clears: Vec<Value>,
    pub counts: crate::hash::HashMap<&'static str, u64>,
    pub hist: crate::hash::HashMap<&'static str, crate::hash::HashMap<&'static str, u64>>,
    pub sizes: crate::hash::HashMap<&'static str, crate::hash::HashMap<usize, u64>>,
    detailed: bool,
    trace: bool,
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
        s.events.push_back(event());
    });
}

pub(crate) struct Span {
    line: usize,
    name: &'static str,
    kind: &'static str,
    before: usize,
    start: Instant,
    instr: Option<u64>,
}

pub(crate) fn begin(line: usize, name: &'static str, kind: &'static str,
                    path: &'static str, before: usize) -> Option<Span> {
    let out = output()?;
    if CURRENT.with_borrow(Option::is_some) { return None; }
    let trace = out.target.as_ref().is_some_and(|q| q == name || q.parse::<usize>() == Ok(line));
    CURRENT.with_borrow_mut(|c| *c = Some(Stats {
        path, detailed: out.stats, trace, ..Stats::default()
    }));
    let instr = COUNTER.with(Counter::instructions);
    Some(Span { line, name, kind, before, start: Instant::now(), instr })
}

impl Span {
    pub(crate) fn finish(self, outcome: &str, after: usize, tables: impl FnOnce() -> Value) {
        let ns = self.start.elapsed().as_nanos() as u64;
        let instr = self.instr.and_then(|a| COUNTER.with(Counter::instructions)?.checked_sub(a));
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
        let tables = tables();
        let mut decl = json!({
            "event":"decl", "ts_ns":ts, "line":self.line, "name":self.name, "kind":self.kind,
            "path":s.path, "outcome":outcome, "worker":worker, "tid":tid,
            "instr":instr, "unit":if instr.is_some() {"instructions:u"} else {"ns"},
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
            "worker":worker, "tid":tid, "tables":tables, "clears":s.clears,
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
