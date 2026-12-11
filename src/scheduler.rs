use crate::{
    diag::{self, Phase},
    error::{Error, Result},
    kernel::{Kernel, Task},
    reader::{export::Export, ndjson},
};
use serde_json::Value;
use crate::reader::export::Scanned;
use std::io::{BufRead, Cursor, Read};

/// Declarations a worker checks before starting over with a fresh kernel.
const RENEWAL: usize = 4096;

/// Bytes read at a time for scanning on other threads.
const BLOCK: usize = 4 << 20;

/// Lines of a block, with each line's record when it scanned.
struct Block {
    bytes: Vec<u8>,
    lines: Vec<(std::ops::Range<usize>, Option<Scanned>)>,
}

fn scan_block(bytes: Vec<u8>) -> Block {
    let mut lines = Vec::new();
    let mut start = 0;
    while start < bytes.len() {
        let end = bytes[start..]
            .iter()
            .position(|&byte| byte == b'\n')
            .map_or(bytes.len(), |offset| start + offset);
        let scanned = crate::reader::export::scan(&bytes[start..end]);
        lines.push((start..end, scanned));
        start = end + 1;
    }
    Block { bytes, lines }
}

static SIZE_HINT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[cfg(feature = "unsafe-skip-checks")]
fn load_only() -> bool {
    std::env::var("AITP_LOAD_ONLY").is_ok_and(|v| v == "1")
}

#[cfg(not(feature = "unsafe-skip-checks"))]
#[inline(always)]
const fn load_only() -> bool {
    false
}

fn fast_scan_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("AITP_FAST_SCAN").map_or(true, |v| v != "0"))
}

fn force_workers() -> bool {
    static FORCE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FORCE.get_or_init(|| std::env::var("AITP_FORCE_WORKERS").is_ok_and(|v| v == "1"))
}

fn chunk_override() -> Option<usize> {
    static CHUNK: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *CHUNK.get_or_init(|| {
        std::env::var("AITP_CHUNK_SIZE")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
    })
}

/// The input's size in bytes, when known, to size tables before loading.
pub fn set_size_hint(bytes: u64) {
    SIZE_HINT.store(bytes, std::sync::atomic::Ordering::Relaxed);
}

/// Bytes of export per expression node, rounded down (mathlib: about 59).
const BYTES_PER_NODE: u64 = 56;

pub fn check(input: impl BufRead) -> Result<usize> {
    crate::sampler::start();
    crate::profiler::start();
    let result = check_inner(input);
    crate::profiler::finish();
    crate::sampler::finish();
    result
}

fn check_inner(mut input: impl BufRead) -> Result<usize> {
    {
        let head = input.fill_buf().map_err(|err| Error::new(err.to_string()))?;
        if head.starts_with(b"SUSZ\r\n\x1a\n") {
            let mut bytes = Vec::new();
            input
                .read_to_end(&mut bytes)
                .map_err(|err| Error::new(err.to_string()))?;
            let mut kernel = Kernel::default();
            if bytes.len() >= 4096
                && std::env::var("AITP_PRESIZE").map_or(true, |value| value != "0")
            {
                kernel.reserve_nodes(bytes.len() / BYTES_PER_NODE as usize);
            }
            let skip = load_only();
            let threads = std::env::var("AITP_THREADS")
                .ok()
                .and_then(|value| value.parse().ok())
                .unwrap_or_else(|| {
                    if bytes.len() < (1 << 20) && !skip {
                        1
                    } else {
                        std::thread::available_parallelism().map_or(1, |n| n.get().min(12))
                    }
                })
                .max(1);
            if threads > 1 && !skip {
                kernel.defer_checks();
            }
            return crate::reader::susz::check_susz(&bytes, &mut kernel, threads, skip);
        }
    }
    let mut line = 0;
    let mut first = Vec::new();
    loop {
        first.clear();
        if input
            .read_until(b'\n', &mut first)
            .map_err(|err| Error::new(err.to_string()))?
            == 0
        {
            return Ok(0);
        }
        line += 1;
        if !first.iter().all(u8::is_ascii_whitespace) {
            break;
        }
    }

    let mut kernel = Kernel::default();
    let size = SIZE_HINT.load(std::sync::atomic::Ordering::Relaxed);
    let threads = std::env::var("AITP_THREADS")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .unwrap_or_else(|| {
            if size > 0 && size < (1 << 20) && !load_only() {
                1
            } else {
                std::thread::available_parallelism().map_or(1, |n| n.get().min(24))
            }
        })
        .max(1);
    let unindexed_override = std::env::var("AITP_UNINDEXED_ARENA").ok();
    let use_unindexed = match unindexed_override.as_deref() {
        Some("1") => true,
        Some("0") => false,
        _ => threads > 1 && size >= (16 << 20),
    };
    if use_unindexed {
        kernel.disable_arena_index();
    } else if size >= 4096 && std::env::var("AITP_PRESIZE").map_or(true, |value| value != "0") {
        kernel.reserve_nodes(usize::try_from(size / BYTES_PER_NODE).unwrap_or(usize::MAX));
    }
    if threads > 1 || use_unindexed {
        kernel.defer_checks();
    }
    let mut count = 0;
    if let Ok(header) = serde_json::from_slice::<Value>(&first)
        && let Some(meta) = header.get("meta")
    {
        let load_span = crate::profiler::enter_span("load_export");
        let mut export =
            Export::new(meta).map_err(|err| err.with_prefix(&format!("line {line}: ")))?;
        if size >= 4096 {
            export.reserve(size);
        }
        // Report declarations slower than AITP_SLOW seconds, for profiling.
        let slow = std::env::var("AITP_SLOW")
            .ok()
            .and_then(|value| value.parse::<f64>().ok());
        let mut number = line;
        // One line: `Ok(true)` when it added a declaration.
        let handle = |kernel: &mut Kernel,
                          export: &mut Export,
                          number: usize,
                          bytes: &[u8],
                          scanned: Option<Scanned>|
         -> Result<bool> {
            let at_line = |err: String| Error::new(format!("line {number}: {err}"));
            diag::read_bytes(bytes.len(), number as u64);
            if bytes.iter().all(u8::is_ascii_whitespace) {
                return Ok(false);
            }
            if let Some(scanned) = scanned
                && export.apply(kernel, scanned).is_some()
            {
                return Ok(false);
            }
            let decode = diag::enter(Phase::Decode, 0, 0);
            let record = serde_json::from_slice(bytes).map_err(|err| at_line(err.to_string()))?;
            drop(decode);
            let checkpoint = kernel.checkpoint();
            let started = std::time::Instant::now();
            kernel.set_line(number);
            let added = match export.record(kernel, record) {
                Ok(added) => added,
                Err(err) => {
                    // A deferred declaration before this line may fail too,
                    // and its failure comes first.
                    let tasks = kernel.take_tasks();
                    if let Some(failure) = check_parallel(kernel, tasks, threads) {
                        return Err(failure);
                    }
                    return Err(err.with_prefix(&format!("line {number}: ")));
                }
            };
            if added {
                diag::declaration_end(export.take_declaration(), kernel.checkpoint());
                if let Some(limit) = slow {
                    let seconds = started.elapsed().as_secs_f64();
                    if seconds >= limit {
                        eprintln!("slow: line {number}: {seconds:.2}s");
                    }
                }
                kernel.discard_temporary(checkpoint);
            }
            Ok(added)
        };
        let fast_scan = fast_scan_enabled();
        if fast_scan && threads > 1 && (size == 0 || size >= 2 << 20) {
            // Lines are scanned on other threads, blocks of them ahead of
            // adding them here in order.
            let scanners = (threads - 1).min(12);
            let (jobs, job_queue) = std::sync::mpsc::channel::<(usize, Vec<u8>)>();
            let job_queue = std::sync::Mutex::new(job_queue);
            let result: Result<()> = std::thread::scope(|scope| {
                let (done, results) = std::sync::mpsc::channel::<(usize, Block)>();
                for _ in 0..scanners {
                    let (job_queue, done) = (&job_queue, done.clone());
                    scope.spawn(move || {
                        loop {
                            let job = job_queue.lock().map_err(|_| ()).and_then(|q| q.recv().map_err(|_| ()));
                            let Ok((index, bytes)) = job else {
                                break;
                            };
                            let block = {
                                crate::profile_span!("reader_scan");
                                scan_block(bytes)
                            };
                            if done.send((index, block)).is_err() {
                                break;
                            }
                        }
                        crate::profiler::flush_thread();
                    });
                }
                drop(done);
                let mut read_block = || -> Result<Option<Vec<u8>>> {
                    crate::profile_span!("reader_io");
                    let mut bytes = Vec::with_capacity(BLOCK + 4096);
                    (&mut input)
                        .take(BLOCK as u64)
                        .read_to_end(&mut bytes)
                        .map_err(|err| Error::new(err.to_string()))?;
                    if bytes.is_empty() {
                        return Ok(None);
                    }
                    if bytes.last() != Some(&b'\n') {
                        input.read_until(b'\n', &mut bytes).map_err(|err| Error::new(err.to_string()))?;
                    }
                    Ok(Some(bytes))
                };
                let (mut sent, mut applied, mut finished) = (0, 0, false);
                let mut pending = std::collections::BTreeMap::new();
                let result = (|| {
                    loop {
                        while !finished && sent < applied + scanners * 3 {
                            match read_block()? {
                                Some(bytes) => {
                                    jobs.send((sent, bytes)).map_err(|_| Error::new("scanner stopped".into()))?;
                                    sent += 1;
                                }
                                None => finished = true,
                            }
                        }
                        if applied == sent {
                            return Ok(());
                        }
                        let block = loop {
                            if let Some(block) = pending.remove(&applied) {
                                break block;
                            }
                            let (index, block) =
                                results.recv().map_err(|_| Error::new("scanner stopped".into()))?;
                            pending.insert(index, block);
                        };
                        applied += 1;
                        let Block { bytes, lines } = block;
                        {
                            crate::profile_span!("arena_apply");
                            for (range, scanned) in lines {
                                number += 1;
                                if handle(&mut kernel, &mut export, number, &bytes[range], scanned)? {
                                    count += 1;
                                }
                            }
                        }
                    }
                })();
                drop(jobs);
                result
            });
            result?;
        } else {
            let mut scratch = Vec::new();
            loop {
                let avail = input
                    .fill_buf()
                    .map_err(|err| Error::new(format!("line {}: {err}", number + 1)))?;
                if avail.is_empty() {
                    if !scratch.is_empty() {
                        number += 1;
                        if fast_scan && export.scan_and_apply(&mut kernel, &scratch).is_some() {
                            diag::read_bytes(scratch.len(), number as u64);
                        } else if handle(&mut kernel, &mut export, number, &scratch, None)? {
                            count += 1;
                        }
                        scratch.clear();
                    }
                    break;
                }
                if scratch.is_empty() {
                    let mut pos = 0;
                    while let Some(rel) = avail[pos..].iter().position(|&b| b == b'\n') {
                        let line_bytes = &avail[pos..pos + rel];
                        number += 1;
                        if line_bytes.is_empty()
                            || (fast_scan
                                && export.scan_and_apply(&mut kernel, line_bytes).is_some())
                        {
                            diag::read_bytes(line_bytes.len() + 1, number as u64);
                        } else if handle(&mut kernel, &mut export, number, line_bytes, None)? {
                            count += 1;
                        }
                        pos += rel + 1;
                    }
                    if pos < avail.len() {
                        scratch.extend_from_slice(&avail[pos..]);
                    }
                    let consumed = avail.len();
                    input.consume(consumed);
                } else if let Some(rel) = avail.iter().position(|&b| b == b'\n') {
                    scratch.extend_from_slice(&avail[..rel]);
                    input.consume(rel + 1);
                    number += 1;
                    if scratch.is_empty()
                        || (fast_scan && export.scan_and_apply(&mut kernel, &scratch).is_some())
                    {
                        diag::read_bytes(scratch.len() + 1, number as u64);
                    } else if handle(&mut kernel, &mut export, number, &scratch, None)? {
                        count += 1;
                    }
                    scratch.clear();
                } else {
                    scratch.extend_from_slice(avail);
                    let consumed = avail.len();
                    input.consume(consumed);
                }
            }
        }
        // The tables from export indices are no longer needed.
        drop(export);
        drop(load_span);
        // For measuring loading alone (only enabled with `--features unsafe-skip-checks`).
        if load_only() {
            return Ok(count);
        }
        let tasks = kernel.take_tasks();
        if let Some(failure) = check_parallel(&mut kernel, tasks, threads) {
            return Err(failure);
        }
    } else {
        for entry in ndjson::read(Cursor::new(first).chain(input), line - 1) {
            let (number, decl) = entry?;
            kernel
                .add(decl)
                .map_err(|err| err.with_prefix(&format!("line {number}: ")))?;
            count += 1;
        }
    }
    Ok(count)
}

/// Check deferred declarations on `threads` threads; the failure of the
/// earliest failing one, as checking them in order would report.
pub(crate) fn check_parallel(kernel: &mut Kernel, tasks: Vec<Task>, threads: usize) -> Option<Error> {
    crate::profile_span!("parallel_check");
    use std::sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering::Relaxed},
    };
    if tasks.is_empty() {
        return None;
    }
    let seed = {
        crate::profile_span!("scheduler_seed");
        kernel.seed()
    };
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    // The earliest failure found: task index and message.
    let failure: Mutex<Option<(usize, Error)>> = Mutex::new(None);
    // Tasks that hit the lower recursion limit of worker threads.
    let retry: Mutex<Vec<usize>> = Mutex::new(Vec::new());
    let first_failure = || failure.lock().unwrap().as_ref().map(|(index, _)| *index);
    let fail = |index: usize, err: Error| {
        let mut failure = failure.lock().unwrap();
        if failure.as_ref().is_none_or(|(first, _)| index < *first) {
            let line = tasks[index].line;
            *failure = Some((index, err.with_prefix(&format!("line {line}: "))));
        }
    };
    let force = force_workers();
    let worker_count = if force {
        threads.min(tasks.len().max(1))
    } else {
        threads.min(tasks.len().div_ceil(128).max(1))
    };
    let finished = (Mutex::new(0usize), std::sync::Condvar::new());
    let panicked = std::sync::atomic::AtomicBool::new(false);
    struct FinishGuard<'a> {
        finished: &'a (Mutex<usize>, std::sync::Condvar),
        panicked: &'a std::sync::atomic::AtomicBool,
        total: usize,
    }
    impl Drop for FinishGuard<'_> {
        fn drop(&mut self) {
            let is_panic = std::thread::panicking();
            if is_panic {
                self.panicked.store(true, Relaxed);
            }
            let (lock, cvar) = self.finished;
            let mut count = lock.lock().unwrap_or_else(|e| e.into_inner());
            *count += 1;
            if *count == self.total || is_panic {
                cvar.notify_one();
            }
        }
    }
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..worker_count)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(WORKER_STACK)
                    .spawn_scoped(scope, || {
                        let _guard = FinishGuard {
                            finished: &finished,
                            panicked: &panicked,
                            total: worker_count,
                        };
                        diag::worker_thread();
                        let mut kernel = Some(Kernel::from_seed(&seed, Some(WORKER_RECURSION)));
                        let mut since_renewal = 0;
                        // Each worker takes runs of consecutive declarations,
                        // which share the most work (`Kernel::session`),
                        // shrinking dynamically near the tail to avoid stragglers.
                        let fixed_chunk = chunk_override().or_else(|| force.then_some(1));
                        let mut claimed = 0..0;
                        loop {
                            if panicked.load(Relaxed) {
                                break;
                            }
                            if claimed.is_empty() {
                                let chunk = fixed_chunk.unwrap_or_else(|| {
                                    let rem = tasks.len().saturating_sub(next.load(Relaxed));
                                    (rem / (worker_count * 16)).clamp(1, 32)
                                });
                                let start = next.fetch_add(chunk, Relaxed);
                                claimed = start..(start + chunk).min(tasks.len());
                            }
                            let Some(index) = claimed.next() else {
                                break;
                            };
                            // A fresh kernel now and then frees what the old
                            // one accumulated (caches, interned levels).
                            since_renewal += 1;
                            if since_renewal > RENEWAL {
                                since_renewal = 0;
                                drop(kernel.take());
                                kernel = Some(Kernel::from_seed(&seed, Some(WORKER_RECURSION)));
                            }
                            let kernel = kernel.as_mut().expect("worker kernel");
                            if first_failure().is_none_or(|first| index < first) {
                                match kernel.check_task(&tasks[index]) {
                                    Ok(()) => {}
                                    Err(err) if err.message == "kernel recursion limit exceeded" => {
                                        retry.lock().unwrap().push(index);
                                    }
                                    Err(err) => fail(index, err),
                                }
                            }
                            done.fetch_add(1, Relaxed);
                        }
                        crate::profiler::flush_thread();
                    })
                    .expect("cannot start a checker thread")
            })
            .collect();
        let (lock, cvar) = &finished;
        let mut count = lock.lock().unwrap_or_else(|e| e.into_inner());
        while *count < worker_count && !panicked.load(Relaxed) {
            let (guard, timeout) = cvar
                .wait_timeout(count, std::time::Duration::from_secs(1))
                .unwrap_or_else(|e| e.into_inner());
            count = guard;
            if timeout.timed_out() {
                diag::parallel_progress(done.load(Relaxed), tasks.len(), first_failure().is_some());
            }
        }
        drop(count);
        for worker in workers {
            if let Err(payload) = worker.join() {
                std::panic::resume_unwind(payload);
            }
        }
    });
    // Retry with the full recursion limit, on a thread with a full stack.
    let mut retry = retry.into_inner().unwrap();
    retry.sort_unstable();
    for index in retry {
        if first_failure().is_some_and(|first| first < index) {
            break;
        }
        let result = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(1024 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    diag::worker_thread();
                    Kernel::from_seed(&seed, None).check_task(&tasks[index])
                })
                .expect("cannot start a checker thread")
                .join()
        });
        match result {
            Ok(Ok(())) => {}
            Ok(Err(err)) => fail(index, err),
            Err(_) => fail(index, Error::new("checker thread panicked".into())),
        }
    }
    diag::parallel_progress(tasks.len(), tasks.len(), first_failure().is_some());
    if diag::level() >= diag::BASIC {
        let (accepted, bailed) = crate::kernel::nbe::statistics();
        eprintln!("[aitp] nbe accepted {accepted}, left to the kernel {bailed}");
        eprintln!("[aitp] nbe gave up at lines {:?}", &crate::kernel::nbe::bail_lines()[..crate::kernel::nbe::bail_lines().len().min(12)]);
    }
    failure.into_inner().unwrap().map(|(_, err)| err)
}

/// Worker threads get smaller stacks than the main checker thread, with a
/// recursion limit to match; the rare declaration that needs more is
/// retried with the full limit.
const WORKER_STACK: usize = 512 * 1024 * 1024;
const WORKER_RECURSION: usize = 1 << 17;

