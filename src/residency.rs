//! Virtual allocation extents and present payload bytes. Each worker reads
//! its own extents while it still owns them. No dereferencing allocator memory.
use serde_json::{Value, json};
use std::{cell::Cell, time::Instant};

thread_local! {
    static LAST: Cell<Option<Instant>> = const { Cell::new(None) };
    static SAMPLING: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn sampling() -> bool { SAMPLING.get() }

pub(crate) fn at_boundary<T>(peak: bool, f: impl FnOnce() -> T) -> T {
    let due = peak || LAST.get().is_none_or(|at| at.elapsed().as_millis() >= 100);
    if due { LAST.set(Some(Instant::now())); }
    SAMPLING.set(due);
    let out = f();
    SAMPLING.set(false);
    out
}

#[cfg(target_os = "linux")]
pub(crate) fn present(start: usize, bytes: usize) -> Option<usize> {
    use std::{fs::File, os::unix::fs::FileExt, sync::OnceLock};
    static PAGES: OnceLock<Option<(File, usize)>> = OnceLock::new();
    let (file, page) = PAGES.get_or_init(|| {
        let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if size <= 0 { return None; }
        Some((File::open("/proc/self/pagemap").ok()?, size as usize))
    }).as_ref()?;
    let page = *page;
    let end = start.checked_add(bytes)?;
    let mut pos = start / page;
    let mut sum = 0;
    let mut buffer = [0u8; 8192];
    while pos < end.div_ceil(page) {
        let count = (end.div_ceil(page) - pos).min(buffer.len() / 8);
        file.read_exact_at(&mut buffer[..count * 8], (pos * 8) as u64).ok()?;
        for entry in buffer[..count * 8].chunks_exact(8) {
            if u64::from_ne_bytes(entry.try_into().ok()?) >> 63 != 0 {
                sum += end.min((pos + 1) * page) - start.max(pos * page);
            }
            pos += 1;
        }
    }
    Some(sum)
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn present(_: usize, _: usize) -> Option<usize> { None }

pub(crate) fn describe(row: &mut Value, start: usize, bytes: usize) {
    row["allocation_bytes"] = json!(bytes);
    if bytes == 0 { return; }
    if crate::attribution::addresses() {
        row["address"] = json!(start);
    }
    if SAMPLING.get() {
        row["resident_bytes"] = json!(present(start, bytes));
    }
}

pub(crate) fn chunks<T>(ptrs: &[*const T], n: usize) -> Value {
    let mut rows: Vec<(usize,usize)> = Vec::new();
    for &p in ptrs {
        let (start, bytes) = (p as usize, n * size_of::<T>());
        if let Some((base, len)) = rows.last_mut() && *base + *len == start {
            *len += bytes;
        } else {
            rows.push((start, bytes));
        }
    }
    Value::Array(rows.into_iter().map(|(ptr, bytes)| {
        let mut row = json!({});
        describe(&mut row, ptr, bytes);
        row
    }).collect())
}
