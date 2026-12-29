//! Single-pass direct-to-Arena parallel NDJSON loader for large `lean4export`
//! 3.1.0 / 3.2.0 files.
//!
//! Architecture:
//! 1. **Boundary probe (< 5 ms)**:
//!    Reads the tail of the file to discover `total_ie` and `total_in`, splits
//!    `[data_start..file_len)` into tail-shrinking chunks aligned to `\n` (to
//!    eliminate tail stragglers on hybrid P/E/LP-E CPUs), and probes each
//!    chunk's first `ie` and `in` IDs in parallel so every chunk owns strictly
//!    disjoint slices of both `Arena::nodes` and `raw_names`.
//! 2. **Single-pass parallel scan directly into `Arena::nodes` + `raw_names`**:
//!    Pre-allocates `Arena::nodes` (1.71 GB) and `raw_names` (136 MB) ONCE as
//!    2 MiB THP-advised `mmap` VMAs. All worker threads steal chunks via
//!    zero-copy `mmap` (with `pread` fallback), streaming the ~97%
//!    dominant JSON lines directly up to `\n` with SWAR 8-byte decimal parsing,
//!    writing pure `Node`s directly through `ArenaSeqCursor` and raw names
//!    directly into `raw_names[id]` (backed by 1 `name_bytes` slab per worker).
//! 3. **Parallel sharded `Name` interning + `Level` / `Levels` + parallel patch**:
//!    Marks referenced `in` IDs in parallel, formats/hashes/dedups across 32
//!    shards in parallel, resolves `il` levels + O(1) 1-element `[u]` `Levels`
//!    cache + per-chunk dedup for `len >= 2`, patches placeholder nodes in
//!    parallel, and precomputes read-only `SimpleInductive` arena metadata
//!    (`telescope` / `mentions`) in parallel across all workers.
//! 4. **File-order declaration registration**:
//!    Registers all declarations in exact file order using pre-sized dense
//!    tables and prechecked simple-inductive metadata.
//!
//! Any non-contiguous ID, forward/duplicate reference, or syntax anomaly causes
//! `load_parallel_file` to return `Ok(None)` so the caller falls back cleanly
//! to the sequential loader.

#![cfg(unix)]

use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::{ArenaSeqCursor, TempNodeSlab},
        level::{Levels, Univ},
        lit::{ByteArrayLit, NatLit, StrLit},
        name::Name,
    },
    diag,
    error::{Error, Result},
    hash::{HashMap, HashSet},
    kernel::{Kernel, LazyBlock},
    reader::{
        export::{
            Part, Scanned, ScannedDecl, ScannedExpr, ScannedLevel, apply_inductive_value,
            scan_into,
        },
        loader::{
            CompactRawName, FastDeclKind, MappedFile, ParamsCache, RawNameSlab,
            RawSimpleInductive, precheck_simple_inductive_ro, register_fast_decl,
            register_raw_simple_inductive, resolve_names_parallel,
        },
        ndjson_blocks::{self, NdjsonBlock, NdjsonProofContext, Segment, SharedRank},
        simd,
    },
};
use crate::reader::json::{self, Value};
use std::{
    fs::File,
    os::unix::fs::FileExt,
    sync::{
        Arc,
        atomic::{AtomicU8, AtomicUsize, Ordering},
    },
    time::Instant,
};

const IO_SLICE: usize = 2 << 20;

#[derive(Clone, Copy)]
enum PatchKind {
    Const {
        name: u32,
        us_off: u32,
        us_len: u16,
        in_lim: u32,
        il_lim: u32,
    },
    Sort {
        lvl: u32,
        il_lim: u32,
    },
    Proj {
        type_name: u32,
        idx: u32,
        st: u32,
        in_lim: u32,
    },
    Str {
        off: u32,
        len: u32,
    },
    ByteArray {
        off: u32,
        len: u32,
    },
    BigNat {
        off: u32,
        len: u32,
    },
}

#[derive(Clone, Copy)]
struct NodePatch {
    ie: u32,
    kind: PatchKind,
}

#[derive(Clone, Copy)]
struct ChunkLevel {
    id: u32,
    kind: ScannedLevel,
    in_lim: u32,
}

enum DeclPayload {
    Fast(ScannedDecl),
    SimpleInd(Box<RawSimpleInductive>),
    Inductive(Box<Value>),
}

struct ChunkDecl {
    line_off: usize,
    /// Absolute file offset of the record line (`u64::MAX` when unknown).
    byte_start: u64,
    ie_lim: u32,
    in_lim: u32,
    payload: DeclPayload,
}

struct WorkerScratch {
    worker_id: u32,
    io_buf: Vec<u8>,
    carry: Vec<u8>,
    u64_pool: Vec<u64>,
    /// Single per-worker byte slab holding all `in:str` bytes scanned by this worker.
    name_bytes: Vec<u8>,
}

impl WorkerScratch {
    fn new(worker_id: u32, use_mmap: bool) -> Self {
        Self {
            worker_id,
            io_buf: if use_mmap { Vec::new() } else { vec![0u8; IO_SLICE] },
            carry: Vec::with_capacity(4096),
            u64_pool: Vec::with_capacity(64),
            name_bytes: Vec::with_capacity(4 << 20),
        }
    }
}

/// Set when a line is certainly malformed (not JSON, or a literal of the
/// wrong shape): the export is rejected without the line-by-line reader
/// loading and checking everything before that line again.
static MALFORMED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[cold]
fn malformed() {
    MALFORMED.store(true, Ordering::Relaxed);
}

struct ChunkScanResult {
    /// Its place among the chunks.
    chunk: u32,
    ok: bool,
    /// Absolute file offset of the line being parsed by the non-pure paths.
    line_start: u64,
    line_count: usize,
    start_line: usize,
    start_ie: u32,
    start_in: u32,
    start_il: u32,
    in_cursor: u32,
    in_end: u32,
    first_il: Option<u32>,
    last_il: u32,
    patches: Vec<NodePatch>,
    us_pool: Vec<u32>,
    str_bytes: Vec<u8>,
    levels: Vec<ChunkLevel>,
    decls: Vec<ChunkDecl>,
    decl_lp_pool: Vec<u32>,
}

#[inline(always)]
fn eq_u64_le(bytes: &[u8], off: usize, pat: &[u8; 8]) -> bool {
    let a = unsafe { (bytes.as_ptr().add(off) as *const u64).read_unaligned() };
    let b = u64::from_ne_bytes(*pat);
    a == b
}

#[inline(always)]
fn eq_u32_le(bytes: &[u8], off: usize, pat: &[u8; 4]) -> bool {
    let a = unsafe { (bytes.as_ptr().add(off) as *const u32).read_unaligned() };
    let b = u32::from_ne_bytes(*pat);
    a == b
}

/// The number whose eight decimal digits are the bytes of `x`, the first
/// (lowest) byte the most significant.
#[inline(always)]
fn eight_digits(x: u64) -> u32 {
    #[cfg(all(target_arch = "x86_64", target_feature = "ssse3"))]
    // SAFETY: the target has SSSE3.
    unsafe {
        use std::arch::x86_64::*;
        let x = _mm_cvtsi64_si128(x as i64);
        let x = _mm_maddubs_epi16(x, _mm_set1_epi16(0x010A)); // pairs, up to 99
        let x = _mm_madd_epi16(x, _mm_set1_epi32(0x0001_0064)); // fours, up to 9999
        let x = _mm_packs_epi32(x, x);
        _mm_cvtsi128_si32(_mm_madd_epi16(x, _mm_set1_epi32(0x0001_2710))) as u32
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "ssse3")))]
    {
        let x = ((x & 0x0F00_0F00_0F00_0F00) >> 8) + ((x & 0x000F_000F_000F_000F) * 10);
        let x = ((x & 0x00FF_0000_00FF_0000) >> 16) + ((x & 0x0000_00FF_0000_00FF) * 100);
        ((x >> 32) + ((x & 0xFFFF) * 10000)) as u32
    }
}

/// Branchless SWAR 8-byte decimal `u32` parser for hot streaming paths where
/// the caller immediately validates a non-digit delimiter (`','`, `'}'`, `']'`, `'\n'`).
#[inline(always)]
fn parse_u32_delim(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let len = bytes.len();
    let p = *pos;
    if p + 8 <= len {
        let w = unsafe { (bytes.as_ptr().add(p) as *const u64).read_unaligned() }.to_le();
        let d = w.wrapping_sub(0x3030_3030_3030_3030);
        let not_digit = (d | d.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
        let n = (not_digit.trailing_zeros() >> 3) as usize;
        if n == 0 {
            return None;
        }
        if (d & 0xFF) == 0 && n > 1 {
            return None;
        }
        let mut val = eight_digits(d << ((8 - n) << 3));
        if n < 8 {
            *pos = p + n;
            return Some(val);
        }
        let mut i = p + 8;
        if i < len {
            let d8 = unsafe { *bytes.get_unchecked(i) }.wrapping_sub(b'0');
            if d8 <= 9 {
                val = val * 10 + u32::from(d8);
                i += 1;
                if i < len {
                    let d9 = unsafe { *bytes.get_unchecked(i) }.wrapping_sub(b'0');
                    if d9 <= 9 {
                        let v64 = u64::from(val) * 10 + u64::from(d9);
                        val = u32::try_from(v64).ok()?;
                        i += 1;
                    }
                }
            }
        }
        *pos = i;
        return Some(val);
    }
    if p >= len {
        return None;
    }
    let b0 = unsafe { *bytes.get_unchecked(p) };
    let d0 = b0.wrapping_sub(b'0');
    if d0 > 9 {
        return None;
    }
    if d0 == 0 {
        *pos = p + 1;
        return Some(0);
    }
    let mut val = u32::from(d0);
    let mut i = p + 1;
    while i < len {
        let d = unsafe { *bytes.get_unchecked(i) }.wrapping_sub(b'0');
        if d > 9 {
            *pos = i;
            return Some(val);
        }
        val = val * 10 + u32::from(d);
        i += 1;
    }
    *pos = i;
    Some(val)
}

/// Skip a valid decimal `u32` (for ignored binder `name` fields) without
/// computing its integer value (saves 3 multiplies on 20M `lam`/`forallE` lines).
#[inline(always)]
fn skip_u32_delim(bytes: &[u8], pos: &mut usize) -> bool {
    let len = bytes.len();
    let p = *pos;
    if p + 8 <= len {
        let w = unsafe { (bytes.as_ptr().add(p) as *const u64).read_unaligned() }.to_le();
        let d = w.wrapping_sub(0x3030_3030_3030_3030);
        let not_digit = (d | d.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
        let n = (not_digit.trailing_zeros() >> 3) as usize;
        if n == 0 || ((d & 0xFF) == 0 && n > 1) {
            return false;
        }
        if n < 8 {
            *pos = p + n;
            return true;
        }
        let mut i = p + 8;
        while i < len && unsafe { *bytes.get_unchecked(i) }.wrapping_sub(b'0') <= 9 {
            i += 1;
        }
        if i - p > 10 {
            return false;
        }
        *pos = i;
        return true;
    }
    parse_u32_delim(bytes, pos).is_some()
}

#[inline(always)]
fn eat_lit(bytes: &[u8], pos: &mut usize, lit: &[u8]) -> bool {
    let p = *pos;
    if bytes.len() >= p + lit.len() && &bytes[p..p + lit.len()] == lit {
        *pos = p + lit.len();
        true
    } else {
        false
    }
}

#[inline(always)]
fn skip_u32_array(bytes: &[u8], pos: &mut usize) -> bool {
    if !eat_lit(bytes, pos, b"[") {
        return false;
    }
    if eat_lit(bytes, pos, b"]") {
        return true;
    }
    loop {
        if !skip_u32_delim(bytes, pos) {
            return false;
        }
        if eat_lit(bytes, pos, b",") {
            continue;
        }
        return eat_lit(bytes, pos, b"]");
    }
}

#[inline(always)]
fn parse_u32_array_into(bytes: &[u8], pos: &mut usize, out: &mut Vec<u32>) -> bool {
    if !eat_lit(bytes, pos, b"[") {
        return false;
    }
    if eat_lit(bytes, pos, b"]") {
        return true;
    }
    loop {
        let Some(v) = parse_u32_delim(bytes, pos) else {
            return false;
        };
        out.push(v);
        if eat_lit(bytes, pos, b",") {
            continue;
        }
        return eat_lit(bytes, pos, b"]");
    }
}

/// Parse a canonical `app`, `lam` or `forallE` record `line` (without its
/// newline) into `(ie, node, child0, child1)` with raw export ids, where the
/// children are `(fn, arg)` or `(type, body)`. `None` for any other shape.
#[inline]
pub(crate) fn parse_pure_line(line: &[u8]) -> Option<(u32, Node, u32, u32)> {
    let mut p = 0usize;
    let dummy = ExprId::from_raw(1)?;
    if eat_lit(line, &mut p, b"{\"app\":{\"arg\":") {
        let a = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b",\"fn\":") {
            return None;
        }
        let f = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b"},\"ie\":") {
            return None;
        }
        let id = parse_u32_delim(line, &mut p)?;
        return (line.get(p..) == Some(b"}")).then_some((id, Node::App(dummy, dummy), f, a));
    }
    if eat_lit(line, &mut p, b"{\"ie\":") {
        let id = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b",\"lam\":{\"binderInfo\":")
            || !skip_binder_info(line, &mut p)
            || !eat_lit(line, &mut p, b",\"body\":")
        {
            return None;
        }
        let b = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b",\"name\":")
            || !skip_u32_delim(line, &mut p)
            || !eat_lit(line, &mut p, b",\"type\":")
        {
            return None;
        }
        let t = parse_u32_delim(line, &mut p)?;
        return (line.get(p..) == Some(b"}}")).then_some((id, Node::Lam(dummy, dummy), t, b));
    }
    if eat_lit(line, &mut p, b"{\"forallE\":{\"binderInfo\":") {
        if !skip_binder_info(line, &mut p) || !eat_lit(line, &mut p, b",\"body\":") {
            return None;
        }
        let b = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b",\"name\":")
            || !skip_u32_delim(line, &mut p)
            || !eat_lit(line, &mut p, b",\"type\":")
        {
            return None;
        }
        let t = parse_u32_delim(line, &mut p)?;
        if !eat_lit(line, &mut p, b"},\"ie\":") {
            return None;
        }
        let id = parse_u32_delim(line, &mut p)?;
        return (line.get(p..) == Some(b"}")).then_some((id, Node::Pi(dummy, dummy), t, b));
    }
    None
}

#[inline(always)]
fn skip_binder_info(bytes: &[u8], pos: &mut usize) -> bool {
    let p = *pos;
    if p + 16 <= bytes.len() {
        let b1 = unsafe { *bytes.get_unchecked(p + 1) };
        match b1 {
            b'd' if eq_u64_le(bytes, p, b"\"default")
                && unsafe { *bytes.get_unchecked(p + 8) == b'"' } =>
            {
                *pos = p + 9;
                return true;
            }
            b'i' => {
                if eq_u64_le(bytes, p, b"\"implici")
                    && unsafe {
                        *bytes.get_unchecked(p + 8) == b't' && *bytes.get_unchecked(p + 9) == b'"'
                    }
                {
                    *pos = p + 10;
                    return true;
                }
                if &bytes[p..p + 14] == b"\"instImplicit\"" {
                    *pos = p + 14;
                    return true;
                }
            }
            b's' if &bytes[p..p + 16] == b"\"strictImplicit\"" => {
                *pos = p + 16;
                return true;
            }
            _ => {}
        }
        return false;
    }
    let rest = &bytes[p..];
    if rest.starts_with(b"\"default\"") {
        *pos += 9;
        true
    } else if rest.starts_with(b"\"implicit\"") {
        *pos += 10;
        true
    } else if rest.starts_with(b"\"instImplicit\"") {
        *pos += 14;
        true
    } else if rest.starts_with(b"\"strictImplicit\"") {
        *pos += 16;
        true
    } else {
        false
    }
}

#[inline(always)]
fn find_short_json_str_end(bytes: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    let len = bytes.len();
    while i + 8 <= len {
        let w = unsafe { (bytes.as_ptr().add(i) as *const u64).read_unaligned() }.to_le();
        let xq = w ^ 0x2222_2222_2222_2222;
        let has_q = xq.wrapping_sub(0x0101_0101_0101_0101) & !xq & 0x8080_8080_8080_8080;
        let xb = w ^ 0x5C5C_5C5C_5C5C_5C5C;
        let has_b = xb.wrapping_sub(0x0101_0101_0101_0101) & !xb & 0x8080_8080_8080_8080;
        let has_ctrl = w.wrapping_sub(0x2020_2020_2020_2020) & !w & 0x8080_8080_8080_8080;
        let m = has_q | has_b | has_ctrl;
        if m != 0 {
            let off = i + (m.trailing_zeros() >> 3) as usize;
            return if unsafe { *bytes.get_unchecked(off) } == b'"' {
                Some(off)
            } else {
                None
            };
        }
        i += 8;
        if i >= 24 {
            return simd::find_json_string_end(&bytes[i..]).map(|r| i + r);
        }
    }
    simd::find_json_string_end(&bytes[i..]).map(|r| i + r)
}

fn try_extract_raw_simple_inductive(data: &Value) -> Option<RawSimpleInductive> {
    let idx_u32 = |v: &Value| -> Option<u32> { u32::try_from(v.as_u64()?).ok() };
    let idx_usize = |v: &Value| -> Option<usize> { usize::try_from(v.as_u64()?).ok() };
    let idx_arr = |v: &Value| -> Option<Vec<u32>> {
        v.as_array()?.iter().map(idx_u32).collect()
    };
    let types = data["types"].as_array()?;
    if types.len() != 1 || idx_usize(&types[0]["numNested"])? != 0 {
        return None;
    }
    let ty = &types[0];
    let ctors = data["ctors"].as_array()?;
    let recs = data["recs"].as_array()?;
    if recs.len() != 1 {
        return None;
    }
    let num_params = idx_usize(&ty["numParams"])?;
    let num_indices = idx_usize(&ty["numIndices"])?;
    let type_name = idx_u32(&ty["name"])?;
    let type_params = idx_arr(&ty["levelParams"])?;
    let is_unsafe = ty["isUnsafe"].as_bool()?;
    if idx_arr(&ty["all"])? != [type_name] {
        return None;
    }
    let mut constructors = Vec::with_capacity(ctors.len());
    for (i, ctor) in ctors.iter().enumerate() {
        if ctor["isUnsafe"].as_bool() != Some(is_unsafe)
            || idx_usize(&ctor["numParams"])? != num_params
            || idx_usize(&ctor["cidx"])? != i
            || idx_u32(&ctor["induct"])? != type_name
            || idx_arr(&ctor["levelParams"])? != type_params
        {
            return None;
        }
        let fields = idx_usize(&ctor["numFields"])?;
        constructors.push((idx_u32(&ctor["name"])?, idx_u32(&ctor["type"])?, fields));
    }
    if idx_arr(&ty["ctors"])?
        .iter()
        .ne(constructors.iter().map(|(n, _, _)| n))
    {
        return None;
    }
    let rec = &recs[0];
    if rec["isUnsafe"].as_bool() != Some(is_unsafe)
        || idx_usize(&rec["numParams"])? != num_params
        || idx_usize(&rec["numIndices"])? != num_indices
        || rec["numMotives"].as_u64() != Some(1)
        || idx_usize(&rec["numMinors"])? != ctors.len()
        || idx_arr(&rec["all"])? != [type_name]
    {
        return None;
    }
    let rules_arr = rec["rules"].as_array()?;
    let mut rec_rules = Vec::with_capacity(rules_arr.len());
    for rule in rules_arr {
        rec_rules.push((
            idx_u32(&rule["ctor"])?,
            idx_u32(&rule["rhs"])?,
            idx_usize(&rule["nfields"])?,
        ));
    }
    let flags = if ty.get("isImpredicative").is_some()
        || ty.get("isK").is_some()
        || ty.get("hasProjections").is_some()
        || ty.get("hasEta").is_some()
        || ty.get("hasLargeElim").is_some()
    {
        Some(crate::kernel::inductive::InductiveFlags {
            is_impredicative: ty["isImpredicative"].as_bool()?,
            is_k: ty["isK"].as_bool()?,
            has_projections: ty["hasProjections"].as_bool()?,
            has_eta: ty["hasEta"].as_bool()?,
            has_large_elim: ty["hasLargeElim"].as_bool()?,
        })
    } else {
        None
    };
    Some(RawSimpleInductive {
        name: type_name,
        num_params,
        num_indices,
        params: type_params,
        ty: idx_u32(&ty["type"])?,
        constructors,
        rec_name: idx_u32(&rec["name"])?,
        rec_params: idx_arr(&rec["levelParams"])?,
        rec_ty: idx_u32(&rec["type"])?,
        rec_k: rec["k"].as_bool()?,
        rec_rules,
        flags,
        is_unsafe,
        prechecked: None,
    })
}

fn extract_ie_from_line(line: &[u8]) -> Option<u32> {
    if line.starts_with(b"{\"ie\":") {
        let mut p = 6;
        let id = parse_u32_delim(line, &mut p)?;
        if p < line.len() && line[p] == b',' {
            return Some(id);
        }
    }
    let len = line.len();
    if len >= 9 && line[len - 1] == b'}' {
        let scan_start = len.saturating_sub(24);
        let tail = &line[scan_start..len - 1];
        for i in 0..tail.len().saturating_sub(6) {
            if &tail[i..i + 6] == b",\"ie\":" {
                let mut p = i + 6;
                if let Some(id) = parse_u32_delim(tail, &mut p)
                    && p == tail.len()
                {
                    return Some(id);
                }
            }
        }
    }
    None
}

fn extract_in_from_line(line: &[u8]) -> Option<u32> {
    if line.starts_with(b"{\"in\":") {
        let mut p = 6;
        let id = parse_u32_delim(line, &mut p)?;
        if p < line.len() && line[p] == b',' {
            return Some(id);
        }
    }
    None
}

fn probe_first_ie_in(file: &File, chunk_start: u64, chunk_end: u64) -> (Option<u32>, Option<u32>) {
    let probe_len = ((chunk_end - chunk_start) as usize).min(64 * 1024);
    let mut buf = vec![0u8; probe_len];
    let mut got = 0usize;
    while got < probe_len {
        match file.read_at(&mut buf[got..probe_len], chunk_start + got as u64) {
            Ok(0) => break,
            Ok(n) => got += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return (None, None),
        }
    }
    let mut first_ie = None;
    let mut first_in = None;
    let mut pos = 0usize;
    while pos < got && (first_ie.is_none() || first_in.is_none()) {
        let rel = simd::find_newline(&buf[pos..got]).unwrap_or(got - pos);
        let mut line = &buf[pos..pos + rel];
        if line.last() == Some(&b'\r') {
            line = &line[..line.len() - 1];
        }
        if first_ie.is_none() {
            first_ie = extract_ie_from_line(line);
        }
        if first_in.is_none() {
            first_in = extract_in_from_line(line);
        }
        pos += rel + 1;
    }
    (first_ie, first_in)
}

fn probe_last_ie_in(file: &File, data_start: u64, file_len: u64) -> (Option<u32>, Option<u32>) {
    let probe_len = ((file_len - data_start) as usize).min(512 * 1024);
    let start = file_len - probe_len as u64;
    let mut buf = vec![0u8; probe_len];
    let mut got = 0usize;
    while got < probe_len {
        match file.read_at(&mut buf[got..probe_len], start + got as u64) {
            Ok(0) => break,
            Ok(n) => got += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return (None, None),
        }
    }
    let mut last_ie = None;
    let mut last_in = None;
    let mut end = got;
    while end > 0 && (last_ie.is_none() || last_in.is_none()) {
        while end > 0 && (buf[end - 1] == b'\n' || buf[end - 1] == b'\r') {
            end -= 1;
        }
        if end == 0 {
            break;
        }
        let mut line_start = end;
        while line_start > 0 && buf[line_start - 1] != b'\n' {
            line_start -= 1;
        }
        let line = &buf[line_start..end];
        if last_ie.is_none() {
            last_ie = extract_ie_from_line(line);
        }
        if last_in.is_none() {
            last_in = extract_in_from_line(line);
        }
        end = line_start;
    }
    (last_ie, last_in)
}

macro_rules! push_pair_direct {
    ($cursor:expr, $id:expr, $tag:expr, $a:expr, $b:expr) => {{
        let id: u32 = $id;
        if (id as usize) != $cursor.index() || $cursor.index() >= $cursor.end() {
            return Err(());
        }
        unsafe {
            $cursor.push_pair($tag, $a, $b);
        }
    }};
}

macro_rules! push_ie_direct {
    ($cursor:expr, $id:expr, $node:expr) => {{
        let id: u32 = $id;
        if (id as usize) != $cursor.index() || $cursor.index() >= $cursor.end() {
            return Err(());
        }
        unsafe {
            $cursor.push($node);
        }
    }};
}

/// Push a node that the next of `$out.patches` describes.
macro_rules! push_pending_direct {
    ($cursor:expr, $id:expr, $out:expr) => {{
        let id: u32 = $id;
        if (id as usize) != $cursor.index() || $cursor.index() >= $cursor.end() {
            return Err(());
        }
        unsafe {
            $cursor.push_pending($out.chunk, $out.patches.len());
        }
    }};
}

macro_rules! push_in_direct {
    ($raw_names:expr, $out:expr, $id:expr, $pre:expr, $off_or_num:expr, $len:expr, $slab:expr) => {{
        let id: u32 = $id;
        if id == 0 || $pre >= id || id != $out.in_cursor || id >= $out.in_end {
            return Err(());
        }
        unsafe {
            $raw_names.write(
                id as usize,
                CompactRawName {
                    parent: $pre,
                    off_or_num: $off_or_num,
                    len: $len,
                    slab: $slab,
                },
            );
        }
        $out.in_cursor = id + 1;
    }};
}

#[inline(always)]
unsafe fn eq_u64_ptr(ptr: *const u8, pat: &[u8; 8]) -> bool {
    unsafe { (ptr as *const u64).read_unaligned() == u64::from_ne_bytes(*pat) }
}

/// Branchless SWAR 8-byte decimal `u32` parser when at least 16 bytes remain
/// after `ptr.add(*pos)` (eliminates all slice bounds checks in the hot loop).
#[inline(always)]
unsafe fn parse_u32_hot(base: *const u8, pos: &mut usize) -> Option<u32> {
    let p = *pos;
    let w = unsafe { (base.add(p) as *const u64).read_unaligned() }.to_le();
    let d = w.wrapping_sub(0x3030_3030_3030_3030);
    let not_digit = (d | d.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
    let first = d as u8;
    if not_digit != 0 {
        // The first other byte's top bit, `8 * digits + 7`.
        let at = not_digit.trailing_zeros();
        if first.wrapping_sub(1) > 8 {
            if first != 0 || at != 15 {
                return None;
            }
            *pos = p + 1;
            return Some(0);
        }
        *pos = p + (at >> 3) as usize;
        return Some(eight_digits(d << (71 - at)));
    }
    if first == 0 {
        return None;
    }
    let mut val = eight_digits(d);
    let mut i = p + 8;
    let d8 = unsafe { *base.add(i) }.wrapping_sub(b'0');
    if d8 <= 9 {
        val = val * 10 + u32::from(d8);
        i += 1;
        let d9 = unsafe { *base.add(i) }.wrapping_sub(b'0');
        if d9 <= 9 {
            val = u32::try_from(u64::from(val) * 10 + u64::from(d9)).ok()?;
            i += 1;
        }
    }
    *pos = i;
    Some(val)
}

#[inline(always)]
unsafe fn skip_u32_hot(base: *const u8, pos: &mut usize) -> bool {
    let p = *pos;
    let w = unsafe { (base.add(p) as *const u64).read_unaligned() }.to_le();
    let d = w.wrapping_sub(0x3030_3030_3030_3030);
    let not_digit = (d | d.wrapping_add(0x7676_7676_7676_7676)) & 0x8080_8080_8080_8080;
    let first = d as u8;
    if not_digit != 0 {
        // As in `parse_u32_hot`.
        let at = not_digit.trailing_zeros();
        if first.wrapping_sub(1) > 8 && (first != 0 || at != 15) {
            return false;
        }
        *pos = p + (at >> 3) as usize;
        return true;
    }
    if first == 0 {
        return false;
    }
    let mut i = p + 8;
    if unsafe { *base.add(i) }.wrapping_sub(b'0') <= 9 {
        i += 1;
        if unsafe { *base.add(i) }.wrapping_sub(b'0') <= 9 {
            i += 1;
            if unsafe { *base.add(i) }.wrapping_sub(b'0') <= 9 {
                return false;
            }
        }
    }
    *pos = i;
    true
}

#[inline(always)]
unsafe fn skip_binder_info_hot(base: *const u8, pos: &mut usize) -> bool {
    let p = *pos;
    let ptr = unsafe { base.add(p) };
    match unsafe { *ptr.add(1) } {
        b'd' if unsafe { eq_u64_ptr(ptr, b"\"default") && *ptr.add(8) == b'"' } => {
            *pos = p + 9;
            true
        }
        b'i' => {
            if unsafe { eq_u64_ptr(ptr, b"\"implici") && *ptr.add(8) == b't' && *ptr.add(9) == b'"' }
            {
                *pos = p + 10;
                true
            } else if unsafe {
                eq_u64_ptr(ptr, b"\"instImp")
                    && eq_u64_ptr(ptr.add(5), b"Implicit")
                    && *ptr.add(13) == b'"'
            } {
                *pos = p + 14;
                true
            } else {
                false
            }
        }
        b's' if unsafe {
            eq_u64_ptr(ptr, b"\"strictI") && eq_u64_ptr(ptr.add(8), b"mplicit\"")
        } =>
        {
            *pos = p + 16;
            true
        }
        _ => false,
    }
}

/// The first id that is written with more than eight digits.
const WIDE_ID: u32 = 100_000_000;

/// Cached ASCII decimal representation of `cursor.index()` so
/// `try_parse_pure_expr_hot` verifies sequential `ie` IDs in 3 instructions
/// instead of running SWAR decimal parsing on every line. Without `WIDE`, no
/// text matches an id from `WIDE_ID` on.
struct IdAscii<const WIDE: bool> {
    val: u32,
    /// Steps until the last digit needs a carry.
    left: u32,
    /// The digits, or the last eight of them.
    bytes: u64,
    mask: u64,
    /// One in the last digit.
    unit: u64,
    len: usize,
    /// From `WIDE_ID` on, the one or two digits before `bytes`.
    head: u16,
    head_mask: u16,
}

impl<const WIDE: bool> IdAscii<WIDE> {
    #[inline(always)]
    fn new(v: u32) -> Self {
        let mut s = Self {
            val: 0,
            left: 0,
            bytes: 0,
            mask: 0,
            unit: 0,
            len: 0,
            head: 0,
            head_mask: 0,
        };
        s.set(v);
        s
    }

    #[inline(never)]
    fn set(&mut self, v: u32) {
        self.val = v;
        if !WIDE && v >= WIDE_ID {
            // No text matches, and none is counted up.
            self.left = u32::MAX;
            (self.bytes, self.mask, self.unit, self.len) = (u64::MAX, 0, 0, 0);
            return;
        }
        let mut buf = [0u8; 10];
        let mut x = v;
        let mut n = 0usize;
        loop {
            buf[n] = b'0' + (x % 10) as u8;
            x /= 10;
            n += 1;
            if x == 0 {
                break;
            }
        }
        buf[..n].reverse();
        let (head, tail) = (n.saturating_sub(8), n.min(8));
        let mut last = [0u8; 8];
        last[..tail].copy_from_slice(&buf[head..n]);
        self.bytes = u64::from_le_bytes(last);
        self.mask = u64::MAX >> (64 - tail * 8);
        self.unit = 1u64 << ((tail - 1) * 8);
        self.head_mask = [0, 0xFF, 0xFFFF][head];
        self.head = u16::from_le_bytes([buf[0], buf[1]]) & self.head_mask;
        self.left = 10 - v % 10;
        self.len = n;
    }

    #[inline(always)]
    fn sync(&mut self, expected: usize) {
        let cur = self.val as usize;
        if expected == cur {
            return;
        }
        if expected == cur + 1 {
            self.bump();
        } else {
            self.set(expected as u32);
        }
    }

    #[inline(always)]
    fn bump(&mut self) {
        self.val += 1;
        self.bytes = self.bytes.wrapping_add(self.unit);
        self.left -= 1;
        if self.left == 0 {
            self.carry();
        }
    }

    /// Carry the ten that the last digit has reached.
    #[inline(never)]
    fn carry(&mut self) {
        if self.len == 0 {
            self.left = u32::MAX;
            return;
        }
        self.left = 10;
        let mut shift = (self.len.min(8) - 1) * 8;
        while shift > 0 {
            self.bytes -= 10u64 << shift;
            shift -= 8;
            self.bytes += 1u64 << shift;
            if (self.bytes >> shift) & 0xFF <= u64::from(b'9') {
                return;
            }
        }
        // Rolled over a power of 10 (e.g. 999_999 -> 1_000_000).
        self.set(self.val);
    }

    /// Whether the text at `pos` starts with the id.
    #[inline(always)]
    unsafe fn matches(&self, base: *const u8, mut pos: usize) -> bool {
        if WIDE {
            let w = unsafe { (base.add(pos) as *const u16).read_unaligned() }.to_le();
            if w & self.head_mask != self.head {
                return false;
            }
            pos += self.len.saturating_sub(8);
        }
        let w = unsafe { (base.add(pos) as *const u64).read_unaligned() }.to_le();
        (w & self.mask) == self.bytes
    }
}

/// Ultra-lean unchecked hot path for the 88.2% pure expression records (`app` 70.2%,
/// `lam` 9.8%, `forallE` 8.2%). Caller guarantees `*pos + 128 <= end`, so all
/// fixed-width literal matches and SWAR digit loads need zero bounds checks.
#[inline(always)]
unsafe fn try_parse_pure_expr_hot<const WIDE: bool>(
    base: *const u8,
    pos: &mut usize,
    cursor: &mut ArenaSeqCursor,
    id_ascii: &mut IdAscii<WIDE>,
) -> std::result::Result<bool, ()> {
    debug_assert_eq!(id_ascii.val as usize, cursor.index());
    let start = *pos;
    let ptr = unsafe { base.add(start) };
    if unsafe { *ptr } != b'{' {
        return Ok(false);
    }
    let b2 = unsafe { *ptr.add(2) };

    if b2 == b'a' {
        // 70.2%: `{"app":{"arg":<a>,"fn":<f>},"ie":<id>}\n`
        if unsafe { eq_u64_ptr(ptr, b"{\"app\":{") && eq_u64_ptr(ptr.add(6), b":{\"arg\":") } {
            let mut p = start + 14;
            if let Some(a) = unsafe { parse_u32_hot(base, &mut p) } {
                // `,"fn":` = 6 bytes: 0x3A22_6E66_222C (little-endian)
                let w_fn = unsafe { (base.add(p) as *const u64).read_unaligned() }.to_le();
                if (w_fn & 0x0000_FFFF_FFFF_FFFF) == 0x0000_3A22_6E66_222C {
                    p += 6;
                    if let Some(f) = unsafe { parse_u32_hot(base, &mut p) } {
                        // `},"ie":` = 7 bytes: 0x3A22_6569_222C_7D (little-endian)
                        let w_ie = unsafe { (base.add(p) as *const u64).read_unaligned() }.to_le();
                        if (w_ie & 0x00FF_FFFF_FFFF_FFFF) == 0x003A_2265_6922_2C7D {
                            p += 7;
                            if unsafe { id_ascii.matches(base, p) } {
                                let id = id_ascii.val;
                                p += id_ascii.len;
                                // `}\n` = 2 bytes: 0x0A7D (little-endian)
                                let w_end =
                                    unsafe { (base.add(p) as *const u16).read_unaligned() }.to_le();
                                if w_end == 0x0A7D {
                                    if (f >= id) | (a >= id) || cursor.index() >= cursor.end() {
                                        return Err(());
                                    }
                                    let f_id = unsafe { ExprId::from_raw_unchecked(f + 1) };
                                    let a_id = unsafe { ExprId::from_raw_unchecked(a + 1) };
                                    unsafe { cursor.push_pair(0, f_id, a_id) };
                                    id_ascii.bump();
                                    *pos = p + 2;
                                    return Ok(true);
                                }
                            }
                        }
                    }
                }
            }
        }
        return Ok(false);
    }

    if b2 == b'i' {
        // 9.8%: `{"ie":<id>,"lam":{"binderInfo":...,"body":<b>,"name":<n>,"type":<t>}}\n`
        // `{"ie":` = 6 bytes: 0x3A22_6569_227B (little-endian)
        let w_hdr = unsafe { (ptr as *const u64).read_unaligned() }.to_le();
        if (w_hdr & 0x0000_FFFF_FFFF_FFFF) == 0x0000_3A22_6569_227B {
            let mut p = start + 6;
            if unsafe { id_ascii.matches(base, p) } {
                let id = id_ascii.val;
                p += id_ascii.len;
                if unsafe {
                    eq_u64_ptr(base.add(p), b",\"lam\":{")
                        && eq_u64_ptr(base.add(p + 8), b"\"binderI")
                        && (base.add(p + 16) as *const u64).read_unaligned().to_le()
                            & 0x0000_00FF_FFFF_FFFF
                            == 0x0000_003A_226F_666E
                } {
                    p += 21;
                    if unsafe { skip_binder_info_hot(base, &mut p) }
                        && unsafe { eq_u64_ptr(base.add(p), b",\"body\":") }
                    {
                        p += 8;
                        if let Some(body) = unsafe { parse_u32_hot(base, &mut p) }
                            && unsafe { eq_u64_ptr(base.add(p), b",\"name\":") }
                        {
                            p += 8;
                            if unsafe { skip_u32_hot(base, &mut p) }
                                && unsafe { eq_u64_ptr(base.add(p), b",\"type\":") }
                            {
                                p += 8;
                                if let Some(ty) = unsafe { parse_u32_hot(base, &mut p) } {
                                    let w_end =
                                        unsafe { (base.add(p) as *const u32).read_unaligned() }
                                            .to_le();
                                    if (w_end & 0x00FF_FFFF) == 0x000A_7D7D {
                                        if (ty >= id)
                                            | (body >= id)
                                            || cursor.index() >= cursor.end()
                                        {
                                            return Err(());
                                        }
                                        let t_id = unsafe { ExprId::from_raw_unchecked(ty + 1) };
                                        let b_id = unsafe { ExprId::from_raw_unchecked(body + 1) };
                                        unsafe { cursor.push_pair(1, t_id, b_id) };
                                        id_ascii.bump();
                                        *pos = p + 3;
                                        return Ok(true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return Ok(false);
    }

    if b2 == b'f' {
        // 8.2%: `{"forallE":{"binderInfo":...,"body":<b>,"name":<n>,"type":<t>},"ie":<id>}\n`
        if unsafe {
            eq_u64_ptr(ptr, b"{\"forall")
                && eq_u64_ptr(ptr.add(8), b"E\":{\"bin")
                && eq_u64_ptr(ptr.add(16), b"derInfo\"")
                && *ptr.add(24) == b':'
        } {
            let mut p = start + 25;
            if unsafe { skip_binder_info_hot(base, &mut p) }
                && unsafe { eq_u64_ptr(base.add(p), b",\"body\":") }
            {
                p += 8;
                if let Some(body) = unsafe { parse_u32_hot(base, &mut p) }
                    && unsafe { eq_u64_ptr(base.add(p), b",\"name\":") }
                {
                    p += 8;
                    if unsafe { skip_u32_hot(base, &mut p) }
                        && unsafe { eq_u64_ptr(base.add(p), b",\"type\":") }
                    {
                        p += 8;
                        if let Some(ty) = unsafe { parse_u32_hot(base, &mut p) } {
                            let w_ie =
                                unsafe { (base.add(p) as *const u64).read_unaligned() }.to_le();
                            if (w_ie & 0x00FF_FFFF_FFFF_FFFF) == 0x003A_2265_6922_2C7D {
                                p += 7;
                                if unsafe { id_ascii.matches(base, p) } {
                                    let id = id_ascii.val;
                                    p += id_ascii.len;
                                    let w_end =
                                        unsafe { (base.add(p) as *const u16).read_unaligned() }
                                            .to_le();
                                    if w_end == 0x0A7D {
                                        if (ty >= id)
                                            | (body >= id)
                                            || cursor.index() >= cursor.end()
                                        {
                                            return Err(());
                                        }
                                        let t_id = unsafe { ExprId::from_raw_unchecked(ty + 1) };
                                        let b_id = unsafe { ExprId::from_raw_unchecked(body + 1) };
                                        unsafe { cursor.push_pair(2, t_id, b_id) };
                                        id_ascii.bump();
                                        *pos = p + 2;
                                        return Ok(true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return Ok(false);
    }

    Ok(false)
}

/// Bounds-checked variant for the last < 128 bytes of a chunk.
#[inline(always)]
fn try_parse_pure_expr(
    buf: &[u8],
    pos: &mut usize,
    end: usize,
    cursor: &mut ArenaSeqCursor,
) -> std::result::Result<bool, ()> {
    let start = *pos;
    let rem = end - start;
    if rem < 28 || unsafe { *buf.get_unchecked(start) } != b'{' {
        return Ok(false);
    }
    let slice = &buf[start..end];
    let b2 = unsafe { *slice.get_unchecked(2) };

    if b2 == b'a' {
        // 70.2%: `{"app":{"arg":<a:u32>,"fn":<f:u32>},"ie":<id:u32>}\n`
        if eq_u64_le(slice, 0, b"{\"app\":{") && eq_u64_le(slice, 6, b":{\"arg\":") {
            let mut p = 14;
            if let Some(a) = parse_u32_delim(slice, &mut p)
                && p + 16 <= slice.len()
                && eq_u32_le(slice, p, b",\"fn")
                && unsafe {
                    *slice.get_unchecked(p + 4) == b'"' && *slice.get_unchecked(p + 5) == b':'
                }
            {
                p += 6;
                if let Some(f) = parse_u32_delim(slice, &mut p)
                    && p + 10 <= slice.len()
                    && eq_u32_le(slice, p, b"},\"i")
                    && unsafe {
                        *slice.get_unchecked(p + 4) == b'e'
                            && *slice.get_unchecked(p + 5) == b'"'
                            && *slice.get_unchecked(p + 6) == b':'
                    }
                {
                    p += 7;
                    if let Some(id) = parse_u32_delim(slice, &mut p)
                        && p + 2 <= slice.len()
                        && unsafe {
                            *slice.get_unchecked(p) == b'}' && *slice.get_unchecked(p + 1) == b'\n'
                        }
                    {
                        if f >= id || a >= id {
                            return Err(());
                        }
                        let f_id = ExprId::from_raw(f + 1).ok_or(())?;
                        let a_id = ExprId::from_raw(a + 1).ok_or(())?;
                        push_pair_direct!(cursor, id, 0, f_id, a_id);
                        *pos = start + p + 2;
                        return Ok(true);
                    }
                }
            }
        }
        return Ok(false);
    }

    if b2 == b'i' {
        // 9.8%: `{"ie":<id>,"lam":{"binderInfo":...,"body":<b>,"name":<n>,"type":<t>}}\n`
        if unsafe { *slice.get_unchecked(3) } == b'e'
            && eq_u32_le(slice, 0, b"{\"ie")
            && unsafe { *slice.get_unchecked(4) == b'"' && *slice.get_unchecked(5) == b':' }
        {
            let mut p = 6;
            if let Some(id) = parse_u32_delim(slice, &mut p)
                && p + 24 <= slice.len()
                && eq_u64_le(slice, p, b",\"lam\":{")
                && eq_u64_le(slice, p + 8, b"\"binderI")
                && &slice[p + 16..p + 21] == b"nfo\":"
            {
                p += 21;
                if skip_binder_info(slice, &mut p)
                    && p + 16 <= slice.len()
                    && eq_u64_le(slice, p, b",\"body\":")
                {
                    p += 8;
                    if let Some(body) = parse_u32_delim(slice, &mut p)
                        && p + 16 <= slice.len()
                        && eq_u64_le(slice, p, b",\"name\":")
                    {
                        p += 8;
                        if skip_u32_delim(slice, &mut p)
                            && p + 12 <= slice.len()
                            && eq_u64_le(slice, p, b",\"type\":")
                        {
                            p += 8;
                            if let Some(ty) = parse_u32_delim(slice, &mut p)
                                && p + 3 <= slice.len()
                                && &slice[p..p + 3] == b"}}\n"
                            {
                                if ty >= id || body >= id {
                                    return Err(());
                                }
                                let t_id = ExprId::from_raw(ty + 1).ok_or(())?;
                                let b_id = ExprId::from_raw(body + 1).ok_or(())?;
                                push_pair_direct!(cursor, id, 1, t_id, b_id);
                                *pos = start + p + 3;
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
        return Ok(false);
    }

    if b2 == b'f' {
        // 8.2%: `{"forallE":{"binderInfo":...,"body":<b>,"name":<n>,"type":<t>},"ie":<id>}\n`
        if rem >= 40
            && eq_u64_le(slice, 0, b"{\"forall")
            && eq_u64_le(slice, 8, b"E\":{\"bin")
            && eq_u64_le(slice, 16, b"derInfo\"")
            && unsafe { *slice.get_unchecked(24) == b':' }
        {
            let mut p = 25;
            if skip_binder_info(slice, &mut p)
                && p + 16 <= slice.len()
                && eq_u64_le(slice, p, b",\"body\":")
            {
                p += 8;
                if let Some(body) = parse_u32_delim(slice, &mut p)
                    && p + 16 <= slice.len()
                    && eq_u64_le(slice, p, b",\"name\":")
                {
                    p += 8;
                    if skip_u32_delim(slice, &mut p)
                        && p + 16 <= slice.len()
                        && eq_u64_le(slice, p, b",\"type\":")
                    {
                        p += 8;
                        if let Some(ty) = parse_u32_delim(slice, &mut p)
                            && p + 10 <= slice.len()
                            && eq_u32_le(slice, p, b"},\"i")
                            && unsafe {
                                *slice.get_unchecked(p + 4) == b'e'
                                    && *slice.get_unchecked(p + 5) == b'"'
                                    && *slice.get_unchecked(p + 6) == b':'
                            }
                        {
                            p += 7;
                            if let Some(id) = parse_u32_delim(slice, &mut p)
                                && p + 2 <= slice.len()
                                && unsafe {
                                    *slice.get_unchecked(p) == b'}'
                                        && *slice.get_unchecked(p + 1) == b'\n'
                                }
                            {
                                if ty >= id || body >= id {
                                    return Err(());
                                }
                                let t_id = ExprId::from_raw(ty + 1).ok_or(())?;
                                let b_id = ExprId::from_raw(body + 1).ok_or(())?;
                                push_pair_direct!(cursor, id, 2, t_id, b_id);
                                *pos = start + p + 2;
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
        return Ok(false);
    }

    Ok(false)
}

/// A name record, `{"in":<id>,"str":{"pre":<p>,"str":"<text>"}}` or
/// `{"in":<id>,"num":{"i":<n>,"pre":<p>}}`, on a line of its own. `Ok(false)`
/// leaves every other shape, and text that is escaped, not ASCII or of 64 bytes
/// and more, to [`parse_non_pure_streaming`]. Caller guarantees 128 readable
/// bytes from `*pos`.
#[inline(always)]
#[cfg_attr(target_arch = "x86_64", allow(unused_unsafe))]
unsafe fn try_parse_name_hot(
    base: *const u8,
    pos: &mut usize,
    raw_names: &RawNameSlab,
    worker_id: u32,
    name_bytes: &mut Vec<u8>,
    out: &mut ChunkScanResult,
) -> std::result::Result<bool, ()> {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: the text starts at most 48 bytes after `*pos`, as a number takes
    // at most 10, and at most 64 of it are read: all within the 128 bytes.
    unsafe {
        use std::arch::x86_64::*;
        const LOW6: u64 = 0x0000_FFFF_FFFF_FFFF;
        let read = |p: usize| (base.add(p) as *const u64).read_unaligned();
        let start = *pos;
        if read(start) & LOW6 != u64::from_ne_bytes(*b"{\"in\":\0\0") {
            return Ok(false);
        }
        let mut p = start + 6;
        let Some(id) = parse_u32_hot(base, &mut p) else { return Ok(false) };
        let kind = read(p);
        if kind == u64::from_ne_bytes(*b",\"str\":{") {
            if read(p + 6) != u64::from_ne_bytes(*b":{\"pre\":") {
                return Ok(false);
            }
            p += 14;
            let Some(pre) = parse_u32_hot(base, &mut p) else { return Ok(false) };
            if read(p) != u64::from_ne_bytes(*b",\"str\":\"") {
                return Ok(false);
            }
            p += 8;
            name_bytes.reserve(64);
            let off = name_bytes.len();
            let to = name_bytes.as_mut_ptr().add(off);
            let mut len = 0usize;
            loop {
                let text = _mm_loadu_si128(base.add(p + len) as *const __m128i);
                _mm_storeu_si128(to.add(len) as *mut __m128i, text);
                // Signed: bytes from 0x80 are below a space too.
                let special = _mm_or_si128(
                    _mm_cmplt_epi8(text, _mm_set1_epi8(0x20)),
                    _mm_or_si128(
                        _mm_cmpeq_epi8(text, _mm_set1_epi8(b'"' as i8)),
                        _mm_cmpeq_epi8(text, _mm_set1_epi8(b'\\' as i8)),
                    ),
                );
                let special = _mm_movemask_epi8(special) as u32;
                if special != 0 {
                    len += special.trailing_zeros() as usize;
                    break;
                }
                len += 16;
                if len == 64 {
                    return Ok(false);
                }
            }
            p += len;
            if (base.add(p) as *const u32).read_unaligned() != u32::from_ne_bytes(*b"\"}}\n") {
                return Ok(false);
            }
            let start = u32::try_from(off).map_err(|_| ())?;
            push_in_direct!(raw_names, out, id, pre, start, len as u32, worker_id);
            // Reserved and written above.
            name_bytes.set_len(off + len);
            *pos = p + 4;
            return Ok(true);
        }
        if kind == u64::from_ne_bytes(*b",\"num\":{")
            && (base.add(p + 8) as *const u32).read_unaligned() == u32::from_ne_bytes(*b"\"i\":")
        {
            p += 12;
            let Some(num) = parse_u32_hot(base, &mut p) else { return Ok(false) };
            if read(p) & 0x00FF_FFFF_FFFF_FFFF != u64::from_ne_bytes(*b",\"pre\":\0") {
                return Ok(false);
            }
            p += 7;
            let Some(pre) = parse_u32_hot(base, &mut p) else { return Ok(false) };
            if (base.add(p) as *const u32).read_unaligned() & 0x00FF_FFFF
                != u32::from_ne_bytes(*b"}}\n\0")
            {
                return Ok(false);
            }
            push_in_direct!(raw_names, out, id, pre, num, u32::MAX, 0);
            *pos = p + 3;
            return Ok(true);
        }
        Ok(false)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        let _ = (base, pos, raw_names, worker_id, name_bytes, out);
        Ok(false)
    }
}

/// A constant, `{"const":{"name":<n>,"us":[<u>,...]},"ie":<id>}` with at most
/// four levels, on a line of its own; as [`try_parse_name_hot`].
#[inline(always)]
unsafe fn try_parse_const_hot<const WIDE: bool>(
    base: *const u8,
    pos: &mut usize,
    cursor: &mut ArenaSeqCursor,
    id_ascii: &IdAscii<WIDE>,
    out: &mut ChunkScanResult,
) -> std::result::Result<bool, ()> {
    debug_assert_eq!(id_ascii.val as usize, cursor.index());
    let read = |p: usize| unsafe { (base.add(p) as *const u64).read_unaligned() };
    let start = *pos;
    if read(start) != u64::from_ne_bytes(*b"{\"const\"")
        || read(start + 8) != u64::from_ne_bytes(*b":{\"name\"")
        || unsafe { *base.add(start + 16) } != b':'
    {
        return Ok(false);
    }
    // From here on at most 5 numbers of 10 bytes and 27 other bytes are
    // passed before the last read of 8.
    let mut p = start + 17;
    let Some(name) = (unsafe { parse_u32_hot(base, &mut p) }) else { return Ok(false) };
    if read(p) & 0x00FF_FFFF_FFFF_FFFF != u64::from_ne_bytes(*b",\"us\":[\0") {
        return Ok(false);
    }
    p += 7;
    let us_start = out.us_pool.len();
    let mut us = [0u32; 4];
    let mut count = 0;
    if unsafe { *base.add(p) } != b']' {
        loop {
            if count == us.len() {
                return Ok(false);
            }
            let Some(u) = (unsafe { parse_u32_hot(base, &mut p) }) else { return Ok(false) };
            us[count] = u;
            count += 1;
            match unsafe { *base.add(p) } {
                b',' => p += 1,
                b']' => break,
                _ => return Ok(false),
            }
        }
    }
    if read(p) != u64::from_ne_bytes(*b"]},\"ie\":") {
        return Ok(false);
    }
    p += 8;
    if !unsafe { id_ascii.matches(base, p) } {
        return Ok(false);
    }
    p += id_ascii.len;
    if unsafe { (base.add(p) as *const u16).read_unaligned() } != u16::from_ne_bytes(*b"}\n") {
        return Ok(false);
    }
    let id = id_ascii.val;
    let us_off = u32::try_from(us_start).map_err(|_| ())?;
    push_pending_direct!(cursor, id, out);
    out.us_pool.extend_from_slice(&us);
    out.us_pool.truncate(us_start + count);
    out.patches.push(NodePatch {
        ie: id,
        kind: PatchKind::Const {
            name,
            us_off,
            us_len: count as u16,
            in_lim: out.in_cursor,
            il_lim: if out.first_il.is_some() { out.last_il + 1 } else { 0 },
        },
    });
    *pos = p + 2;
    Ok(true)
}

/// Out-of-line warm handler for the remaining ~11.8% lines (`in`, `const`,
/// `thm`, `def`, `proj`, `sort`, `letE`, and general fallback). Marked
/// `#[inline(never)]` so its state never causes register spills in the 88.2%
/// pure-expression hot loop.
#[inline(never)]
fn parse_non_pure_streaming(
    buf: &[u8],
    pos: &mut usize,
    end: usize,
    line_off: usize,
    u64_pool: &mut Vec<u64>,
    cursor: &mut ArenaSeqCursor,
    raw_names: &RawNameSlab,
    worker_id: u32,
    name_bytes: &mut Vec<u8>,
    out: &mut ChunkScanResult,
) -> std::result::Result<(), ()> {
    let start = *pos;
    let rem = end - start;
    if rem >= 16 && unsafe { *buf.get_unchecked(start) } == b'{' {
        let slice = &buf[start..end];
        let b2 = unsafe { *slice.get_unchecked(2) };
        match b2 {
            b'i' => {
                let b3 = unsafe { *slice.get_unchecked(3) };
                if b3 == b'n'
                    && eq_u32_le(slice, 0, b"{\"in")
                    && unsafe { *slice.get_unchecked(4) == b'"' && *slice.get_unchecked(5) == b':' }
                {
                    let mut p = 6;
                    if let Some(id) = parse_u32_delim(slice, &mut p)
                        && p + 16 < slice.len()
                    {
                        if eq_u64_le(slice, p, b",\"str\":{")
                            && &slice[p + 8..p + 14] == b"\"pre\":"
                        {
                            p += 14;
                            if let Some(pre) = parse_u32_delim(slice, &mut p)
                                && p + 10 <= slice.len()
                                && eq_u64_le(slice, p, b",\"str\":\"")
                            {
                                let s_start = p + 8;
                                if let Some(s_len) = find_short_json_str_end(&slice[s_start..])
                                    && slice[s_start + s_len] == b'"'
                                    && s_start + s_len + 4 <= slice.len()
                                    && &slice[s_start + s_len + 1..s_start + s_len + 4] == b"}}\n"
                                {
                                    let s_bytes = &slice[s_start..s_start + s_len];
                                    if !s_bytes.is_ascii() && std::str::from_utf8(s_bytes).is_err()
                                    {
                                        return Err(());
                                    }
                                    let off = u32::try_from(name_bytes.len()).map_err(|_| ())?;
                                    let slen = u32::try_from(s_len).map_err(|_| ())?;
                                    if slen == u32::MAX {
                                        return Err(());
                                    }
                                    name_bytes.extend_from_slice(s_bytes);
                                    push_in_direct!(raw_names, out, id, pre, off, slen, worker_id);
                                    *pos = start + s_start + s_len + 4;
                                    return Ok(());
                                }
                            }
                        } else if eat_lit(slice, &mut p, b",\"num\":{\"i\":") {
                            if let Some(num) = parse_u32_delim(slice, &mut p)
                                && eat_lit(slice, &mut p, b",\"pre\":")
                                && let Some(pre) = parse_u32_delim(slice, &mut p)
                                && p + 3 <= slice.len()
                                && &slice[p..p + 3] == b"}}\n"
                            {
                                push_in_direct!(raw_names, out, id, pre, num, u32::MAX, 0);
                                *pos = start + p + 3;
                                return Ok(());
                            }
                        }
                    }
                } else if b3 == b'e'
                    && eq_u32_le(slice, 0, b"{\"ie")
                    && unsafe { *slice.get_unchecked(4) == b'"' && *slice.get_unchecked(5) == b':' }
                {
                    let mut p = 6;
                    if let Some(id) = parse_u32_delim(slice, &mut p)
                        && p + 4 < slice.len()
                        && unsafe {
                            *slice.get_unchecked(p) == b',' && *slice.get_unchecked(p + 1) == b'"'
                        }
                    {
                        match unsafe { *slice.get_unchecked(p + 2) } {
                            b'p' if eat_lit(slice, &mut p, b",\"proj\":{\"idx\":") => {
                                if let Some(idx) = parse_u32_delim(slice, &mut p)
                                    && eat_lit(slice, &mut p, b",\"struct\":")
                                    && let Some(st) = parse_u32_delim(slice, &mut p)
                                    && eat_lit(slice, &mut p, b",\"typeName\":")
                                    && let Some(tn) = parse_u32_delim(slice, &mut p)
                                    && p + 3 <= slice.len()
                                    && &slice[p..p + 3] == b"}}\n"
                                {
                                    if st >= id {
                                        return Err(());
                                    }
                                    let in_lim = out.in_cursor;
                                    push_pending_direct!(cursor, id, out);
                                    out.patches.push(NodePatch {
                                        ie: id,
                                        kind: PatchKind::Proj {
                                            type_name: tn,
                                            idx,
                                            st,
                                            in_lim,
                                        },
                                    });
                                    *pos = start + p + 3;
                                    return Ok(());
                                }
                            }
                            b'l' if eat_lit(slice, &mut p, b",\"letE\":{\"body\":") => {
                                if let Some(body) = parse_u32_delim(slice, &mut p)
                                    && eat_lit(slice, &mut p, b",\"name\":")
                                    && skip_u32_delim(slice, &mut p)
                                    && eat_lit(slice, &mut p, b",\"nondep\":")
                                    && (eat_lit(slice, &mut p, b"false")
                                        || eat_lit(slice, &mut p, b"true"))
                                    && eat_lit(slice, &mut p, b",\"type\":")
                                    && let Some(ty) = parse_u32_delim(slice, &mut p)
                                    && eat_lit(slice, &mut p, b",\"value\":")
                                    && let Some(val) = parse_u32_delim(slice, &mut p)
                                    && p + 3 <= slice.len()
                                    && &slice[p..p + 3] == b"}}\n"
                                {
                                    if ty >= id || val >= id || body >= id {
                                        return Err(());
                                    }
                                    let t_id = ExprId::from_raw(ty + 1).ok_or(())?;
                                    let v_id = ExprId::from_raw(val + 1).ok_or(())?;
                                    let b_id = ExprId::from_raw(body + 1).ok_or(())?;
                                    push_ie_direct!(cursor, id, Node::Let(t_id, v_id, b_id));
                                    *pos = start + p + 3;
                                    return Ok(());
                                }
                            }
                            b's' if eat_lit(slice, &mut p, b",\"sort\":") => {
                                if let Some(lvl) = parse_u32_delim(slice, &mut p)
                                    && p + 2 <= slice.len()
                                    && &slice[p..p + 2] == b"}\n"
                                {
                                    let il_lim = if out.first_il.is_some() {
                                        out.last_il + 1
                                    } else {
                                        0
                                    };
                                    push_pending_direct!(cursor, id, out);
                                    out.patches.push(NodePatch {
                                        ie: id,
                                        kind: PatchKind::Sort { lvl, il_lim },
                                    });
                                    *pos = start + p + 2;
                                    return Ok(());
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            b'c' if slice.starts_with(b"{\"const\":{\"name\":") => {
                let mut p = 17;
                if let Some(name) = parse_u32_delim(slice, &mut p)
                    && eat_lit(slice, &mut p, b",\"us\":[")
                {
                    let us_start = out.us_pool.len();
                    let mut ok_us = true;
                    if !eat_lit(slice, &mut p, b"]") {
                        loop {
                            if let Some(u) = parse_u32_delim(slice, &mut p) {
                                out.us_pool.push(u);
                            } else {
                                ok_us = false;
                                break;
                            }
                            if eat_lit(slice, &mut p, b",") {
                                continue;
                            }
                            if !eat_lit(slice, &mut p, b"]") {
                                ok_us = false;
                            }
                            break;
                        }
                    }
                    if ok_us
                        && eat_lit(slice, &mut p, b"},\"ie\":")
                        && let Some(id) = parse_u32_delim(slice, &mut p)
                        && p + 2 <= slice.len()
                        && unsafe {
                            *slice.get_unchecked(p) == b'}' && *slice.get_unchecked(p + 1) == b'\n'
                        }
                    {
                        let us_len = out.us_pool.len() - us_start;
                        let us_off = u32::try_from(us_start).map_err(|_| ())?;
                        let us_len16 = u16::try_from(us_len).map_err(|_| ())?;
                        let in_lim = out.in_cursor;
                        let il_lim = if out.first_il.is_some() {
                            out.last_il + 1
                        } else {
                            0
                        };
                        push_pending_direct!(cursor, id, out);
                        out.patches.push(NodePatch {
                            ie: id,
                            kind: PatchKind::Const {
                                name,
                                us_off,
                                us_len: us_len16,
                                in_lim,
                                il_lim,
                            },
                        });
                        *pos = start + p + 2;
                        return Ok(());
                    }
                    out.us_pool.truncate(us_start);
                }
            }
            b't' if slice.starts_with(b"{\"thm\":{\"all\":") => {
                let mut p = 14;
                let lp_start = out.decl_lp_pool.len();
                if skip_u32_array(slice, &mut p)
                    && eat_lit(slice, &mut p, b",\"levelParams\":")
                    && parse_u32_array_into(slice, &mut p, &mut out.decl_lp_pool)
                    && eat_lit(slice, &mut p, b",\"name\":")
                    && let Some(name) = parse_u32_delim(slice, &mut p)
                    && eat_lit(slice, &mut p, b",\"type\":")
                    && let Some(ty) = parse_u32_delim(slice, &mut p)
                    && eat_lit(slice, &mut p, b",\"value\":")
                    && let Some(val) = parse_u32_delim(slice, &mut p)
                    && p + 3 <= slice.len()
                    && &slice[p..p + 3] == b"}}\n"
                {
                    let lp_len = out.decl_lp_pool.len() - lp_start;
                    if let (Ok(lp_off), Ok(lp_len16)) =
                        (u32::try_from(lp_start), u16::try_from(lp_len))
                    {
                        out.decls.push(ChunkDecl {
                            line_off,
                            byte_start: out.line_start,
                            ie_lim: cursor.index() as u32,
                            in_lim: out.in_cursor,
                            payload: DeclPayload::Fast(ScannedDecl::Thm {
                                name,
                                ty,
                                val,
                                lp_off,
                                lp_len: lp_len16,
                            }),
                        });
                        *pos = start + p + 3;
                        return Ok(());
                    }
                }
                out.decl_lp_pool.truncate(lp_start);
            }
            b'd' if slice.starts_with(b"{\"def\":{\"all\":") => {
                let mut p = 14;
                let lp_start = out.decl_lp_pool.len();
                if skip_u32_array(slice, &mut p) && eat_lit(slice, &mut p, b",\"hints\":") {
                    const ABBREV_H30: u32 = 0x3FFF_FFFF;
                    let height_opt = if eat_lit(slice, &mut p, b"\"abbrev\"") {
                        Some(ABBREV_H30)
                    } else if eat_lit(slice, &mut p, b"\"opaque\"") {
                        Some(0u32)
                    } else if eat_lit(slice, &mut p, b"{\"regular\":") {
                        let h = parse_u32_delim(slice, &mut p);
                        if h.is_some_and(|v| v < ABBREV_H30) && eat_lit(slice, &mut p, b"}") {
                            h
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(h30) = height_opt
                        && eat_lit(slice, &mut p, b",\"levelParams\":")
                        && parse_u32_array_into(slice, &mut p, &mut out.decl_lp_pool)
                        && eat_lit(slice, &mut p, b",\"name\":")
                        && let Some(name) = parse_u32_delim(slice, &mut p)
                        && eat_lit(slice, &mut p, b",\"safety\":")
                    {
                        let safety_opt = if eat_lit(slice, &mut p, b"\"safe\"") {
                            Some(0u32)
                        } else if eat_lit(slice, &mut p, b"\"unsafe\"") {
                            Some(1u32)
                        } else if eat_lit(slice, &mut p, b"\"partial\"") {
                            Some(2u32)
                        } else {
                            None
                        };
                        if let Some(safety) = safety_opt
                            && eat_lit(slice, &mut p, b",\"type\":")
                            && let Some(ty) = parse_u32_delim(slice, &mut p)
                            && eat_lit(slice, &mut p, b",\"value\":")
                            && let Some(val) = parse_u32_delim(slice, &mut p)
                            && p + 3 <= slice.len()
                            && &slice[p..p + 3] == b"}}\n"
                        {
                            let lp_len = out.decl_lp_pool.len() - lp_start;
                            if lp_start < (1 << 20) && lp_len < (1 << 12) {
                                let lp_meta = (lp_start as u32) | ((lp_len as u32) << 20);
                                let height_meta = h30 | (safety << 30);
                                out.decls.push(ChunkDecl {
                                    line_off,
                                    byte_start: out.line_start,
                                    ie_lim: cursor.index() as u32,
                                    in_lim: out.in_cursor,
                                    payload: DeclPayload::Fast(ScannedDecl::Def {
                                        name,
                                        ty,
                                        val,
                                        lp_meta,
                                        height_meta,
                                    }),
                                });
                                *pos = start + p + 3;
                                return Ok(());
                            }
                        }
                    }
                }
                out.decl_lp_pool.truncate(lp_start);
            }
            _ => {}
        }
    }

    let rel = simd::find_newline(&buf[start..end]).unwrap();
    parse_line_fallback(
        &buf[start..start + rel],
        line_off,
        u64_pool,
        cursor,
        raw_names,
        worker_id,
        name_bytes,
        out,
    )?;
    *pos = start + rel + 1;
    Ok(())
}

fn parse_line_fallback(
    line: &[u8],
    line_off: usize,
    u64_pool: &mut Vec<u64>,
    cursor: &mut ArenaSeqCursor,
    raw_names: &RawNameSlab,
    worker_id: u32,
    name_bytes: &mut Vec<u8>,
    out: &mut ChunkScanResult,
) -> std::result::Result<(), ()> {
    let len = line.len();
    if len == 0 {
        return Ok(());
    }
    let line = if line[len - 1] == b'\r' {
        &line[..len - 1]
    } else {
        line
    };
    if line.is_empty() || line.iter().all(u8::is_ascii_whitespace) {
        return Ok(());
    }
    let cur_in_lim = out.in_cursor;
    let cur_il_lim = if out.first_il.is_some() {
        out.last_il + 1
    } else {
        0
    };
    let cur_ie_lim = cursor.index() as u32;

    if line.starts_with(b"{\"inductive\":") {
        let val: Value = json::from_slice(line).map_err(|_| ())?;
        let obj = val.as_object().ok_or(())?;
        if obj.len() != 1 {
            return Err(());
        }
        let data = obj.get("inductive").ok_or(())?;
        let payload = if let Some(raw) = try_extract_raw_simple_inductive(data) {
            DeclPayload::SimpleInd(Box::new(raw))
        } else {
            DeclPayload::Inductive(Box::new(data.clone()))
        };
        out.decls.push(ChunkDecl {
            line_off,
            byte_start: out.line_start,
            ie_lim: cur_ie_lim,
            in_lim: cur_in_lim,
            payload,
        });
        return Ok(());
    }

    u64_pool.clear();
    let Some(scanned) = scan_into(line, u64_pool) else {
        let val: Value = json::from_slice(line).map_err(|_| malformed())?;
        let obj = val.as_object().ok_or(())?;
        if let Some(id_v) = obj.get("ie")
            && obj.len() == 2
            && let Some(s_v) = obj.get("strVal")
        {
            let id = u32::try_from(id_v.as_u64().ok_or(())?).map_err(|_| ())?;
            let s = s_v.as_str().ok_or_else(malformed)?;
            let dst_off = u32::try_from(out.str_bytes.len()).map_err(|_| ())?;
            let slen = u32::try_from(s.len()).map_err(|_| ())?;
            out.str_bytes.extend_from_slice(s.as_bytes());
            push_pending_direct!(cursor, id, out);
            out.patches.push(NodePatch {
                ie: id,
                kind: PatchKind::Str {
                    off: dst_off,
                    len: slen,
                },
            });
            return Ok(());
        }
        if let Some(id_v) = obj.get("ie")
            && obj.len() == 2
            && let Some(b_v) = obj.get("byteArrayVal")
        {
            let id = u32::try_from(id_v.as_u64().ok_or(())?).map_err(|_| ())?;
            let s = b_v.as_str().ok_or_else(malformed)?;
            let dst_off = u32::try_from(out.str_bytes.len()).map_err(|_| ())?;
            let slen = u32::try_from(s.len()).map_err(|_| ())?;
            out.str_bytes.extend_from_slice(s.as_bytes());
            push_pending_direct!(cursor, id, out);
            out.patches.push(NodePatch {
                ie: id,
                kind: PatchKind::ByteArray {
                    off: dst_off,
                    len: slen,
                },
            });
            return Ok(());
        }
        if let Some(id_v) = obj.get("in")
            && obj.len() == 2
            && let Some(str_obj) = obj.get("str")
        {
            let id = u32::try_from(id_v.as_u64().ok_or(())?).map_err(|_| ())?;
            let pre = u32::try_from(str_obj["pre"].as_u64().ok_or(())?).map_err(|_| ())?;
            let s = str_obj["str"].as_str().ok_or(())?;
            let dst_off = u32::try_from(name_bytes.len()).map_err(|_| ())?;
            let slen = u32::try_from(s.len()).map_err(|_| ())?;
            if slen == u32::MAX {
                return Err(());
            }
            name_bytes.extend_from_slice(s.as_bytes());
            push_in_direct!(raw_names, out, id, pre, dst_off, slen, worker_id);
            return Ok(());
        }
        return Err(());
    };

    match scanned {
        Scanned::Name(id, pre, part) => match part {
            Part::Str(off, slen) => {
                if slen == u32::MAX {
                    return Err(());
                }
                let dst_off = u32::try_from(name_bytes.len()).map_err(|_| ())?;
                name_bytes.extend_from_slice(&line[off as usize..off as usize + slen as usize]);
                push_in_direct!(raw_names, out, id, pre, dst_off, slen, worker_id);
            }
            Part::Num(i) => {
                push_in_direct!(raw_names, out, id, pre, i, u32::MAX, 0);
            }
        },
        Scanned::Level(id, lvl) => {
            if id == 0 {
                return Err(());
            }
            match lvl {
                ScannedLevel::Succ(a) => {
                    if a >= id {
                        return Err(());
                    }
                }
                ScannedLevel::Max(a, b) | ScannedLevel::Imax(a, b) => {
                    if a >= id || b >= id {
                        return Err(());
                    }
                }
                ScannedLevel::Param(_) => {}
            }
            if out.first_il.is_none() {
                out.first_il = Some(id);
            } else if id != out.last_il + 1 {
                return Err(());
            }
            out.last_il = id;
            out.levels.push(ChunkLevel {
                id,
                kind: lvl,
                in_lim: cur_in_lim,
            });
        }
        Scanned::Expr(id, expr) => match expr {
            ScannedExpr::App(f, a) => {
                if f >= id || a >= id {
                    return Err(());
                }
                push_ie_direct!(
                    cursor,
                    id,
                    Node::App(
                        ExprId::from_raw(f + 1).ok_or(())?,
                        ExprId::from_raw(a + 1).ok_or(())?,
                    )
                );
            }
            ScannedExpr::Lam(t, b) => {
                if t >= id || b >= id {
                    return Err(());
                }
                push_ie_direct!(
                    cursor,
                    id,
                    Node::Lam(
                        ExprId::from_raw(t + 1).ok_or(())?,
                        ExprId::from_raw(b + 1).ok_or(())?,
                    )
                );
            }
            ScannedExpr::Pi(t, b) => {
                if t >= id || b >= id {
                    return Err(());
                }
                push_ie_direct!(
                    cursor,
                    id,
                    Node::Pi(
                        ExprId::from_raw(t + 1).ok_or(())?,
                        ExprId::from_raw(b + 1).ok_or(())?,
                    )
                );
            }
            ScannedExpr::Let(t, v, b) => {
                if t >= id || v >= id || b >= id {
                    return Err(());
                }
                push_ie_direct!(
                    cursor,
                    id,
                    Node::Let(
                        ExprId::from_raw(t + 1).ok_or(())?,
                        ExprId::from_raw(v + 1).ok_or(())?,
                        ExprId::from_raw(b + 1).ok_or(())?,
                    )
                );
            }
            ScannedExpr::Bvar(n) => {
                push_ie_direct!(cursor, id, Node::Bvar(n as usize));
            }
            ScannedExpr::Sort(lvl) => {
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::Sort {
                        lvl,
                        il_lim: cur_il_lim,
                    },
                });
            }
            ScannedExpr::Const(name, off, ulen) => {
                let us_start = out.us_pool.len();
                for &u in &u64_pool[off as usize..off as usize + ulen as usize] {
                    out.us_pool.push(u32::try_from(u).map_err(|_| ())?);
                }
                let us_off = u32::try_from(us_start).map_err(|_| ())?;
                let us_len = u16::try_from(ulen).map_err(|_| ())?;
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::Const {
                        name,
                        us_off,
                        us_len,
                        in_lim: cur_in_lim,
                        il_lim: cur_il_lim,
                    },
                });
            }
            ScannedExpr::Proj(tn, idx, st) => {
                if st >= id {
                    return Err(());
                }
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::Proj {
                        type_name: tn,
                        idx,
                        st,
                        in_lim: cur_in_lim,
                    },
                });
            }
            ScannedExpr::Nat(off, nlen) => {
                let digits = &line[off as usize..off as usize + nlen as usize];
                if !digits.is_empty() && digits.len() <= 18 {
                    let mut val = 0u64;
                    let mut all_digits = true;
                    for &b in digits {
                        let d = b.wrapping_sub(b'0');
                        if d > 9 {
                            all_digits = false;
                            break;
                        }
                        val = val * 10 + u64::from(d);
                    }
                    if all_digits {
                        push_ie_direct!(cursor, id, Node::Nat(NatLit::from_u64(val)));
                        return Ok(());
                    }
                }
                let dst_off = u32::try_from(out.str_bytes.len()).map_err(|_| ())?;
                out.str_bytes.extend_from_slice(digits);
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::BigNat {
                        off: dst_off,
                        len: nlen,
                    },
                });
            }
            ScannedExpr::Str(off, slen) => {
                let sbytes = &line[off as usize..off as usize + slen as usize];
                let dst_off = u32::try_from(out.str_bytes.len()).map_err(|_| ())?;
                out.str_bytes.extend_from_slice(sbytes);
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::Str {
                        off: dst_off,
                        len: slen,
                    },
                });
            }
            ScannedExpr::ByteArray(off, slen) => {
                let sbytes = &line[off as usize..off as usize + slen as usize];
                let dst_off = u32::try_from(out.str_bytes.len()).map_err(|_| ())?;
                out.str_bytes.extend_from_slice(sbytes);
                push_pending_direct!(cursor, id, out);
                out.patches.push(NodePatch {
                    ie: id,
                    kind: PatchKind::ByteArray {
                        off: dst_off,
                        len: slen,
                    },
                });
            }
        },
        Scanned::Decl(mut decl) => {
            let relocate = |pool: &mut Vec<u32>,
                            src: &[u64],
                            off: u32,
                            dlen: u32|
             -> std::result::Result<u32, ()> {
                let start = pool.len();
                for &v in &src[off as usize..off as usize + dlen as usize] {
                    pool.push(u32::try_from(v).map_err(|_| ())?);
                }
                u32::try_from(start).map_err(|_| ())
            };
            match &mut decl {
                ScannedDecl::Thm { lp_off, lp_len, .. }
                | ScannedDecl::Axiom { lp_off, lp_len, .. }
                | ScannedDecl::Opaque { lp_off, lp_len, .. }
                | ScannedDecl::Quot { lp_off, lp_len, .. } => {
                    *lp_off = relocate(
                        &mut out.decl_lp_pool,
                        u64_pool,
                        *lp_off,
                        u32::from(*lp_len),
                    )?;
                }
                ScannedDecl::Def { lp_meta, .. } => {
                    let old_off = *lp_meta & 0x000F_FFFF;
                    let lp_len = *lp_meta >> 20;
                    let new_off = relocate(&mut out.decl_lp_pool, u64_pool, old_off, lp_len)?;
                    if new_off >= (1 << 20) {
                        return Err(());
                    }
                    *lp_meta = new_off | (lp_len << 20);
                }
            }
            out.decls.push(ChunkDecl {
                line_off,
                byte_start: out.line_start,
                ie_lim: cur_ie_lim,
                in_lim: cur_in_lim,
                payload: DeclPayload::Fast(decl),
            });
        }
    }
    Ok(())
}

/// Bytes of a mapped input kept behind and ahead of the scan.
const WINDOW: usize = 8usize << 20;

/// Which pages of a mapped input were given back.
struct Release {
    on: bool,
    to: usize,
    next: usize,
}

/// Read the lines from `pos` to `hot_end`, or, unless `WIDE`, to the first id
/// that is not less than `WIDE_ID`.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn scan_hot_lines<const WIDE: bool>(
    buf: &[u8],
    base_off: u64,
    pos: &mut usize,
    hot_end: usize,
    safe_end: usize,
    lines: &mut usize,
    release: &mut Release,
    u64_pool: &mut Vec<u64>,
    cursor: &mut ArenaSeqCursor,
    raw_names: &RawNameSlab,
    worker_id: u32,
    name_bytes: &mut Vec<u8>,
    out: &mut ChunkScanResult,
) -> bool {
    let base = buf.as_ptr();
    let mut id_ascii = IdAscii::<WIDE>::new(cursor.index() as u32);
    while *pos < hot_end {
        if release.on && *pos >= release.next {
            crate::reader::loader::madvise_dontneed(
                unsafe { base.add(release.to) },
                *pos - release.to,
            );
            let prefetch_start = *pos + WINDOW;
            if prefetch_start < buf.len() {
                crate::reader::loader::madvise_willneed(
                    unsafe { base.add(prefetch_start) },
                    (buf.len() - prefetch_start).min(WINDOW),
                );
            }
            release.to = *pos;
            release.next = *pos + WINDOW;
        }
        let line_off = *lines;
        *lines += 1;
        match unsafe { try_parse_pure_expr_hot(base, pos, cursor, &mut id_ascii) } {
            Ok(true) => continue,
            Err(()) => return false,
            Ok(false) => {
                match unsafe {
                    try_parse_name_hot(base, pos, raw_names, worker_id, name_bytes, out)
                } {
                    Ok(true) => continue,
                    Err(()) => return false,
                    Ok(false) => {}
                }
                match unsafe { try_parse_const_hot(base, pos, cursor, &id_ascii, out) } {
                    Ok(true) => {
                        id_ascii.bump();
                        continue;
                    }
                    Err(()) => return false,
                    Ok(false) => {}
                }
                out.line_start = base_off + *pos as u64;
                if parse_non_pure_streaming(
                    buf,
                    pos,
                    safe_end,
                    line_off,
                    u64_pool,
                    cursor,
                    raw_names,
                    worker_id,
                    name_bytes,
                    out,
                )
                .is_err()
                {
                    return false;
                }
                if !WIDE && cursor.index() >= WIDE_ID as usize {
                    return true;
                }
                id_ascii.sync(cursor.index());
            }
        }
    }
    true
}

fn scan_slice_direct(
    buf: &[u8],
    base_off: u64,
    u64_pool: &mut Vec<u64>,
    cursor: &mut ArenaSeqCursor,
    raw_names: &RawNameSlab,
    worker_id: u32,
    name_bytes: &mut Vec<u8>,
    out: &mut ChunkScanResult,
    release_mmap: bool,
) -> bool {
    let len = buf.len();
    let mut safe_end = len;
    while safe_end > 0 && buf[safe_end - 1] != b'\n' {
        safe_end -= 1;
    }
    let mut pos = 0usize;
    let mut lines = out.line_count;
    let hot_end = safe_end.saturating_sub(128);
    let base = buf.as_ptr();
    // Keep 8–16 MiB of asynchronous readahead in flight ahead of the scan cursor
    // while dropping resident pages behind it so multi-GB files stream fast on
    // cold cache without accumulating in RSS.
    if release_mmap && buf.len() >= (1usize << 20) {
        crate::reader::loader::madvise_willneed(base, buf.len().min(WINDOW * 2));
    }
    let mut release = Release { on: release_mmap, to: 0, next: WINDOW };
    // Ids of nine digits are read by a loop of their own.
    if !scan_hot_lines::<false>(
        buf, base_off, &mut pos, hot_end, safe_end, &mut lines, &mut release, u64_pool, cursor,
        raw_names, worker_id, name_bytes, out,
    ) || !scan_hot_lines::<true>(
        buf, base_off, &mut pos, hot_end, safe_end, &mut lines, &mut release, u64_pool, cursor,
        raw_names, worker_id, name_bytes, out,
    ) {
        return false;
    }
    while pos < safe_end {
        let line_off = lines;
        lines += 1;
        match try_parse_pure_expr(buf, &mut pos, safe_end, cursor) {
            Ok(true) => continue,
            Err(()) => return false,
            Ok(false) => {
                out.line_start = base_off + pos as u64;
                if parse_non_pure_streaming(
                    buf,
                    &mut pos,
                    safe_end,
                    line_off,
                    u64_pool,
                    cursor,
                    raw_names,
                    worker_id,
                    name_bytes,
                    out,
                )
                .is_err()
                {
                    return false;
                }
            }
        }
    }
    out.line_count = lines;
    if safe_end < len {
        let line_off = out.line_count;
        out.line_count += 1;
        out.line_start = base_off + safe_end as u64;
        if parse_line_fallback(
            &buf[safe_end..len],
            line_off,
            u64_pool,
            cursor,
            raw_names,
            worker_id,
            name_bytes,
            out,
        )
        .is_err()
        {
            return false;
        }
    }
    true
}

/// Scan the chunk `start..end` of an input read past the page cache, a block
/// at a time: the next block is read while this one is scanned.
fn scan_chunk_blocks(
    ahead: &crate::reader::direct::Ahead,
    start: u64,
    end: u64,
    cursor: &mut ArenaSeqCursor,
    raw_names: &RawNameSlab,
    scratch: &mut WorkerScratch,
    out: &mut ChunkScanResult,
) -> bool {
    use crate::reader::direct::{ALIGN, BLOCK, HEAD};
    let mut block_off = start & !(ALIGN as u64 - 1);
    let mut which = 0;
    ahead.ask(which, block_off);
    // Bytes of the first block that belong to the chunk before.
    let mut skip = (start - block_off) as usize;
    // Bytes kept before the block awaited: the start of its first line.
    let mut tail = 0usize;
    // A line longer than `HEAD` is collected in `carry` instead.
    let mut long = false;
    let mut long_off = 0u64;
    scratch.carry.clear();
    loop {
        let Some(got) = ahead.wait() else {
            return false;
        };
        let last = got < BLOCK || block_off + BLOCK as u64 >= end;
        if !last {
            ahead.ask(1 - which, block_off + BLOCK as u64);
        }
        let to = HEAD + got.min((end - block_off).min(BLOCK as u64) as usize);
        let from = HEAD + skip - tail;
        if from > to {
            return false;
        }
        // SAFETY: the reading thread is done with this buffer and writes the
        // other one's block; the bytes before `HEAD` are this thread's own.
        let mut data = unsafe { std::slice::from_raw_parts(ahead.buffer(which).add(from), to - from) };
        let mut data_off = block_off + skip as u64 - tail as u64;
        skip = 0;
        if long {
            let Some(newline) = simd::find_newline(data) else {
                scratch.carry.extend_from_slice(data);
                if last {
                    break;
                }
                which = 1 - which;
                block_off += BLOCK as u64;
                continue;
            };
            scratch.carry.extend_from_slice(&data[..newline]);
            let line_off = out.line_count;
            out.line_count += 1;
            out.line_start = long_off;
            if parse_line_fallback(
                &scratch.carry,
                line_off,
                &mut scratch.u64_pool,
                cursor,
                raw_names,
                scratch.worker_id,
                &mut scratch.name_bytes,
                out,
            )
            .is_err()
            {
                return false;
            }
            scratch.carry.clear();
            long = false;
            data = &data[newline + 1..];
            data_off += newline as u64 + 1;
        }
        if last {
            return scan_slice_direct(
                data,
                data_off,
                &mut scratch.u64_pool,
                cursor,
                raw_names,
                scratch.worker_id,
                &mut scratch.name_bytes,
                out,
                false,
            );
        }
        // The lines that end in this block; the rest goes before the next.
        let cut = data.iter().rposition(|&b| b == b'\n').map_or(0, |at| at + 1);
        if cut > 0
            && !scan_slice_direct(
                &data[..cut],
                data_off,
                &mut scratch.u64_pool,
                cursor,
                raw_names,
                scratch.worker_id,
                &mut scratch.name_bytes,
                out,
                false,
            )
        {
            return false;
        }
        let rest = &data[cut..];
        if rest.len() <= HEAD {
            tail = rest.len();
            // SAFETY: the bytes before `HEAD` of the other buffer are not
            // the reading thread's, and the two buffers do not overlap.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    rest.as_ptr(),
                    ahead.buffer(1 - which).add(HEAD - tail),
                    tail,
                );
            }
        } else {
            tail = 0;
            long = true;
            long_off = data_off + cut as u64;
            scratch.carry.extend_from_slice(rest);
        }
        which = 1 - which;
        block_off += BLOCK as u64;
    }
    // The file ended inside a long line.
    let line_off = out.line_count;
    out.line_count += 1;
    out.line_start = long_off;
    let ok = parse_line_fallback(
        &scratch.carry,
        line_off,
        &mut scratch.u64_pool,
        cursor,
        raw_names,
        scratch.worker_id,
        &mut scratch.name_bytes,
        out,
    )
    .is_ok();
    scratch.carry.clear();
    ok
}

#[allow(clippy::too_many_arguments)]
fn scan_chunk_direct(
    file: &File,
    mapped: Option<&MappedFile>,
    ahead: Option<&crate::reader::direct::Ahead>,
    chunk: u32,
    start: u64,
    end: u64,
    mut cursor: ArenaSeqCursor,
    in_start: u32,
    in_end: u32,
    raw_names: &RawNameSlab,
    scratch: &mut WorkerScratch,
) -> ChunkScanResult {
    let chunk_bytes = (end - start) as usize;
    let ie_start = cursor.index() as u32;
    let mut out = ChunkScanResult {
        chunk,
        ok: true,
        line_start: u64::MAX,
        line_count: 0,
        start_line: 0,
        start_ie: ie_start,
        start_in: in_start,
        start_il: 0,
        in_cursor: in_start,
        in_end,
        first_il: None,
        last_il: 0,
        patches: Vec::with_capacity(chunk_bytes / 1800),
        us_pool: Vec::with_capacity(chunk_bytes / 1800),
        str_bytes: Vec::new(),
        levels: Vec::new(),
        decls: Vec::with_capacity(chunk_bytes / 8000),
        decl_lp_pool: Vec::with_capacity(chunk_bytes / 8000),
    };

    if let Some(ahead) = ahead {
        if !scan_chunk_blocks(ahead, start, end, &mut cursor, raw_names, scratch, &mut out)
            || cursor.index() != cursor.end()
            || out.in_cursor != out.in_end
        {
            out.ok = false;
        }
        return out;
    }

    if let Some(mf) = mapped {
        let slice = &mf.as_slice()[start as usize..end as usize];
        if !scan_slice_direct(
            slice,
            start,
            &mut scratch.u64_pool,
            &mut cursor,
            raw_names,
            scratch.worker_id,
            &mut scratch.name_bytes,
            &mut out,
            true,
        ) || cursor.index() != cursor.end()
            || out.in_cursor != out.in_end
        {
            out.ok = false;
        }
        // This chunk is never read again; drop its resident file pages.
        mf.release_range(start as usize, (end - start) as usize);
        return out;
    }

    scratch.carry.clear();
    let mut offset = start;
    while offset < end {
        let to_read = ((end - offset) as usize).min(scratch.io_buf.len());
        let mut got = 0usize;
        while got < to_read {
            match file.read_at(&mut scratch.io_buf[got..to_read], offset + got as u64) {
                Ok(0) => {
                    out.ok = false;
                    return out;
                }
                Ok(n) => got += n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => {
                    out.ok = false;
                    return out;
                }
            }
        }
        offset += got as u64;
        let mut pos = 0usize;

        if !scratch.carry.is_empty() {
            match simd::find_newline(&scratch.io_buf[..got]) {
                Some(rel) => {
                    scratch.carry.extend_from_slice(&scratch.io_buf[..rel]);
                    let line_off = out.line_count;
                    out.line_count += 1;
                    if parse_line_fallback(
                        &scratch.carry,
                        line_off,
                        &mut scratch.u64_pool,
                        &mut cursor,
                        raw_names,
                        scratch.worker_id,
                        &mut scratch.name_bytes,
                        &mut out,
                    )
                    .is_err()
                    {
                        out.ok = false;
                        return out;
                    }
                    scratch.carry.clear();
                    pos = rel + 1;
                }
                None => {
                    scratch.carry.extend_from_slice(&scratch.io_buf[..got]);
                    continue;
                }
            }
        }

        let mut safe_end = got;
        while safe_end > pos && scratch.io_buf[safe_end - 1] != b'\n' {
            safe_end -= 1;
        }
        let buf = &scratch.io_buf[..safe_end];
        let mut lines = out.line_count;
        while pos < safe_end {
            let line_off = lines;
            lines += 1;
            match try_parse_pure_expr(buf, &mut pos, safe_end, &mut cursor) {
                Ok(true) => continue,
                Err(()) => {
                    out.ok = false;
                    return out;
                }
                Ok(false) => {
                    if parse_non_pure_streaming(
                        buf,
                        &mut pos,
                        safe_end,
                        line_off,
                        &mut scratch.u64_pool,
                        &mut cursor,
                        raw_names,
                        scratch.worker_id,
                        &mut scratch.name_bytes,
                        &mut out,
                    )
                    .is_err()
                    {
                        out.ok = false;
                        return out;
                    }
                }
            }
        }
        out.line_count = lines;

        if safe_end < got {
            scratch.carry.extend_from_slice(&scratch.io_buf[safe_end..got]);
        }
    }

    if !scratch.carry.is_empty() {
        let line_off = out.line_count;
        out.line_count += 1;
        if parse_line_fallback(
            &scratch.carry,
            line_off,
            &mut scratch.u64_pool,
            &mut cursor,
            raw_names,
            scratch.worker_id,
            &mut scratch.name_bytes,
            &mut out,
        )
        .is_err()
        {
            out.ok = false;
            return out;
        }
        scratch.carry.clear();
    }
    if cursor.index() != cursor.end() || out.in_cursor != out.in_end {
        out.ok = false;
    }
    out
}

fn align_to_newline(file: &File, approx: u64, end: u64) -> Option<u64> {
    if approx >= end {
        return Some(end);
    }
    let mut pos = approx;
    let mut buf = [0u8; 4096];
    while pos < end {
        let to_read = ((end - pos) as usize).min(buf.len());
        let n = file.read_at(&mut buf[..to_read], pos).ok()?;
        if n == 0 {
            return Some(end);
        }
        if let Some(rel) = simd::find_newline(&buf[..n]) {
            return Some(pos + rel as u64 + 1);
        }
        pos += n as u64;
    }
    Some(end)
}

#[inline]
fn mark_inductive_names(data: &Value, needed: &[AtomicU8]) {
    let mark = |v: &Value| {
        if let Some(id) = v.as_u64()
            && (id as usize) < needed.len()
        {
            needed[id as usize].store(1, Ordering::Relaxed);
        }
    };
    let mark_arr = |v: &Value| {
        if let Some(arr) = v.as_array() {
            for item in arr {
                mark(item);
            }
        }
    };
    if let Some(types) = data["types"].as_array() {
        for ty in types {
            mark(&ty["name"]);
            mark_arr(&ty["levelParams"]);
            mark_arr(&ty["all"]);
            mark_arr(&ty["ctors"]);
        }
    }
    if let Some(ctors) = data["ctors"].as_array() {
        for ctor in ctors {
            mark(&ctor["name"]);
            mark(&ctor["induct"]);
            mark_arr(&ctor["levelParams"]);
        }
    }
    if let Some(recs) = data["recs"].as_array() {
        for rec in recs {
            mark(&rec["name"]);
            mark_arr(&rec["levelParams"]);
            mark_arr(&rec["all"]);
            if let Some(rules) = rec["rules"].as_array() {
                for rule in rules {
                    mark(&rule["ctor"]);
                }
            }
        }
    }
}

/// Attempt to load `file` using the single-pass direct-to-Arena parallel loader.
pub(crate) fn load_parallel_file(
    file: &File,
    file_len: u64,
    kernel: &mut Kernel,
    threads: usize,
) -> Result<Option<usize>> {
    load_parallel_file_with(file, file_len, kernel, threads, false, false)
}

/// [`load_parallel_file`], keeping theorem proofs used by nothing else out
/// of the base arena when `lazy_proofs` (see [`crate::reader::ndjson_blocks`]),
/// and reading the input in blocks whatever its state when `blocks`.
fn load_parallel_file_with(
    file: &File,
    file_len: u64,
    kernel: &mut Kernel,
    threads: usize,
    lazy_proofs: bool,
    blocks: bool,
) -> Result<Option<usize>> {
    let timing = false;
    let use_mmap = true;
    let t0 = Instant::now();

    // 1. Parse line 1 header (`{"meta": ...}`).
    let mut head_buf = [0u8; 4096];
    let head_read = match file.read_at(&mut head_buf, 0) {
        Ok(n) if n > 0 => n,
        _ => return Ok(None),
    };
    let Some(first_nl) = simd::find_newline(&head_buf[..head_read]) else {
        return Ok(None);
    };
    let Ok(header) = json::from_slice(&head_buf[..first_nl]) else {
        return Ok(None);
    };
    let Some(meta) = header.get("meta") else {
        return Ok(None);
    };
    let format_v32 = match meta["format"]["version"].as_str() {
        Some("3.1.0") => false,
        Some("3.2.0") => true,
        _ => return Ok(None),
    };
    kernel.set_format_v32(format_v32);
    let data_start = first_nl as u64 + 1;
    if data_start >= file_len {
        return Ok(Some(0));
    }

    let load_span = crate::profiler::enter_span("load_export");
    let workers = threads.max(1);
    crate::arena::interner::set_workers(workers);
    let data_len = file_len - data_start;

    // Probe `total_ie` and `total_in` from the tail of the file.
    let (Some(last_ie), Some(last_in)) = probe_last_ie_in(file, data_start, file_len) else {
        return Ok(None);
    };
    let total_ie = (last_ie as usize) + 1;
    let total_in = (last_in as usize) + 1;
    if total_ie >= u32::MAX as usize || total_in >= u32::MAX as usize {
        return Ok(None);
    }

    // Build tail-shrinking chunk boundaries (~40 MB early -> ~12 MB mid -> ~4 MB tail)
    // to keep chunk allocation overhead small while preventing LP-E tail stragglers.
    let mut raw_bounds = Vec::with_capacity(320);
    raw_bounds.push(data_start);
    let mut cur_off = data_start;
    while cur_off < file_len {
        let frac = ((cur_off - data_start) as f64) / (data_len.max(1) as f64);
        let step: u64 = if data_len < (128 << 20) {
            (data_len / (workers as u64 * 4).max(1)).max(1 << 20)
        } else if frac < 0.72 {
            40 << 20
        } else if frac < 0.90 {
            12 << 20
        } else {
            4 << 20
        };
        let approx = cur_off.saturating_add(step);
        if approx >= file_len {
            break;
        }
        let Some(p) = align_to_newline(file, approx, file_len) else {
            return Ok(None);
        };
        if p > *raw_bounds.last().unwrap() && p < file_len {
            raw_bounds.push(p);
            cur_off = p;
        } else {
            break;
        }
    }
    raw_bounds.push(file_len);

    // Probe each chunk's first `(ie, in)` in parallel.
    let n_raw = raw_bounds.len() - 1;
    let mut probed: Vec<(Option<u32>, Option<u32>)> = vec![(None, None); n_raw];
    let probed_ptr = probed.as_mut_ptr() as usize;
    let next_p = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(n_raw.max(1)) {
            let raw_bounds = &raw_bounds;
            let next_p = &next_p;
            scope.spawn(move || {
                crate::sampler::register();
                loop {
                    let i = next_p.fetch_add(1, Ordering::Relaxed);
                    if i >= n_raw {
                        break;
                    }
                    let pair = probe_first_ie_in(file, raw_bounds[i], raw_bounds[i + 1]);
                    unsafe {
                        *(probed_ptr as *mut (Option<u32>, Option<u32>)).add(i) = pair;
                    }
                }
            });
        }
    });

    let mut bounds: Vec<u64> = Vec::with_capacity(n_raw + 1);
    let mut ie_starts: Vec<usize> = Vec::with_capacity(n_raw + 1);
    let mut in_starts: Vec<u32> = Vec::with_capacity(n_raw + 1);
    bounds.push(raw_bounds[0]);
    if probed[0].0 != Some(0) || probed[0].1 != Some(1) {
        return Ok(None);
    }
    ie_starts.push(0);
    in_starts.push(1);
    for i in 1..n_raw {
        if let (Some(ie), Some(in_id)) = probed[i] {
            let ie_u = ie as usize;
            if ie_u > *ie_starts.last().unwrap()
                && ie_u < total_ie
                && in_id > *in_starts.last().unwrap()
                && (in_id as usize) < total_in
            {
                bounds.push(raw_bounds[i]);
                ie_starts.push(ie_u);
                in_starts.push(in_id);
            }
        }
    }
    bounds.push(file_len);
    ie_starts.push(total_ie);
    in_starts.push(total_in as u32);

    let num_chunks = bounds.len() - 1;
    let mapped = if use_mmap {
        MappedFile::map(file, file_len)
    } else {
        None
    };
    // What is not in memory of the input is read past the page cache.
    #[cfg(test)]
    let direct = if blocks {
        Some(crate::reader::direct::Direct::plain(file))
    } else {
        crate::reader::direct::Direct::open(file, file_len)
    };
    #[cfg(not(test))]
    let direct = {
        let _ = blocks;
        crate::reader::direct::Direct::open(file, file_len)
    };

    // Lazy proof blocks: scan every node into a temporary table first, then
    // keep only the nodes shared beyond a single theorem's proof in the arena.
    let lazy = lazy_proofs && mapped.is_some();
    let temp = lazy.then(|| TempNodeSlab::new(total_ie));
    // Pre-allocate BOTH `Arena::nodes` (1.71 GB) and `raw_names` (136 MB) as THP slabs!
    let writer = match &temp {
        Some(t) => t.writer(),
        None => {
            let (arena_start, writer) = kernel.prepare_unindexed_batch(total_ie);
            debug_assert_eq!(arena_start, 0);
            writer
        }
    };
    let Some(raw_names_slab) = RawNameSlab::alloc(total_in) else {
        return Ok(None);
    };
    unsafe {
        raw_names_slab.write(
            0,
            CompactRawName {
                parent: 0,
                off_or_num: 0,
                len: 0,
                slab: 0,
            },
        );
    }
    let t_probe = Instant::now();

    // Phase 1: Single-pass dynamic work-stealing scan directly into `Arena::nodes` + `raw_names_slab`!
    let mut results: Vec<Option<ChunkScanResult>> = (0..num_chunks).map(|_| None).collect();
    let results_ptr = results.as_mut_ptr() as usize;
    let next_chunk = AtomicUsize::new(0);
    let aborted = AtomicU8::new(0);
    let n_active_workers = workers.min(num_chunks);
    let mut scratches: Vec<WorkerScratch> = (0..n_active_workers)
        .map(|w| WorkerScratch::new(w as u32, mapped.is_some() || direct.is_some()))
        .collect();

    let long_edge_dist = crate::arena::interner::long_edge_distance();
    let long_edge_bits: Vec<std::sync::atomic::AtomicU64> =
        if total_ie >= crate::arena::interner::compact_min_nodes() && long_edge_dist > 0 {
        (0..total_ie.div_ceil(64))
            .map(|_| std::sync::atomic::AtomicU64::new(0))
            .collect()
    } else {
        Vec::new()
    };

    std::thread::scope(|scope| {
        for scratch in &mut scratches {
            let bounds = &bounds;
            let ie_starts = &ie_starts;
            let in_starts = &in_starts;
            let raw_names_ref = &raw_names_slab;
            let long_edge_ref = long_edge_bits.as_slice();
            let next_chunk = &next_chunk;
            let aborted = &aborted;
            let mapped_ref = mapped.as_ref();
            let direct = direct.as_ref();
            let ahead = direct.map(|direct| crate::reader::direct::Ahead::start(scope, direct));
            scope.spawn(move || {
                crate::sampler::register();
                let long_edge_arg =
                    (!long_edge_ref.is_empty()).then_some((long_edge_ref.as_ptr(), long_edge_dist));
                loop {
                    if aborted.load(Ordering::Relaxed) != 0 {
                        break;
                    }
                    let idx = next_chunk.fetch_add(1, Ordering::Relaxed);
                    if idx >= num_chunks {
                        break;
                    }
                    let mut cursor =
                        writer.seq_cursor_with_long_edges(ie_starts[idx], ie_starts[idx + 1], long_edge_arg);
                    writer.buffer(&mut cursor);
                    let ahead = ahead.as_ref().filter(|_| {
                        mapped_ref.is_none()
                            || direct.is_some_and(|d| d.reads(bounds[idx], bounds[idx + 1]))
                    });
                    let res = scan_chunk_direct(
                        file,
                        mapped_ref,
                        ahead,
                        idx as u32,
                        bounds[idx],
                        bounds[idx + 1],
                        cursor,
                        in_starts[idx],
                        in_starts[idx + 1],
                        raw_names_ref,
                        scratch,
                    );
                    if !res.ok {
                        aborted.store(1, Ordering::Relaxed);
                    } else {
                        // Keep the first 512K prelude nodes hot; drop scanned
                        // chunk pages from RSS until checking reaches them.
                        const LOAD_PRELUDE_IE: usize = 524_288;
                        writer.evict_range(ie_starts[idx].max(LOAD_PRELUDE_IE), ie_starts[idx + 1]);
                    }
                    unsafe {
                        *(results_ptr as *mut Option<ChunkScanResult>).add(idx) = Some(res);
                    }
                }
            });
        }
    });
    let name_slabs: Vec<Vec<u8>> = scratches.into_iter().map(|s| s.name_bytes).collect();
    let t_unmap0 = Instant::now();
    drop(mapped);
    let t_unmap1 = Instant::now();

    if aborted.load(Ordering::Relaxed) != 0 {
        if MALFORMED.load(Ordering::Relaxed) {
            return Err(Error::new("malformed export line".to_owned()));
        }
        if timing {
            eprintln!("[aitp load_timing] fallback: direct scan aborted");
        }
        return Ok(None);
    }

    // Verify `il` strict contiguity across chunks and commit `Arena::nodes`.
    let mut expected_il: u32 = 1;
    let mut cur_line: usize = 1;
    let mut total_decls: usize = 0;
    let mut all_chunks: Vec<ChunkScanResult> = Vec::with_capacity(num_chunks);

    for slot in &mut results {
        let Some(mut res) = slot.take() else {
            return Ok(None);
        };
        if !res.ok {
            return Ok(None);
        }
        res.start_line = cur_line;
        res.start_il = expected_il;
        cur_line += res.line_count;
        if let Some(first_il) = res.first_il {
            if first_il != expected_il || first_il as usize + res.levels.len() != res.last_il as usize + 1 {
                return Ok(None);
            }
            expected_il += res.levels.len() as u32;
        }
        total_decls += res.decls.len();
        all_chunks.push(res);
    }
    if temp.is_none() {
        unsafe {
            kernel.commit_unindexed_batch(total_ie);
        }
    }
    let t1 = Instant::now();

    // Phase 2a (fused with `us_len >= 2` per-chunk dedup):
    // Mark referenced `in` IDs + 1-elem `Const` level IDs + validate bounds + dedup `us_len >= 2` in ONE parallel pass!
    struct ChunkUsMap {
        patch_to_local: Vec<u32>,
        unique_slices: Vec<(u32, u16)>,
        /// Set while other chunks are patched already.
        resolved: std::sync::OnceLock<Vec<Levels>>,
        /// The patches of literals.
        literals: Vec<u32>,
    }
    let mut chunk_us_maps: Vec<ChunkUsMap> = (0..all_chunks.len())
        .map(|_| ChunkUsMap {
            patch_to_local: Vec::new(),
            unique_slices: Vec::new(),
            resolved: std::sync::OnceLock::new(),
            literals: Vec::new(),
        })
        .collect();
    let maps_ptr = chunk_us_maps.as_mut_ptr() as usize;

    let total_il = expected_il as usize;
    let needed_backing: Vec<u8> = vec![0u8; total_in];
    let needed_in: &[AtomicU8] = unsafe {
        std::slice::from_raw_parts(needed_backing.as_ptr() as *const AtomicU8, total_in)
    };
    needed_in[0].store(1, Ordering::Relaxed);
    let used_single_backing: Vec<u8> = vec![0u8; total_il];
    let used_single: &[AtomicU8] = unsafe {
        std::slice::from_raw_parts(used_single_backing.as_ptr() as *const AtomicU8, total_il)
    };
    let bounds_ok = AtomicU8::new(1);

    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(all_chunks.len().max(1)) {
            let all_chunks = &all_chunks;
            let bounds_ok = &bounds_ok;
            let next = &next;
            scope.spawn(move || {
                crate::sampler::register();
                let mut seen: HashMap<&[u32], u32> = HashMap::default();
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    if idx >= all_chunks.len() {
                        break;
                    }
                    let c = &all_chunks[idx];
                    seen.clear();
                    let mut p2l = Vec::new();
                    let mut uniq = Vec::new();
                    let mut literals = Vec::new();
                    for (at, p) in c.patches.iter().enumerate() {
                        match p.kind {
                            PatchKind::Const {
                                name,
                                us_off,
                                us_len,
                                in_lim,
                                il_lim,
                            } => {
                                let in_l = if in_lim == 0 { c.start_in } else { in_lim };
                                let il_l = if il_lim == 0 { c.start_il } else { il_lim };
                                if name >= in_l {
                                    bounds_ok.store(0, Ordering::Relaxed);
                                    return;
                                }
                                needed_in[name as usize].store(1, Ordering::Relaxed);
                                if us_len == 1 {
                                    let u = c.us_pool[us_off as usize];
                                    if u >= il_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    used_single[u as usize].store(1, Ordering::Relaxed);
                                } else if us_len >= 2 {
                                    let slice = &c.us_pool
                                        [us_off as usize..us_off as usize + us_len as usize];
                                    for &u in slice {
                                        if u >= il_l {
                                            bounds_ok.store(0, Ordering::Relaxed);
                                            return;
                                        }
                                    }
                                    let lid = if let Some(&id) = seen.get(slice) {
                                        id
                                    } else {
                                        let id = uniq.len() as u32;
                                        uniq.push((us_off, us_len));
                                        seen.insert(slice, id);
                                        id
                                    };
                                    p2l.push(lid);
                                }
                            }
                            PatchKind::Sort { lvl, il_lim } => {
                                let il_l = if il_lim == 0 { c.start_il } else { il_lim };
                                if lvl >= il_l {
                                    bounds_ok.store(0, Ordering::Relaxed);
                                    return;
                                }
                            }
                            PatchKind::Proj {
                                type_name, in_lim, ..
                            } => {
                                let in_l = if in_lim == 0 { c.start_in } else { in_lim };
                                if type_name >= in_l {
                                    bounds_ok.store(0, Ordering::Relaxed);
                                    return;
                                }
                                needed_in[type_name as usize].store(1, Ordering::Relaxed);
                            }
                            PatchKind::Str { .. }
                            | PatchKind::ByteArray { .. }
                            | PatchKind::BigNat { .. } => literals.push(at as u32),
                        }
                    }
                    // SAFETY: each `idx` is claimed exclusively.
                    let slot = unsafe { &mut *(maps_ptr as *mut ChunkUsMap).add(idx) };
                    slot.patch_to_local = p2l;
                    slot.unique_slices = uniq;
                    slot.literals = literals;
                    for l in &c.levels {
                        if let ScannedLevel::Param(n) = l.kind {
                            let in_l = if l.in_lim == 0 { c.start_in } else { l.in_lim };
                            if n >= in_l {
                                bounds_ok.store(0, Ordering::Relaxed);
                                return;
                            }
                            needed_in[n as usize].store(1, Ordering::Relaxed);
                        }
                    }
                    for d in &c.decls {
                        let ie_l = if d.ie_lim == 0 { c.start_ie } else { d.ie_lim };
                        let in_l = if d.in_lim == 0 { c.start_in } else { d.in_lim };
                        match &d.payload {
                            DeclPayload::Fast(sd) => {
                                let (name, ty, val, lp_off, lp_len) = match *sd {
                                    ScannedDecl::Thm {
                                        name,
                                        ty,
                                        val,
                                        lp_off,
                                        lp_len,
                                    }
                                    | ScannedDecl::Opaque {
                                        name,
                                        ty,
                                        val,
                                        lp_off,
                                        lp_len,
                                    } => (name, ty, Some(val), lp_off, u32::from(lp_len)),
                                    ScannedDecl::Def {
                                        name,
                                        ty,
                                        val,
                                        lp_meta,
                                        ..
                                    } => (
                                        name,
                                        ty,
                                        Some(val),
                                        lp_meta & 0x000F_FFFF,
                                        lp_meta >> 20,
                                    ),
                                    ScannedDecl::Axiom {
                                        name,
                                        ty,
                                        lp_off,
                                        lp_len,
                                        ..
                                    }
                                    | ScannedDecl::Quot {
                                        name,
                                        ty,
                                        lp_off,
                                        lp_len,
                                        ..
                                    } => (name, ty, None, lp_off, u32::from(lp_len)),
                                };
                                if name >= in_l || ty >= ie_l || val.is_some_and(|v| v >= ie_l) {
                                    bounds_ok.store(0, Ordering::Relaxed);
                                    return;
                                }
                                needed_in[name as usize].store(1, Ordering::Relaxed);
                                let lps = &c.decl_lp_pool
                                    [lp_off as usize..lp_off as usize + lp_len as usize];
                                for &lp in lps {
                                    if lp >= in_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    needed_in[lp as usize].store(1, Ordering::Relaxed);
                                }
                            }
                            DeclPayload::SimpleInd(raw) => {
                                if raw.name >= in_l
                                    || raw.ty >= ie_l
                                    || raw.rec_name >= in_l
                                    || raw.rec_ty >= ie_l
                                {
                                    bounds_ok.store(0, Ordering::Relaxed);
                                    return;
                                }
                                needed_in[raw.name as usize].store(1, Ordering::Relaxed);
                                needed_in[raw.rec_name as usize].store(1, Ordering::Relaxed);
                                for &p in &raw.params {
                                    if p >= in_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    needed_in[p as usize].store(1, Ordering::Relaxed);
                                }
                                for &p in &raw.rec_params {
                                    if p >= in_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    needed_in[p as usize].store(1, Ordering::Relaxed);
                                }
                                for &(cn, ct, _) in &raw.constructors {
                                    if cn >= in_l || ct >= ie_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    needed_in[cn as usize].store(1, Ordering::Relaxed);
                                }
                                for &(rn, rt, _) in &raw.rec_rules {
                                    if rn >= in_l || rt >= ie_l {
                                        bounds_ok.store(0, Ordering::Relaxed);
                                        return;
                                    }
                                    needed_in[rn as usize].store(1, Ordering::Relaxed);
                                }
                            }
                            DeclPayload::Inductive(v) => {
                                mark_inductive_names(v, needed_in);
                            }
                        }
                    }
                }
            });
        }
    });
    if bounds_ok.load(Ordering::Relaxed) == 0 {
        return Ok(None);
    }

    // Phase 2b: Parallel sharded formatting + deduplication + interning of all needed `Name`s.
    let name_slab_slices: Vec<&[u8]> = name_slabs.iter().map(|v| v.as_slice()).collect();
    let (resolved_names, nat_names, max_name_bound) = resolve_names_parallel(
        raw_names_slab.as_slice(),
        &name_slab_slices,
        needed_in,
        workers,
    );
    drop(raw_names_slab);
    drop(name_slabs);
    drop(needed_backing);
    let t2 = Instant::now();

    // Phase 2c: Resolve all `il` universe levels + O(1) 1-element `[u]` `Levels` table
    // + intern deduplicated `us_len >= 2` slices collected during Phase 2a!
    let mut resolved_levels: Vec<Univ> = Vec::with_capacity(total_il);
    resolved_levels.push(Univ::ZERO);
    for c in &all_chunks {
        for l in &c.levels {
            let u = match l.kind {
                ScannedLevel::Succ(a) => Univ::succ(resolved_levels[a as usize]),
                ScannedLevel::Param(n) => Univ::param(resolved_names[n as usize]),
                ScannedLevel::Max(a, b) => {
                    Univ::max(resolved_levels[a as usize], resolved_levels[b as usize])
                }
                ScannedLevel::Imax(a, b) => {
                    Univ::imax(resolved_levels[a as usize], resolved_levels[b as usize])
                }
            };
            debug_assert_eq!(resolved_levels.len(), l.id as usize);
            resolved_levels.push(u);
        }
    }
    let empty_levels = Levels::empty();
    let mut single_levels: Vec<Levels> = vec![empty_levels; total_il];
    for u_idx in 0..total_il {
        if used_single_backing[u_idx] != 0 {
            single_levels[u_idx] = Levels::from_univs(&[resolved_levels[u_idx]]);
        }
    }
    drop(used_single_backing);

    let t3 = Instant::now();

    // Phase 3a: Patch all placeholder nodes (`Const`/`Sort`/`Proj` in parallel).
    // In an arena that will be split, they stay placeholders that say where
    // the node is, and the split replaces them.
    let defer = temp.is_none() && kernel.can_defer_nodes();
    let pending: Vec<std::sync::OnceLock<Vec<u64>>> =
        all_chunks.iter().map(|_| std::sync::OnceLock::new()).collect();
    let writer = match &temp {
        Some(t) => t.writer(),
        None => kernel.patch_unindexed_writer(),
    };
    let mut literals: Vec<Vec<Node>> = Vec::with_capacity(all_chunks.len());
    for (c, m) in all_chunks.iter().zip(&chunk_us_maps) {
        let mut nodes = Vec::with_capacity(m.literals.len());
        for &at in &m.literals {
            nodes.push(match c.patches[at as usize].kind {
                PatchKind::Str { off, len } => {
                    let s = unsafe {
                        std::str::from_utf8_unchecked(
                            &c.str_bytes[off as usize..off as usize + len as usize],
                        )
                    };
                    Node::String(StrLit::new(s))
                }
                PatchKind::ByteArray { off, len } => {
                    let s = unsafe {
                        std::str::from_utf8_unchecked(
                            &c.str_bytes[off as usize..off as usize + len as usize],
                        )
                    };
                    let Some(lit) = ByteArrayLit::from_hex(s) else {
                        return Err(Error::new("malformed byteArrayVal literal".to_owned()));
                    };
                    Node::ByteArray(lit)
                }
                PatchKind::BigNat { off, len } => {
                    let s = unsafe {
                        std::str::from_utf8_unchecked(
                            &c.str_bytes[off as usize..off as usize + len as usize],
                        )
                    };
                    let Ok(big) = s.parse::<num_bigint::BigUint>() else {
                        return Ok(None);
                    };
                    Node::Nat(NatLit::from_big(big))
                }
                _ => unreachable!("not a literal"),
            });
        }
        literals.push(nodes);
    }
    // Not the maximum over `resolved_names`: slots of unneeded names are
    // uninitialized, and garbage there sized this bitmap by up to 512 MiB.
    let max_name_raw = max_name_bound.max(1);
    let ref_bits: Vec<std::sync::atomic::AtomicU64> = (0..max_name_raw.div_ceil(64))
        .map(|_| std::sync::atomic::AtomicU64::new(0))
        .collect();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(all_chunks.len().max(1)) {
            let all_chunks = &all_chunks;
            let chunk_us_maps = &chunk_us_maps;
            let literals = &literals;
            let resolved_names = &resolved_names;
            let resolved_levels = &resolved_levels;
            let single_levels = &single_levels;
            let ie_starts = &ie_starts;
            let ref_bits = &ref_bits;
            let long_edge_bits = long_edge_bits.as_slice();
            let next = &next;
            let pending = &pending;
            scope.spawn(move || {
                crate::sampler::register();
                let mark_ref = |rn: Name| {
                    let r = rn.raw() as usize;
                    let slot = &ref_bits[r >> 6];
                    let m = 1u64 << (r & 63);
                    if (slot.load(Ordering::Relaxed) & m) == 0 {
                        slot.fetch_or(m, Ordering::Relaxed);
                    }
                };
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    if idx >= all_chunks.len() {
                        break;
                    }
                    let c = &all_chunks[idx];
                    let resolved = chunk_us_maps[idx].resolved.wait();
                    let m = &chunk_us_maps[idx];
                    let mut us_cursor = 0usize;
                    let mut words = vec![0u64; if defer { c.patches.len() } else { 0 }];
                    let mut set = |at: usize, node: Node| {
                        let index = c.patches[at].ie as usize;
                        let word = writer.word(index, node);
                        if defer {
                            words[at] = word;
                        } else {
                            // SAFETY: each patch has its own node.
                            unsafe { writer.write_word(index, word) };
                        }
                    };
                    for (at, p) in c.patches.iter().enumerate() {
                        let node = match p.kind {
                            PatchKind::Const {
                                name,
                                us_off,
                                us_len,
                                ..
                            } => {
                                let levels = match us_len {
                                    0 => empty_levels,
                                    1 => single_levels[c.us_pool[us_off as usize] as usize],
                                    _ => {
                                        let lid = m.patch_to_local[us_cursor] as usize;
                                        us_cursor += 1;
                                        resolved[lid]
                                    }
                                };
                                let rn = resolved_names[name as usize];
                                mark_ref(rn);
                                Node::Const(rn, levels)
                            }
                            PatchKind::Sort { lvl, .. } => {
                                Node::Sort(resolved_levels[lvl as usize])
                            }
                            PatchKind::Proj {
                                type_name, idx, st, ..
                            } => {
                                let rn = resolved_names[type_name as usize];
                                mark_ref(rn);
                                if !long_edge_bits.is_empty()
                                    && (p.ie as usize) >= long_edge_dist
                                    && (st as usize) <= (p.ie as usize) - long_edge_dist
                                {
                                    let w = &long_edge_bits[(st as usize) >> 6];
                                    let m = 1u64 << ((st as usize) & 63);
                                    if (w.load(Ordering::Relaxed) & m) == 0 {
                                        w.fetch_or(m, Ordering::Relaxed);
                                    }
                                }
                                Node::Proj(rn, idx, ExprId::from_raw(st + 1).unwrap())
                            }
                            PatchKind::Str { .. }
                            | PatchKind::ByteArray { .. }
                            | PatchKind::BigNat { .. } => continue,
                        };
                        set(at, node);
                    }
                    for (&at, &node) in m.literals.iter().zip(&literals[idx]) {
                        set(at as usize, node);
                    }
                    if defer {
                        let _ = pending[idx].set(words);
                        continue;
                    }
                    const LOAD_PRELUDE_IE: usize = 524_288;
                    writer.evict_range(ie_starts[idx].max(LOAD_PRELUDE_IE), ie_starts[idx + 1]);
                }
            });
        }
        // The levels of the constants with several, in the order of the file:
        // workers wait for those of the chunk they patch.
        let mut u_buf: Vec<Univ> = Vec::with_capacity(8);
        let mut pair_cache: HashMap<(u32, u32), Levels> = HashMap::default();
        for (c, m) in all_chunks.iter().zip(&chunk_us_maps) {
            let mut resolved = Vec::with_capacity(m.unique_slices.len());
            for &(us_off, us_len) in &m.unique_slices {
                if us_len == 2 {
                    let u0 = c.us_pool[us_off as usize];
                    let u1 = c.us_pool[us_off as usize + 1];
                    let lv = *pair_cache.entry((u0, u1)).or_insert_with(|| {
                        Levels::from_univs(&[
                            resolved_levels[u0 as usize],
                            resolved_levels[u1 as usize],
                        ])
                    });
                    resolved.push(lv);
                } else {
                    u_buf.clear();
                    let slice = &c.us_pool[us_off as usize..us_off as usize + us_len as usize];
                    for &u in slice {
                        u_buf.push(resolved_levels[u as usize]);
                    }
                    resolved.push(Levels::from_univs(&u_buf));
                }
            }
            let _ = m.resolved.set(resolved);
        }
    });
    if defer {
        kernel.set_pending_nodes(
            pending.into_iter().map(|w| w.into_inner().unwrap_or_default()).collect(),
        );
    }
    kernel.set_referenced_names(ref_bits.into_iter().map(|a| a.into_inner()).collect());
    if !long_edge_bits.is_empty() {
        kernel.set_long_edge_bits(long_edge_bits.into_iter().map(|a| a.into_inner()).collect());
    }
    #[cfg(feature = "attribution")]
    {
        use crate::attribution::{memory, vector};
        let chunk_bytes = all_chunks.iter().map(|c| {
            c.patches.capacity() * size_of::<NodePatch>() + c.us_pool.capacity() * 4
                + c.str_bytes.capacity() + c.levels.capacity() * size_of::<ChunkLevel>()
                + c.decls.capacity() * size_of::<ChunkDecl>() + c.decl_lp_pool.capacity() * 4
        }).sum::<usize>();
        memory(serde_json::json!({
            "event":"reader", "format":"ndjson", "names":vector(&resolved_names),
            "levels":vector(&resolved_levels), "single_levels":vector(&single_levels),
            "chunk_bytes":chunk_bytes, "arena":kernel.arena().profile_memory(),
        }));
    }
    drop(chunk_us_maps);
    // Free per-chunk patching buffers before Phase 4 allocates declaration
    // tables and tasks, lowering the loading RSS peak.
    for c in &mut all_chunks {
        c.patches = Vec::new();
        c.us_pool = Vec::new();
        c.str_bytes = Vec::new();
        c.levels = Vec::new();
    }
    let kept_levels = if temp.is_some() {
        Some((resolved_levels, single_levels))
    } else {
        drop(resolved_levels);
        drop(single_levels);
        None
    };

    // Phase 3a': decide which nodes only a single theorem's proof uses, and
    // copy the rest densely into the arena.
    let t_own = Instant::now();
    let mut rank: Option<SharedRank> = None;
    let mut blocks: Vec<(Name, NdjsonBlock)> = Vec::new();
    if let Some(temp) = temp {
        let mut segments: Vec<Segment> = Vec::with_capacity(total_decls + 1);
        let mut roots: Vec<u32> = Vec::with_capacity(total_decls * 2);
        let mut seg_start = 0u32;
        let mut prev_byte = data_start;
        for c in &all_chunks {
            for d in &c.decls {
                let end = if d.ie_lim == 0 { c.start_ie } else { d.ie_lim };
                let mut value = None;
                match &d.payload {
                    DeclPayload::Fast(sd) => match *sd {
                        ScannedDecl::Thm { ty, val, .. } => {
                            roots.push(ty);
                            let fits = d.byte_start != u64::MAX
                                && d.byte_start >= prev_byte
                                && d.byte_start - prev_byte <= u64::from(u32::MAX);
                            if fits && val >= seg_start && val < end {
                                value = Some(val);
                            } else {
                                roots.push(val);
                            }
                        }
                        ScannedDecl::Def { ty, val, .. } | ScannedDecl::Opaque { ty, val, .. } => {
                            roots.push(ty);
                            roots.push(val);
                        }
                        ScannedDecl::Axiom { ty, .. } | ScannedDecl::Quot { ty, .. } => {
                            roots.push(ty);
                        }
                    },
                    DeclPayload::SimpleInd(raw) => {
                        roots.push(raw.ty);
                        roots.push(raw.rec_ty);
                        roots.extend(raw.constructors.iter().map(|c| c.1));
                        roots.extend(raw.rec_rules.iter().map(|r| r.1));
                    }
                    DeclPayload::Inductive(v) => ndjson_blocks::inductive_expr_refs(v, &mut roots),
                }
                if end < seg_start {
                    return Ok(None);
                }
                segments.push(Segment {
                    start: seg_start,
                    end,
                    value,
                });
                seg_start = end;
                prev_byte = d.byte_start;
            }
        }
        segments.push(Segment {
            start: seg_start,
            end: total_ie as u32,
            value: None,
        });
        let r = ndjson_blocks::analyze(&temp, total_ie, &segments, &roots, workers);
        drop(segments);
        drop(roots);
        let shared = r.shared_count();
        let (arena_start, w) = kernel.prepare_unindexed_batch(shared);
        debug_assert_eq!(arena_start, 0);
        if !ndjson_blocks::compact(&temp, &r, w, workers) {
            return Ok(None);
        }
        unsafe {
            kernel.commit_unindexed_batch(shared);
        }
        drop(temp);
        // Renumber the simple inductives' expression references.
        let renumber = |raw: &mut RawSimpleInductive| -> Option<()> {
            raw.ty = r.index(raw.ty)?;
            raw.rec_ty = r.index(raw.rec_ty)?;
            for c in &mut raw.constructors {
                c.1 = r.index(c.1)?;
            }
            for rule in &mut raw.rec_rules {
                rule.1 = r.index(rule.1)?;
            }
            Some(())
        };
        for c in &mut all_chunks {
            for d in &mut c.decls {
                if let DeclPayload::SimpleInd(raw) = &mut d.payload
                    && renumber(raw).is_none()
                {
                    return Ok(None);
                }
            }
        }
        // The proof block of every theorem whose value is owned.
        seg_start = 0;
        prev_byte = data_start;
        for c in &all_chunks {
            for d in &c.decls {
                let end = if d.ie_lim == 0 { c.start_ie } else { d.ie_lim };
                if let DeclPayload::Fast(ScannedDecl::Thm { name, val, .. }) = d.payload
                    && !r.is_shared(val)
                {
                    blocks.push((
                        resolved_names[name as usize],
                        NdjsonBlock {
                            offset: prev_byte,
                            len: (d.byte_start - prev_byte) as u32,
                            first_ie: seg_start,
                            value_ie: val,
                        },
                    ));
                }
                seg_start = end;
                prev_byte = d.byte_start;
            }
        }
        rank = Some(r);
    }
    let t_own_end = Instant::now();

    // Phase 3b: Parallel read-only precheck of all `RawSimpleInductive` declarations
    // against the now-complete `Arena` (`telescope` + `mentions` across 22 cores!).
    let arena_ref = kernel.arena();
    let chunks_ptr = all_chunks.as_mut_ptr() as usize;
    let chunks_len = all_chunks.len();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(chunks_len.max(1)) {
            let resolved_names = &resolved_names;
            let next = &next;
            scope.spawn(move || {
                crate::sampler::register();
                let mut domains_buf = Vec::with_capacity(64);
                let mut stack = Vec::with_capacity(128);
                let mut seen = HashSet::default();
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    if idx >= chunks_len {
                        break;
                    }
                    // SAFETY: each chunk `idx` is claimed exclusively.
                    let c = unsafe { &mut *(chunks_ptr as *mut ChunkScanResult).add(idx) };
                    for d in &mut c.decls {
                        if let DeclPayload::SimpleInd(raw) = &mut d.payload {
                            raw.prechecked = precheck_simple_inductive_ro(
                                arena_ref,
                                raw,
                                resolved_names,
                                &mut domains_buf,
                                &mut stack,
                                &mut seen,
                            );
                        }
                    }
                }
            });
        }
    });
    let t4 = Instant::now();

    let mut names_store = resolved_names;
    let ndjson_ctx: Option<Arc<NdjsonProofContext>> = match rank {
        Some(r) => {
            let Some((levels, single)) = kept_levels else {
                return Ok(None);
            };
            let Ok(f) = file.try_clone() else {
                return Ok(None);
            };
            let ctx = Arc::new(NdjsonProofContext::new(
                f,
                r,
                std::mem::take(&mut names_store),
                levels,
                single,
                blocks,
            ));
            kernel.set_ndjson_context(ctx.clone());
            Some(ctx)
        }
        None => None,
    };
    let resolved_names: &[Name] = match &ndjson_ctx {
        Some(ctx) => ctx.names(),
        None => &names_store,
    };
    let expr_of = |ie: u32| -> Option<ExprId> {
        match &ndjson_ctx {
            Some(ctx) => ctx.rank().expr(ie),
            None => ExprId::from_raw(ie + 1),
        }
    };

    // The nodes that constants need are found at the same time.
    if ndjson_ctx.is_none() {
        kernel.start_closure(|referenced, root| {
            let mut mark = |ie: u32| {
                if let Some(e) = ExprId::from_raw(ie.wrapping_add(1)) {
                    root(e);
                }
            };
            let mut inductive = Vec::new();
            for d in all_chunks.iter().flat_map(|c| &c.decls) {
                match &d.payload {
                    DeclPayload::Fast(ScannedDecl::Def { name, ty, val, height_meta, .. }) => {
                        if referenced(resolved_names[*name as usize]) {
                            mark(*ty);
                            if height_meta >> 30 == 0 {
                                mark(*val);
                            }
                        }
                    }
                    DeclPayload::Fast(
                        ScannedDecl::Thm { name, ty, .. }
                        | ScannedDecl::Axiom { name, ty, .. }
                        | ScannedDecl::Opaque { name, ty, .. }
                        | ScannedDecl::Quot { name, ty, .. },
                    ) => {
                        if referenced(resolved_names[*name as usize]) {
                            mark(*ty);
                        }
                    }
                    DeclPayload::SimpleInd(raw) => {
                        mark(raw.ty);
                        mark(raw.rec_ty);
                        raw.constructors.iter().for_each(|c| mark(c.1));
                        raw.rec_rules.iter().for_each(|r| mark(r.1));
                    }
                    DeclPayload::Inductive(v) => {
                        ndjson_blocks::inductive_expr_refs(v, &mut inductive);
                        inductive.drain(..).for_each(&mut mark);
                    }
                }
            }
        });
    }

    // Phase 4: Register declarations in exact file order!
    kernel.reserve_decls(total_decls);
    kernel.reserve_local_fast(max_name_bound);

    let mut params_cache = ParamsCache::new();
    let mut decl_count = 0usize;
    let mut dur_ind = std::time::Duration::ZERO;
    let mut dur_ind_pre = std::time::Duration::ZERO;
    let mut n_ind_pre = 0usize;
    let mut n_ind_fall = 0usize;
    let mut n_ind_grp = 0usize;
    let diag_basic = diag::level() >= diag::BASIC;

    for c in &all_chunks {
        for (at, d) in c.decls.iter().enumerate() {
            // Names are numbered in no useful order: each table misses.
            if let Some(DeclPayload::Fast(
                ScannedDecl::Thm { name, .. }
                | ScannedDecl::Def { name, .. }
                | ScannedDecl::Axiom { name, .. }
                | ScannedDecl::Opaque { name, .. }
                | ScannedDecl::Quot { name, .. },
            )) = c.decls.get(at + 12).map(|d| &d.payload)
            {
                kernel.prefetch_name(resolved_names[*name as usize]);
            }
            let line_no = c.start_line + d.line_off + 1;
            let ie_l = if d.ie_lim == 0 { c.start_ie } else { d.ie_lim };
            let in_l = if d.in_lim == 0 { c.start_in } else { d.in_lim };
            kernel.set_line(line_no);

            let (res, needs_discard): (Result<()>, bool) = match &d.payload {
                DeclPayload::Fast(ScannedDecl::Thm {
                    name,
                    ty,
                    val,
                    lp_off,
                    lp_len,
                }) if ndjson_ctx
                    .as_ref()
                    .is_some_and(|ctx| !ctx.rank().is_shared(*val)) =>
                {
                    let ctx = ndjson_ctx.as_ref().unwrap();
                    let lps = &c.decl_lp_pool[*lp_off as usize..*lp_off as usize + *lp_len as usize];
                    let params = params_cache.resolve_slice(lps, resolved_names);
                    let nm = resolved_names[*name as usize];
                    let (Some(block), Some(ty)) = (ctx.block_for(&nm), expr_of(*ty)) else {
                        return Ok(None);
                    };
                    (
                        kernel.add_lazy_thm_block(nm, params, ty, LazyBlock::Ndjson(block)),
                        false,
                    )
                }
                DeclPayload::Fast(sd) => {
                    let (name, lp_off, lp_len, ty, kind) = match *sd {
                        ScannedDecl::Thm {
                            name,
                            ty,
                            val,
                            lp_off,
                            lp_len,
                        } => (
                            name,
                            lp_off,
                            u32::from(lp_len),
                            ty,
                            FastDeclKind::Thm {
                                val: match expr_of(val) {
                                    Some(v) => v,
                                    None => return Ok(None),
                                },
                            },
                        ),
                        ScannedDecl::Def {
                            name,
                            ty,
                            val,
                            lp_meta,
                            height_meta,
                        } => {
                            let lp_off = lp_meta & 0x000F_FFFF;
                            let lp_len = lp_meta >> 20;
                            let safety = (height_meta >> 30) as u8;
                            let raw_h = height_meta & 0x3FFF_FFFF;
                            let h = if raw_h == 0x3FFF_FFFF {
                                u64::MAX
                            } else {
                                u64::from(raw_h)
                            };
                            (
                                name,
                                lp_off,
                                lp_len,
                                ty,
                                FastDeclKind::Def {
                                    val: match expr_of(val) {
                                        Some(v) => v,
                                        None => return Ok(None),
                                    },
                                    safety,
                                    height: h,
                                },
                            )
                        }
                        ScannedDecl::Axiom {
                            name,
                            ty,
                            lp_off,
                            lp_len,
                            is_unsafe,
                        } => (
                            name,
                            lp_off,
                            u32::from(lp_len),
                            ty,
                            FastDeclKind::Axiom { is_unsafe },
                        ),
                        ScannedDecl::Opaque {
                            name,
                            ty,
                            val,
                            lp_off,
                            lp_len,
                        } => (
                            name,
                            lp_off,
                            u32::from(lp_len),
                            ty,
                            FastDeclKind::Opaque {
                                val: match expr_of(val) {
                                    Some(v) => v,
                                    None => return Ok(None),
                                },
                            },
                        ),
                        ScannedDecl::Quot {
                            name,
                            ty,
                            lp_off,
                            lp_len,
                            kind,
                        } => {
                            if kind > 3 {
                                return Ok(None);
                            }
                            (name, lp_off, u32::from(lp_len), ty, FastDeclKind::Quot { kind })
                        }
                    };
                    let lps = &c.decl_lp_pool[lp_off as usize..lp_off as usize + lp_len as usize];
                    let params = params_cache.resolve_slice(lps, resolved_names);
                    let Some(ty) = expr_of(ty) else {
                        return Ok(None);
                    };
                    register_fast_decl(
                        kernel,
                        resolved_names[name as usize],
                        params,
                        ty,
                        kind,
                        &nat_names,
                    )
                }
                DeclPayload::SimpleInd(raw) => {
                    let ti0 = if timing { Some(Instant::now()) } else { None };
                    let (r, used_pre) = register_raw_simple_inductive(kernel, raw, resolved_names);
                    if used_pre {
                        n_ind_pre += 1;
                        if let Some(ti0) = ti0 {
                            dur_ind_pre += ti0.elapsed();
                        }
                    } else {
                        n_ind_fall += 1;
                    }
                    if let Some(ti0) = ti0 {
                        dur_ind += ti0.elapsed();
                    }
                    (r, false)
                }
                DeclPayload::Inductive(data) => {
                    n_ind_grp += 1;
                    let ti0 = if timing { Some(Instant::now()) } else { None };
                    let checkpoint = kernel.checkpoint();
                    let r = apply_inductive_value(
                        kernel,
                        data,
                        &mut |id| {
                            if id < in_l as usize {
                                Ok(resolved_names[id])
                            } else {
                                Err(Error::new(format!("unknown export index {id}")))
                            }
                        },
                        &|id| {
                            if id < ie_l as usize
                                && let Some(e) = expr_of(id as u32)
                            {
                                Ok(e)
                            } else {
                                Err(Error::new(format!("unknown export index {id}")))
                            }
                        },
                    );
                    if r.is_ok() && kernel.checkpoint() > checkpoint {
                        kernel.discard_temporary(checkpoint);
                    }
                    if let Some(ti0) = ti0 {
                        dur_ind += ti0.elapsed();
                    }
                    (r, false)
                }
            };

            if let Err(err) = res {
                let tasks = kernel.take_tasks();
                if let Some(failure) = crate::scheduler::check_parallel(kernel, tasks, threads) {
                    return Err(failure);
                }
                return Err(err.with_prefix(&format!("line {line_no}: ")));
            }
            if needs_discard {
                let cp = kernel.checkpoint();
                kernel.discard_temporary(cp);
            }
            decl_count += 1;
            if diag_basic {
                diag::declaration_end(None, kernel.checkpoint());
            }
        }
    }
    // Freeing the many small allocations takes a while.
    std::thread::spawn(move || drop(all_chunks));
    diag::read_bytes(file_len as usize, cur_line as u64);
    drop(load_span);
    let t5 = Instant::now();
    if timing {
        eprintln!(
            "[aitp load_timing] total={:.3}s | probe={:.3}s scan_direct={:.3}s unmap={:.3}s | names={:.3}s | levels+us={:.3}s | patch+ind={:.3}s (own={:.3}s lazy={}/{}) | decls={:.3}s (ind={:.3}s pre={:.3}s/{n_ind_pre} fall={n_ind_fall} grp={n_ind_grp})",
            (t5 - t0).as_secs_f64(),
            (t_probe - t0).as_secs_f64(),
            (t_unmap0 - t_probe).as_secs_f64(),
            (t_unmap1 - t_unmap0).as_secs_f64(),
            (t2 - t1).as_secs_f64(),
            (t3 - t2).as_secs_f64(),
            (t4 - t3).as_secs_f64(),
            (t_own_end - t_own).as_secs_f64(),
            ndjson_ctx.as_ref().map_or(0, |c| c.rank().owned_count()),
            total_ie,
            (t5 - t4).as_secs_f64(),
            dur_ind.as_secs_f64(),
            dur_ind_pre.as_secs_f64(),
        );
    }
    Ok(Some(decl_count))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn temp_file_with(contents: &str) -> (std::path::PathBuf, File, u64) {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "aitp-parallel-test-{}-{id}.ndjson",
            std::process::id()
        ));
        {
            let mut f = File::create(&path).unwrap();
            f.write_all(contents.as_bytes()).unwrap();
        }
        let f = File::open(&path).unwrap();
        let len = f.metadata().unwrap().len();
        (path, f, len)
    }

    #[test]
    fn parallel_loader_handles_valid_export_and_checks() {
        let data = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"idP\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
            "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1},\"ie\":2}\n",
            "{\"bvar\":0,\"ie\":3}\n",
            "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1}}\n",
            "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":2,\"value\":4}}\n",
        );
        let (path, file, len) = temp_file_with(data);
        let mut kernel = Kernel::default();
        kernel.disable_arena_index();
        kernel.defer_checks();
        let count = load_parallel_file(&file, len, &mut kernel, 2)
            .expect("valid export should load")
            .expect("valid export should use parallel fast path");
        assert_eq!(count, 2);
        let tasks = kernel.take_tasks();
        assert!(crate::scheduler::check_parallel(&mut kernel, tasks, 2).is_none());
        let _ = std::fs::remove_file(path);
    }

    #[test]
    fn parallel_loader_decodes_lazy_proof_blocks() {
        let data = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"idP\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"idP2\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"bad\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
            "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1},\"ie\":2}\n",
            "{\"bvar\":0,\"ie\":3}\n",
            "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1}}\n",
            "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":2,\"value\":4}}\n",
            // A proof sharing `ie 3` with nothing later, and an `app` record.
            "{\"bvar\":0,\"ie\":5}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":1}}\n",
            "{\"app\":{\"arg\":2,\"fn\":6},\"ie\":7}\n",
            "{\"ie\":8,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":1}}\n",
            "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":2,\"value\":8}}\n",
        );
        let bad = data.replace(
            "\"name\":4,\"type\":2,\"value\":8",
            "\"name\":4,\"type\":2,\"value\":7",
        );
        for (text, ok) in [(data.to_string(), true), (bad, false)] {
            let (path, file, len) = temp_file_with(&text);
            let mut kernel = Kernel::default();
            kernel.disable_arena_index();
            kernel.defer_checks();
            let count = load_parallel_file_with(&file, len, &mut kernel, 2, true, false)
                .expect("export should load")
                .expect("export should use parallel fast path");
            assert_eq!(count, 3);
            let tasks = kernel.take_tasks();
            assert_eq!(crate::scheduler::check_parallel(&mut kernel, tasks, 2).is_none(), ok);
            let _ = std::fs::remove_file(path);
        }
    }

    #[test]
    fn parallel_loader_handles_many_def_level_params() {
        let mut data = String::from("{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n");
        let n_params = 70u32;
        for i in 1..=n_params {
            data.push_str(&format!("{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"u{i}\"}}}}\n"));
        }
        let def_name = n_params + 1;
        data.push_str(&format!(
            "{{\"in\":{def_name},\"str\":{{\"pre\":0,\"str\":\"manyParamsDef\"}}}}\n"
        ));
        data.push_str("{\"ie\":0,\"sort\":0}\n");
        data.push_str("{\"ie\":1,\"sort\":0}\n");
        let lps = (1..=n_params)
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        data.push_str(&format!(
            "{{\"def\":{{\"all\":[{def_name}],\"hints\":{{\"regular\":9}},\"levelParams\":[{lps}],\"name\":{def_name},\"safety\":\"safe\",\"type\":1,\"value\":0}}}}\n"
        ));
        let (path, file, len) = temp_file_with(&data);
        let mut kernel = Kernel::default();
        kernel.disable_arena_index();
        kernel.defer_checks();
        let count = load_parallel_file(&file, len, &mut kernel, 2)
            .expect("export should load")
            .expect("def with >= 64 levelParams must stay on parallel fast path");
        assert_eq!(count, 1);
        let _ = std::fs::remove_file(path);
    }

    /// An input of several chunks with lines longer than the room before a
    /// block and longer than a block, read mapped and in blocks.
    #[test]
    fn blocks_read_as_the_mapping_does() {
        use crate::reader::direct::{BLOCK, HEAD};
        let mut data = String::from("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n");
        data.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n");
        data.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        data.push_str("{\"ie\":0,\"sort\":0}\n");
        data.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n");
        data.push_str("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n");
        data.push_str("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1},\"ie\":2}\n");
        let (mut ie, mut name, mut theorems) = (3u32, 3u32, 0usize);
        let mut body = 0;
        // Names of these lengths end inside the room, past it, and past a
        // whole block.
        let lengths = [1, HEAD / 2, HEAD + 100, BLOCK + HEAD + 100, 3 * BLOCK];
        while data.len() < (3 << 20) {
            for _ in 0..400 {
                data.push_str(&format!("{{\"bvar\":0,\"ie\":{ie}}}\n"));
                ie += 1;
            }
            if data.len() < (2 << 20) {
                body = ie - 1;
            }
            let text = "n".repeat(lengths[theorems % lengths.len()]);
            data.push_str(&format!("{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"{text}{name}\"}}}}\n"));
            data.push_str(&format!(
                "{{\"ie\":{ie},\"lam\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":2,\"type\":1}}}}\n",
                ie - 1
            ));
            data.push_str(&format!(
                "{{\"thm\":{{\"all\":[{name}],\"levelParams\":[],\"name\":{name},\"type\":2,\"value\":{ie}}}}}\n"
            ));
            ie += 1;
            name += 1;
            theorems += 1;
        }
        // The last line without its newline.
        data.pop();
        let (path, file, len) = temp_file_with(&data);
        let mut read = Vec::new();
        for blocks in [false, true] {
            let mut kernel = Kernel::default();
            kernel.disable_arena_index();
            kernel.defer_checks();
            let count = load_parallel_file_with(&file, len, &mut kernel, 3, false, blocks)
                .expect("export should load")
                .expect("export should use parallel fast path");
            assert_eq!(count, theorems + 1, "blocks: {blocks}");
            let tasks = kernel.take_tasks();
            // The names, whole, and the lines they were read on.
            read.push(tasks.iter().map(|t| (t.name.to_string(), t.line)).collect::<Vec<_>>());
            assert!(crate::scheduler::check_parallel(&mut kernel, tasks, 2).is_none(), "blocks: {blocks}");
        }
        assert_eq!(read[0].len(), theorems + 1);
        assert!(read[0] == read[1]);
        // A proof in the third megabyte whose body is another variable is
        // refused: the blocks are read as they are.
        let bad = data.replacen(
            &format!("{{\"bvar\":0,\"ie\":{body}}}"),
            &format!("{{\"bvar\":1,\"ie\":{body}}}"),
            1,
        );
        assert_ne!(bad, data);
        let (bad_path, bad_file, bad_len) = temp_file_with(&bad);
        let mut kernel = Kernel::default();
        kernel.disable_arena_index();
        kernel.defer_checks();
        let loaded = load_parallel_file_with(&bad_file, bad_len, &mut kernel, 3, false, true);
        let tasks = kernel.take_tasks();
        let refused = !matches!(loaded, Ok(Some(_)))
            || crate::scheduler::check_parallel(&mut kernel, tasks, 2).is_some();
        assert!(refused);
        let _ = std::fs::remove_file(path);
        let _ = std::fs::remove_file(bad_path);
    }

    #[test]
    fn parallel_loader_rejects_forward_ie_reference() {
        let data = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"app\":{\"arg\":1,\"fn\":0},\"ie\":1}\n",
        );
        let (path, file, len) = temp_file_with(data);
        let mut kernel = Kernel::default();
        kernel.disable_arena_index();
        kernel.defer_checks();
        // Forward self-ref `arg: 1` inside `ie: 1` must abort parallel path (`Ok(None)`).
        let res = load_parallel_file(&file, len, &mut kernel, 2).unwrap();
        assert!(res.is_none());
        let _ = std::fs::remove_file(path);
    }

    fn empty_result() -> ChunkScanResult {
        ChunkScanResult {
            chunk: 0,
            ok: true,
            line_start: 0,
            line_count: 0,
            start_line: 0,
            start_ie: 0,
            start_in: 7,
            start_il: 0,
            in_cursor: 7,
            in_end: 9,
            first_il: None,
            last_il: 0,
            patches: Vec::new(),
            us_pool: Vec::new(),
            str_bytes: Vec::new(),
            levels: Vec::new(),
            decls: Vec::new(),
            decl_lp_pool: Vec::new(),
        }
    }

    /// The fast path of name records gives what the general one gives.
    #[test]
    fn name_records_are_read_alike() {
        let mut records = Vec::new();
        for len in 0..70 {
            records.push(format!(r#"{{"in":7,"str":{{"pre":3,"str":"{}"}}}}"#, "x".repeat(len)));
        }
        for text in ["a b", "\u{7f}", "\u{3b1}", "xxxxxxxxxxxxxxxxxxxx\u{3b1}", r"a\n", r#"\""#, "\u{1}"] {
            records.push(format!(r#"{{"in":7,"str":{{"pre":0,"str":"{text}"}}}}"#));
        }
        for (id, pre) in [("7", "7"), ("8", "0"), ("6", "0"), ("07", "0"), ("7", "00"), ("7", "4294967296"), ("0", "0")] {
            records.push(format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"x"}}}}"#));
            for num in ["0", "12", "99999999", "123456789", "4294967295", "4294967296", "01"] {
                records.push(format!(r#"{{"in":{id},"num":{{"i":{num},"pre":{pre}}}}}"#));
                records.push(format!(r#"{{"in":7,"num":{{"i":{num},"pre":4}}}}"#));
            }
        }
        records.push(r#"{"in":7,"str":{"pre":3,"str":"x"},"x":1}"#.into());
        records.push(r#"{"ie":7,"sort":3}"#.into());
        let nodes = crate::arena::interner::TempNodeSlab::new(1);
        let mut taken = 0;
        for record in records {
            let line = format!("{record}\n{}", " ".repeat(200));
            let (buf, end) = (line.as_bytes(), record.len() + 1);
            let run = |fast: bool| {
                let names = RawNameSlab::alloc(9).unwrap();
                let (mut pos, mut bytes, mut out) = (0, b"before".to_vec(), empty_result());
                let done = if fast {
                    unsafe { try_parse_name_hot(buf.as_ptr(), &mut pos, &names, 5, &mut bytes, &mut out) }
                } else {
                    let mut cursor = nodes.writer().seq_cursor(0, 0);
                    let (pool, bytes) = (&mut Vec::new(), &mut bytes);
                    parse_non_pure_streaming(
                        buf, &mut pos, end, 0, pool, &mut cursor, &names, 5, bytes, &mut out,
                    )
                    .map(|()| true)
                };
                let name = names.as_slice()[7];
                let name = (name.parent, name.off_or_num, name.len, name.slab);
                (done, pos, bytes, out.in_cursor, name)
            };
            let fast = run(true);
            if fast.0 != Ok(false) {
                taken += 1;
                let general = run(false);
                assert_eq!(fast.0, general.0, "{record}");
                if fast.0.is_ok() {
                    assert_eq!(fast, general, "{record}");
                }
            }
        }
        #[cfg(target_arch = "x86_64")]
        assert!(taken > 80, "{taken}");
    }

    /// The fast path of constants gives what the general one gives.
    #[test]
    fn constant_records_are_read_alike() {
        let mut records = Vec::new();
        for us in ["", "0", "5,6", "1,2,3,4", "4294967295,1234567890,99999999,1", "1,2,3,4,5"] {
            for id in ["7", "8", "6", "07", "71"] {
                records.push(format!(r#"{{"const":{{"name":3,"us":[{us}]}},"ie":{id}}}"#));
            }
        }
        for us in [",", "1,", "01", "1 ", "4294967296"] {
            records.push(format!(r#"{{"const":{{"name":3,"us":[{us}]}},"ie":7}}"#));
        }
        for name in ["0", "4294967295", "4294967296", "x", ""] {
            records.push(format!(r#"{{"const":{{"name":{name},"us":[1]}},"ie":7}}"#));
        }
        records.push(r#"{"const":{"name":3,"us":[1]},"ie":7} "#.into());
        let nodes = TempNodeSlab::new(9);
        let mut taken = 0;
        for record in records {
            let line = format!("{record}\n{}", " ".repeat(200));
            let (buf, end) = (line.as_bytes(), record.len() + 1);
            let run = |fast: bool| {
                let names = RawNameSlab::alloc(9).unwrap();
                let mut cursor = nodes.writer().seq_cursor(7, 9);
                let (mut pos, mut out) = (0, empty_result());
                out.us_pool.push(9);
                let done = if fast {
                    let id = IdAscii::<false>::new(7);
                    unsafe { try_parse_const_hot(buf.as_ptr(), &mut pos, &mut cursor, &id, &mut out) }
                } else {
                    let (pool, bytes) = (&mut Vec::new(), &mut Vec::new());
                    parse_non_pure_streaming(
                        buf, &mut pos, end, 0, pool, &mut cursor, &names, 5, bytes, &mut out,
                    )
                    .map(|()| true)
                };
                let patches: Vec<_> = out
                    .patches
                    .iter()
                    .map(|p| match p.kind {
                        PatchKind::Const { name, us_off, us_len, in_lim, il_lim } => {
                            (p.ie, name, us_off, us_len, in_lim, il_lim)
                        }
                        _ => panic!("no constant"),
                    })
                    .collect();
                (done, pos, cursor.index(), patches, out.us_pool)
            };
            let fast = run(true);
            if fast.0 == Ok(false) {
                assert!(fast.3.is_empty() && fast.4 == [9], "{record}");
            } else {
                taken += 1;
                assert_eq!(fast, run(false), "{record}");
            }
        }
        assert_eq!(taken, 7);
    }

    #[test]
    fn hot_numbers_match_std() {
        let read = |text: &str, after: &str| {
            let line = format!("{text}{after}{}", " ".repeat(32));
            let mut pos = 0;
            let number = unsafe { parse_u32_hot(line.as_ptr(), &mut pos) }.map(|n| (n, pos));
            let mut skipped = 0;
            let skips = unsafe { skip_u32_hot(line.as_ptr(), &mut skipped) };
            if number.is_some() || text.len() < 10 {
                assert_eq!(skips.then_some(skipped), number.map(|(_, end)| end), "{text}");
            }
            number
        };
        let numbers = (0..10).flat_map(|k| {
            let ten = 10u64.pow(k);
            [ten - 1, ten, ten + 1, 7 * ten, 123_456_789 % ten, 9_876_543_210 % ten]
        });
        for n in numbers.chain([u64::from(u32::MAX), u64::from(u32::MAX) + 1, 9_999_999_999]) {
            let text = n.to_string();
            let want = u32::try_from(n).ok().map(|n| (n, text.len()));
            for after in [",", "}", "]", "\n", "/", ":"] {
                assert_eq!(read(&text, after), want, "{text}{after}");
                assert_eq!(read(&format!("0{text}"), after), None, "0{text}{after}");
            }
        }
        for text in ["", "-1", "x", "/", ":"] {
            assert_eq!(read(text, ","), None, "{text}");
        }
    }

    #[test]
    fn id_text_counts_up() {
        fn check<const WIDE: bool>(id: &IdAscii<WIDE>, n: u32) {
            assert_eq!(id.val, n);
            let turned = n % WIDE_ID * 10 + n / WIDE_ID;
            for m in [n, n + 1, n / 10, turned] {
                let line = format!("{m}}}{}", " ".repeat(16));
                let hit = unsafe { id.matches(line.as_ptr(), 0) } && line.as_bytes()[id.len] == b'}';
                assert_eq!(hit, m == n && (WIDE || n < WIDE_ID), "{m} for {n}");
            }
        }
        fn count<const WIDE: bool>() {
            for start in [0, 95, 8_990, 999_985, 9_999_990, 99_999_970, 111_111_110, 999_999_980] {
                let mut id = IdAscii::<WIDE>::new(start);
                for n in start..start + 2_000 {
                    check(&id, n);
                    check(&IdAscii::<WIDE>::new(n), n);
                    id.bump();
                }
            }
        }
        count::<false>();
        count::<true>();
    }

    #[test]
    fn eight_digits_reads_every_place() {
        for n in (0..100_000_000u32).step_by(98_765).chain([0, 1, 99_999_999, 12_345_678]) {
            let text = format!("{n:08}");
            let x = u64::from_le_bytes(text.as_bytes().try_into().unwrap());
            assert_eq!(eight_digits(x - 0x3030_3030_3030_3030), n);
        }
    }

    #[test]
    fn swar_parse_u32_matches_std() {
        for sample in [
            "0,", "1,", "9}", "10,", "42,", "999}", "12345,", "12345678,", "107037795}\n",
            "999999999,", "4294967295,",
        ] {
            let bytes = format!("{sample}                ");
            let mut p1 = 0;
            let v1 = parse_u32_delim(bytes.as_bytes(), &mut p1).unwrap();
            let mut p2 = 0;
            let v2 = unsafe { parse_u32_hot(bytes.as_ptr(), &mut p2) }.unwrap();
            let expected: u32 = sample
                .trim_end_matches(|c: char| !c.is_ascii_digit())
                .parse()
                .unwrap();
            assert_eq!(v1, expected);
            assert_eq!(v2, expected);
            assert_eq!(p1, p2);
        }
        // Leading zero must be rejected.
        let bad = b"01,             ";
        let mut p = 0;
        assert!(parse_u32_delim(bad, &mut p).is_none());
        assert!(unsafe { parse_u32_hot(bad.as_ptr(), &mut p) }.is_none());
    }
}
