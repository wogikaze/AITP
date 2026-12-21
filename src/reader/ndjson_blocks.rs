//! Lazy proof blocks for NDJSON exports.
//!
//! Most expression records of an export are used by exactly one theorem's
//! proof (std: 6.8M of 9.9M). Such a record is never needed by anything but
//! that proof's check, so it need not live in the shared base arena. This
//! module finds them, keeps them out of the base arena, and decodes them from
//! the file again, into the worker's overlay, when the theorem is checked.
//!
//! A theorem's *segment* is the run of expression ids between the previous
//! declaration record and the theorem's own record. An expression is
//! *owned* by the theorem when it lies in that segment and every reference to
//! it comes from the theorem's value or from other owned expressions;
//! lean4export writes every expression just before its first use, so all of
//! a proof's private expressions sit in its segment. Every other expression
//! is *shared* and is copied, densely renumbered, into the base arena.
//!
//! Ownership is decided on a temporary table of all nodes:
//! 1. every reference that leaves its segment, and every declaration's
//!    reference except a theorem's value, marks its target shared;
//! 2. inside each theorem segment, from the highest id down, a node reached
//!    only from the value or from owned nodes is owned; the children of a
//!    shared node are marked shared.
//!
//! An owned node is only ever referenced by owned nodes of the same segment,
//! so a shared node's children are all shared and keep a dense id.

use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::{ArenaNodeWriter, TempNodeSlab},
        level::{Levels, Univ},
        lit::{ByteArrayLit, NatLit, StrLit},
        name::Name,
    },
    error::{Error, Result},
    kernel::Kernel,
    reader::export::{Scanned, ScannedExpr, scan_into},
};
use crate::reader::json::{self, Value};
use std::{
    cell::RefCell,
    sync::atomic::{AtomicU8, AtomicU64, AtomicUsize, Ordering},
};

/// A theorem's proof block: the file bytes from the previous declaration
/// record up to the theorem's record, and the expression ids they define.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NdjsonBlock {
    pub(crate) offset: u64,
    pub(crate) len: u32,
    pub(crate) first_ie: u32,
    pub(crate) value_ie: u32,
}

/// One declaration's segment `[start, end)` of expression ids and, for a
/// theorem whose value lies inside it, the value's id.
#[derive(Clone, Copy)]
pub(crate) struct Segment {
    pub(crate) start: u32,
    pub(crate) end: u32,
    pub(crate) value: Option<u32>,
}

/// Which expression ids are shared, and the dense base-arena index of each.
pub(crate) struct SharedRank {
    bits: Vec<u64>,
    cum: Vec<u32>,
    len: usize,
    count: usize,
}

impl SharedRank {
    #[inline(always)]
    pub(crate) fn is_shared(&self, ie: u32) -> bool {
        let i = ie as usize;
        i < self.len && (self.bits[i >> 6] >> (i & 63)) & 1 != 0
    }

    /// The base-arena index of a shared id.
    #[inline(always)]
    fn rank(&self, ie: u32) -> u32 {
        let i = ie as usize;
        let w = i >> 6;
        let below = self.bits[w] & ((1u64 << (i & 63)) - 1);
        self.cum[w] + below.count_ones()
    }

    /// The base-arena expression of a shared id (`None` when owned or out of range).
    #[inline(always)]
    pub(crate) fn expr(&self, ie: u32) -> Option<ExprId> {
        if self.is_shared(ie) {
            ExprId::from_raw(self.rank(ie) + 1)
        } else {
            None
        }
    }

    /// The base-arena index (as a raw export id) of a shared id.
    #[inline(always)]
    pub(crate) fn index(&self, ie: u32) -> Option<u32> {
        if self.is_shared(ie) {
            Some(self.rank(ie))
        } else {
            None
        }
    }

    pub(crate) fn shared_count(&self) -> usize {
        self.count
    }

    pub(crate) fn owned_count(&self) -> usize {
        self.len - self.count
    }
}

#[inline(always)]
fn set_bit(bits: &[AtomicU64], i: u32) {
    let i = i as usize;
    bits[i >> 6].fetch_or(1u64 << (i & 63), Ordering::Relaxed);
}

#[inline(always)]
fn get_bit(bits: &[AtomicU64], i: u32) -> bool {
    let i = i as usize;
    (bits[i >> 6].load(Ordering::Relaxed) >> (i & 63)) & 1 != 0
}

#[inline(always)]
fn children(node: Node, mut f: impl FnMut(u32)) {
    match node {
        Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
            f(a.raw() - 1);
            f(b.raw() - 1);
        }
        Node::Let(a, b, c) => {
            f(a.raw() - 1);
            f(b.raw() - 1);
            f(c.raw() - 1);
        }
        Node::Proj(_, _, a) => f(a.raw() - 1),
        _ => {}
    }
}

/// Run `body(i)` for every `i < n` on `workers` threads, in batches of `batch`.
fn par_for(n: usize, workers: usize, batch: usize, body: impl Fn(usize) + Sync) {
    let next = AtomicUsize::new(0);
    let body = &body;
    let next = &next;
    std::thread::scope(|scope| {
        for _ in 0..workers.min(n.div_ceil(batch)).max(1) {
            scope.spawn(move || {
                crate::sampler::register();
                loop {
                    let lo = next.fetch_add(batch, Ordering::Relaxed);
                    if lo >= n {
                        break;
                    }
                    for i in lo..(lo + batch).min(n) {
                        body(i);
                    }
                }
            });
        }
    });
}

/// Decide which of the `total` nodes in `slab` are shared.
///
/// `segments` must cover `[0, total)` in order; `roots` are the expression
/// ids referenced by declarations other than as a lazily checked theorem
/// value.
pub(crate) fn analyze(
    slab: &TempNodeSlab,
    total: usize,
    segments: &[Segment],
    roots: &[u32],
    workers: usize,
) -> SharedRank {
    let words = total.div_ceil(64) + 1;
    let shared: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
    let valued: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
    for &r in roots {
        if (r as usize) < total {
            set_bit(&shared, r);
        }
    }
    for seg in segments {
        if let Some(v) = seg.value {
            set_bit(&valued, v);
        }
    }
    // 1. References that leave their segment.
    par_for(segments.len(), workers, 64, |s| {
        let seg = segments[s];
        for e in seg.start..seg.end {
            let node = unsafe { slab.get(e as usize) };
            children(node, |c| {
                if c < seg.start {
                    set_bit(&shared, c);
                }
            });
        }
    });
    // 2. Propagate inside each theorem segment, highest id first.
    par_for(segments.len(), workers, 64, |s| {
        let seg = segments[s];
        if seg.value.is_none() {
            return;
        }
        for e in (seg.start..seg.end).rev() {
            let owned = get_bit(&valued, e) && !get_bit(&shared, e);
            let node = unsafe { slab.get(e as usize) };
            children(node, |c| {
                if c >= seg.start {
                    set_bit(if owned { &valued } else { &shared }, c);
                }
            });
        }
    });
    let mut bits: Vec<u64> = shared
        .iter()
        .zip(&valued)
        .map(|(s, v)| s.load(Ordering::Relaxed) | !v.load(Ordering::Relaxed))
        .collect();
    // Clear the bits past `total`.
    let tail = total & 63;
    let last = total >> 6;
    if tail != 0 {
        bits[last] &= (1u64 << tail) - 1;
    } else {
        bits[last] = 0;
    }
    for w in bits.iter_mut().skip(last + 1) {
        *w = 0;
    }
    let mut cum = Vec::with_capacity(bits.len());
    let mut acc = 0u32;
    for &w in &bits {
        cum.push(acc);
        acc += w.count_ones();
    }
    SharedRank {
        bits,
        cum,
        len: total,
        count: acc as usize,
    }
}

/// Copy the shared nodes of `slab` densely through `writer`, renumbering
/// their children. Returns `false` if a shared node references an owned one
/// (which the analysis rules out).
pub(crate) fn compact(
    slab: &TempNodeSlab,
    rank: &SharedRank,
    writer: ArenaNodeWriter,
    workers: usize,
) -> bool {
    let ok = AtomicU8::new(1);
    let words = rank.len.div_ceil(64);
    par_for(words, workers, 1024, |w| {
        let mut bits = rank.bits[w];
        let mut dst = rank.cum[w] as usize;
        while bits != 0 {
            let e = (w << 6) as u32 + bits.trailing_zeros();
            bits &= bits - 1;
            let map = |id: ExprId| -> ExprId {
                match rank.expr(id.raw() - 1) {
                    Some(x) => x,
                    None => {
                        ok.store(0, Ordering::Relaxed);
                        id
                    }
                }
            };
            let node = match unsafe { slab.get(e as usize) } {
                Node::App(a, b) => Node::App(map(a), map(b)),
                Node::Lam(a, b) => Node::Lam(map(a), map(b)),
                Node::Pi(a, b) => Node::Pi(map(a), map(b)),
                Node::Let(a, b, c) => Node::Let(map(a), map(b), map(c)),
                Node::Proj(n, i, a) => Node::Proj(n, i, map(a)),
                other => other,
            };
            unsafe { writer.write_one(dst, node) };
            dst += 1;
        }
    });
    ok.load(Ordering::Relaxed) != 0
}

/// Push every expression id referenced by an `inductive` record (the
/// `type` and `rhs` fields) to `out`.
pub(crate) fn inductive_expr_refs(data: &Value, out: &mut Vec<u32>) {
    match data {
        Value::Object(map) => {
            for (k, v) in map.iter() {
                if (k == "type" || k == "rhs")
                    && let Some(n) = v.as_u64()
                {
                    out.push(u32::try_from(n).unwrap_or(u32::MAX));
                } else {
                    inductive_expr_refs(v, out);
                }
            }
        }
        Value::Array(items) => {
            for v in items {
                inductive_expr_refs(v, out);
            }
        }
        _ => {}
    }
}

/// Shared read-only state for decoding NDJSON proof blocks on workers.
pub(crate) struct NdjsonProofContext {
    file: std::fs::File,
    rank: SharedRank,
    names: Vec<Name>,
    levels: Vec<Univ>,
    single_levels: Vec<Levels>,
    /// Sorted by `Name`.
    blocks: Vec<(Name, NdjsonBlock)>,
}

struct Scratch {
    buf: Vec<u8>,
    local: Vec<Option<ExprId>>,
    pool: Vec<u64>,
    univs: Vec<Univ>,
}

thread_local! {
    static SCRATCH: RefCell<Scratch> = const {
        RefCell::new(Scratch {
            buf: Vec::new(),
            local: Vec::new(),
            pool: Vec::new(),
            univs: Vec::new(),
        })
    };
}

fn invalid(msg: impl Into<String>) -> Error {
    Error::new(msg.into())
}

/// How a record line is treated while walking a proof block.
enum LineKind {
    Skip,
    Expr,
}

#[inline]
fn classify(line: &[u8], pool: &mut Vec<u64>) -> LineKind {
    if line.len() < 4 || line[0] != b'{' || line[1] != b'"' {
        if line.iter().all(u8::is_ascii_whitespace) {
            return LineKind::Skip;
        }
        return classify_slow(line, pool);
    }
    match line[2] {
        b'a' if line.starts_with(b"{\"app\"") => LineKind::Expr,
        b'b' if line.starts_with(b"{\"bvar\"") => LineKind::Expr,
        b'c' if line.starts_with(b"{\"const\"") => LineKind::Expr,
        b'f' if line.starts_with(b"{\"forallE\"") => LineKind::Expr,
        b'i' if line.starts_with(b"{\"ie\"") => LineKind::Expr,
        b'i' if line.starts_with(b"{\"in\"") || line.starts_with(b"{\"il\"") => LineKind::Skip,
        b'i' if line.starts_with(b"{\"inductive\"") => LineKind::Skip,
        b'a' if line.starts_with(b"{\"axiom\"") => LineKind::Skip,
        b'd' if line.starts_with(b"{\"def\"") => LineKind::Skip,
        b'o' if line.starts_with(b"{\"opaque\"") => LineKind::Skip,
        b'q' if line.starts_with(b"{\"quot\"") => LineKind::Skip,
        b't' if line.starts_with(b"{\"thm\"") => LineKind::Skip,
        _ => classify_slow(line, pool),
    }
}

#[cold]
fn classify_slow(line: &[u8], pool: &mut Vec<u64>) -> LineKind {
    pool.clear();
    match scan_into(line, pool) {
        Some(Scanned::Expr(..)) => LineKind::Expr,
        Some(_) => LineKind::Skip,
        None => match json::from_slice(line) {
            Ok(Value::Object(map)) if map.contains_key("ie") => LineKind::Expr,
            _ => LineKind::Skip,
        },
    }
}

fn parse_nat(digits: &[u8]) -> Result<NatLit> {
    if !digits.is_empty() && digits.len() <= 18 && digits.iter().all(u8::is_ascii_digit) {
        let mut val = 0u64;
        for &b in digits {
            val = val * 10 + u64::from(b - b'0');
        }
        return Ok(NatLit::from_u64(val));
    }
    let s = std::str::from_utf8(digits).map_err(|_| invalid("invalid natural literal"))?;
    let big = s
        .parse::<num_bigint::BigUint>()
        .map_err(|_| invalid("invalid natural literal"))?;
    Ok(NatLit::from_big(big))
}

impl NdjsonProofContext {
    pub(crate) fn new(
        file: std::fs::File,
        rank: SharedRank,
        names: Vec<Name>,
        levels: Vec<Univ>,
        single_levels: Vec<Levels>,
        mut blocks: Vec<(Name, NdjsonBlock)>,
    ) -> Self {
        blocks.sort_unstable_by_key(|&(name, _)| name.raw());
        blocks.shrink_to_fit();
        Self {
            file,
            rank,
            names,
            levels,
            single_levels,
            blocks,
        }
    }

    pub(crate) fn names(&self) -> &[Name] {
        &self.names
    }

    pub(crate) fn rank(&self) -> &SharedRank {
        &self.rank
    }

    #[inline]
    pub(crate) fn block_for(&self, name: &Name) -> Option<NdjsonBlock> {
        let target = name.raw();
        self.blocks
            .binary_search_by_key(&target, |&(n, _)| n.raw())
            .ok()
            .map(|idx| self.blocks[idx].1)
    }

    /// Decode a theorem's proof block into `kernel`'s arena and return the
    /// proof term.
    pub(crate) fn decode_block(&self, block: NdjsonBlock, kernel: &mut Kernel) -> Result<ExprId> {
        let mut scratch = SCRATCH.with(|cell| {
            let mut guard = cell.borrow_mut();
            std::mem::replace(
                &mut *guard,
                Scratch {
                    buf: Vec::new(),
                    local: Vec::new(),
                    pool: Vec::new(),
                    univs: Vec::new(),
                },
            )
        });
        let result = self.decode_into(block, kernel, &mut scratch);
        SCRATCH.with(|cell| *cell.borrow_mut() = scratch);
        result
    }

    fn decode_into(
        &self,
        block: NdjsonBlock,
        kernel: &mut Kernel,
        scratch: &mut Scratch,
    ) -> Result<ExprId> {
        use std::os::unix::fs::FileExt;
        let Scratch {
            buf,
            local,
            pool,
            univs,
        } = scratch;
        let len = block.len as usize;
        buf.clear();
        buf.resize(len, 0);
        self.file
            .read_exact_at(buf, block.offset)
            .map_err(|e| invalid(format!("reading proof block failed: {e}")))?;
        let first = block.first_ie;
        let count = (block.value_ie - first) as usize + 1;
        local.clear();
        local.resize(count, None);
        let rank = &self.rank;

        let mut ie = first;
        let mut pos = 0usize;
        while pos < len && ie <= block.value_ie {
            let rel = crate::reader::simd::find_newline(&buf[pos..]).unwrap_or(len - pos);
            let mut line = &buf[pos..pos + rel];
            pos += rel + 1;
            if let [rest @ .., b'\r'] = line {
                line = rest;
            }
            if let LineKind::Skip = classify(line, pool) {
                continue;
            }
            let id = ie;
            ie += 1;
            if rank.is_shared(id) {
                continue;
            }
            let child = |c: u32| -> Result<ExprId> {
                if c >= id {
                    return Err(invalid(format!("forward reference to expression {c}")));
                }
                if c >= first && !rank.is_shared(c) {
                    return local[(c - first) as usize]
                        .ok_or_else(|| invalid(format!("unknown expression {c}")));
                }
                rank.expr(c)
                    .ok_or_else(|| invalid(format!("unknown expression {c}")))
            };
            let name = |n: u32| -> Result<Name> {
                self.names
                    .get(n as usize)
                    .copied()
                    .ok_or_else(|| invalid(format!("unknown name {n}")))
            };
            let level = |l: u32| -> Result<Univ> {
                self.levels
                    .get(l as usize)
                    .copied()
                    .ok_or_else(|| invalid(format!("unknown level {l}")))
            };
            if let Some((eid, shape, x, y)) = crate::reader::parallel_ndjson::parse_pure_line(line) {
                if eid != id {
                    return Err(invalid(format!("expected expression {id}, found {eid}")));
                }
                let (x, y) = (child(x)?, child(y)?);
                let node = match shape {
                    Node::App(..) => Node::App(x, y),
                    Node::Lam(..) => Node::Lam(x, y),
                    _ => Node::Pi(x, y),
                };
                local[(id - first) as usize] = Some(kernel.push_unshared_expr(node));
                continue;
            }
            pool.clear();
            let node = match scan_into(line, pool) {
                Some(Scanned::Expr(eid, expr)) => {
                    if eid != id {
                        return Err(invalid(format!("expected expression {id}, found {eid}")));
                    }
                    match expr {
                        ScannedExpr::App(f, a) => Node::App(child(f)?, child(a)?),
                        ScannedExpr::Lam(t, b) => Node::Lam(child(t)?, child(b)?),
                        ScannedExpr::Pi(t, b) => Node::Pi(child(t)?, child(b)?),
                        ScannedExpr::Let(t, v, b) => Node::Let(child(t)?, child(v)?, child(b)?),
                        ScannedExpr::Bvar(n) => Node::Bvar(n as usize),
                        ScannedExpr::Sort(l) => Node::Sort(level(l)?),
                        ScannedExpr::Const(n, off, ulen) => {
                            let us = &pool[off as usize..off as usize + ulen as usize];
                            let levels = match us.len() {
                                0 => Levels::EMPTY,
                                1 => {
                                    let u = usize::try_from(us[0]).unwrap_or(usize::MAX);
                                    *self
                                        .single_levels
                                        .get(u)
                                        .ok_or_else(|| invalid(format!("unknown level {u}")))?
                                }
                                _ => {
                                    univs.clear();
                                    for &u in us {
                                        univs.push(level(u32::try_from(u).unwrap_or(u32::MAX))?);
                                    }
                                    Levels::from_univs(univs)
                                }
                            };
                            Node::Const(name(n)?, levels)
                        }
                        ScannedExpr::Proj(tn, idx, st) => Node::Proj(name(tn)?, idx, child(st)?),
                        ScannedExpr::Nat(off, nlen) => {
                            Node::Nat(parse_nat(&line[off as usize..(off + nlen) as usize])?)
                        }
                        ScannedExpr::Str(off, slen) => {
                            let bytes = &line[off as usize..(off + slen) as usize];
                            let s = std::str::from_utf8(bytes)
                                .map_err(|_| invalid("invalid UTF-8 in string literal"))?;
                            Node::String(StrLit::new(s))
                        }
                        ScannedExpr::ByteArray(off, slen) => {
                            let bytes = &line[off as usize..(off + slen) as usize];
                            let s = std::str::from_utf8(bytes)
                                .map_err(|_| invalid("invalid UTF-8 in byte array literal"))?;
                            let lit = ByteArrayLit::from_hex(s)
                                .ok_or_else(|| invalid("invalid byte array hex literal"))?;
                            Node::ByteArray(lit)
                        }
                    }
                }
                Some(_) => return Err(invalid("expected an expression record")),
                None => {
                    let val: Value = json::from_slice(line)
                        .map_err(|e| invalid(format!("invalid record: {e}")))?;
                    let obj = val.as_object().ok_or_else(|| invalid("invalid record"))?;
                    let eid = obj.get("ie").and_then(Value::as_u64);
                    if obj.len() == 2 && eid == Some(u64::from(id)) {
                        if let Some(s) = obj.get("strVal").and_then(Value::as_str) {
                            Node::String(StrLit::new(s))
                        } else if let Some(s) = obj.get("byteArrayVal").and_then(Value::as_str) {
                            let lit = ByteArrayLit::from_hex(s)
                                .ok_or_else(|| invalid("invalid byte array hex literal"))?;
                            Node::ByteArray(lit)
                        } else {
                            return Err(invalid("invalid expression record"));
                        }
                    } else {
                        return Err(invalid("invalid expression record"));
                    }
                }
            };
            local[(id - first) as usize] = Some(kernel.push_unshared_expr(node));
        }
        local[count - 1].ok_or_else(|| invalid("proof block without a value"))
    }
}

#[cfg(feature = "attribution")]
impl NdjsonProofContext {
    pub(crate) fn profile_memory(&self) -> serde_json::Value {
        use crate::attribution::vector as info;
        serde_json::json!({
            "names":info(&self.names),
            "levels":info(&self.levels),
            "single_levels":info(&self.single_levels),
            "blocks":info(&self.blocks),
            "rank.bits":info(&self.rank.bits),
            "rank.cum":info(&self.rank.cum),
        })
    }
}
