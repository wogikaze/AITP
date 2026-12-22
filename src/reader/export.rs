use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Levels, Univ},
        name::Name,
    },
    error::{Error, Result},
    kernel::{
        Kernel,
        inductive::{InductiveFlags, SimpleInductive, SimpleRecursor},
    },
};
use crate::reader::json::Value;
use std::collections::HashMap;

/// Values by export index. lean4export numbers records consecutively, so a
/// vector holds them compactly; indices far beyond the current end (which a
/// handcrafted file may use) go to a map instead of a huge allocation.
struct Table<T> {
    dense: Vec<Option<T>>,
    sparse: HashMap<usize, T>,
}

const DENSE_SLACK: usize = 1 << 20;

impl<T: Clone> Table<T> {
    fn with(index: usize, value: T) -> Self {
        let mut table = Self {
            dense: Vec::new(),
            sparse: HashMap::new(),
        };
        table
            .put(index, value)
            .expect("a fresh table has no duplicates");
        table
    }

    fn reserve(&mut self, cap: usize) {
        self.dense.reserve(cap);
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&T> {
        if let Some(Some(value)) = self.dense.get(index) {
            return Some(value);
        }
        if self.sparse.is_empty() {
            None
        } else {
            self.sparse.get(&index)
        }
    }

    #[inline]
    fn put(&mut self, index: usize, value: T) -> Result<()> {
        if index == self.dense.len() && self.sparse.is_empty() {
            self.dense.push(Some(value));
            return Ok(());
        }
        if self.get(index).is_some() {
            return Err(invalid("duplicate export index"));
        }
        if index < self.dense.len() + DENSE_SLACK {
            if index >= self.dense.len() {
                self.dense.resize(index + 1, None);
            }
            self.dense[index] = Some(value);
        } else {
            self.sparse.insert(index, value);
        }
        Ok(())
    }
}

/// Expression table with a zero-allocation piecewise-offset fast path: when
/// the base arena is unindexed and `lean4export` emits consecutive
/// `ie = 0, 1, 2, ...`, each run `(start_ie, delta)` maps `ie -> ExprId(ie + delta)`
/// in O(1) using only a few bytes of RAM even when inline inductives pin extra
/// nodes in the arena (e.g., K-eliminators like `Eq`). Falls back transparently
/// to `Table<ExprId>` if any record breaks sequential order.
struct ExprTable {
    runs: Option<Vec<(u32, u32)>>,
    runs_len: usize,
    table: Table<ExprId>,
}

impl ExprTable {
    fn new(identity: bool) -> Self {
        Self {
            runs: identity.then(|| Vec::with_capacity(16)),
            runs_len: 0,
            table: Table {
                dense: Vec::new(),
                sparse: HashMap::new(),
            },
        }
    }

    fn reserve(&mut self, cap: usize) {
        if self.runs.is_none() {
            self.table.reserve(cap);
        }
    }

    #[inline(always)]
    fn get(&self, index: usize) -> Option<ExprId> {
        if let Some(runs) = &self.runs {
            if index >= self.runs_len {
                return None;
            }
            let idx = index as u32;
            // SAFETY: `runs` is non-empty whenever `runs_len > 0`.
            let last = unsafe { *runs.get_unchecked(runs.len() - 1) };
            if idx >= last.0 {
                return ExprId::from_raw(idx + last.1);
            }
            let pos = runs.partition_point(|&(start, _)| start <= idx) - 1;
            // SAFETY: `runs[0].0 == 0 <= idx`, so `partition_point >= 1`.
            let delta = unsafe { runs.get_unchecked(pos).1 };
            return ExprId::from_raw(idx + delta);
        }
        self.table.get(index).copied()
    }

    #[inline(always)]
    fn put(&mut self, index: usize, value: ExprId) -> Result<()> {
        if let Some(runs) = &mut self.runs {
            let raw = value.raw();
            if index == self.runs_len && raw as usize > index && index < u32::MAX as usize {
                let idx = index as u32;
                let delta = raw - idx;
                if let Some(&(_, last_delta)) = runs.last()
                    && delta == last_delta
                {
                    self.runs_len += 1;
                    return Ok(());
                }
                if runs.len() < 4096 {
                    runs.push((idx, delta));
                    self.runs_len += 1;
                    return Ok(());
                }
            }
            let mut dense = Vec::with_capacity(self.runs_len + 1);
            for w in 0..runs.len() {
                let (start, delta) = runs[w];
                let end = if w + 1 < runs.len() {
                    runs[w + 1].0 as usize
                } else {
                    self.runs_len
                };
                for i in start as usize..end {
                    dense.push(ExprId::from_raw(i as u32 + delta));
                }
            }
            self.table.dense = dense;
            self.runs = None;
        }
        self.table.put(index, value)
    }
}

#[derive(Clone, Copy)]
enum RawNamePart {
    Str { off: u32, len: u32 },
    Num(u64),
}

#[derive(Clone, Copy)]
struct RawName {
    parent: u32,
    part: RawNamePart,
}

/// Lazy name table: stores raw `(parent, component)` records compactly during
/// export loading and only formats + interns a `Name` when a `Const`, `Proj`,
/// `Level::Param`, or declaration actually references it (skipping millions of
/// unused `lam`/`forallE`/`letE` binder names).
struct NameTable {
    resolved: Table<Name>,
    raw_dense: Vec<Option<RawName>>,
    raw_bytes: Vec<u8>,
    name_buf: String,
    resolve_stack: Vec<usize>,
}

#[inline]
fn push_usize_ascii(buf: &mut String, mut n: usize) {
    let mut tmp = [0u8; 20];
    let mut i = tmp.len();
    loop {
        i -= 1;
        tmp[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    // SAFETY: `tmp[i..]` contains only ASCII digits.
    buf.push_str(unsafe { std::str::from_utf8_unchecked(&tmp[i..]) });
}

impl NameTable {
    fn new() -> Self {
        Self {
            resolved: Table::with(0, Name::new("")),
            raw_dense: vec![None],
            raw_bytes: Vec::new(),
            name_buf: String::with_capacity(128),
            resolve_stack: Vec::with_capacity(16),
        }
    }

    fn reserve(&mut self, est_names: usize) {
        self.resolved.reserve(est_names);
        self.raw_dense.reserve(est_names);
        self.raw_bytes.reserve(est_names.saturating_mul(10));
        // Only ~25% of export names are non-binder names that ever get interned.
        Name::reserve((est_names / 4).max(64));
    }

    #[inline]
    fn exists(&self, id: usize) -> bool {
        self.resolved.get(id).is_some()
            || self.raw_dense.get(id).is_some_and(Option::is_some)
    }

    #[inline]
    fn put_raw_str(&mut self, id: usize, parent: usize, part: &str) -> Result<()> {
        if !self.exists(parent) {
            return Err(invalid(format!("unknown export index {parent}")));
        }
        if id == self.raw_dense.len()
            && id == self.resolved.dense.len()
            && self.resolved.sparse.is_empty()
            && let (Ok(parent32), Ok(off), Ok(len)) = (
                u32::try_from(parent),
                u32::try_from(self.raw_bytes.len()),
                u32::try_from(part.len()),
            )
        {
            self.raw_bytes.extend_from_slice(part.as_bytes());
            self.raw_dense.push(Some(RawName {
                parent: parent32,
                part: RawNamePart::Str { off, len },
            }));
            self.resolved.dense.push(None);
            return Ok(());
        }
        if self.exists(id) {
            return Err(invalid("duplicate export index"));
        }
        let parent_name = self.resolve(parent).ok_or_else(|| invalid(format!("unknown export index {parent}")))?;
        self.name_buf.clear();
        self.name_buf.push_str(parent_name.as_str());
        self.name_buf.push('s');
        push_usize_ascii(&mut self.name_buf, part.len());
        self.name_buf.push(':');
        self.name_buf.push_str(part);
        let interned = Name::new(&self.name_buf);
        self.resolved.put(id, interned)
    }

    #[inline]
    fn put_raw_num(&mut self, id: usize, parent: usize, num: u64) -> Result<()> {
        if !self.exists(parent) {
            return Err(invalid(format!("unknown export index {parent}")));
        }
        if id == self.raw_dense.len()
            && id == self.resolved.dense.len()
            && self.resolved.sparse.is_empty()
            && let Ok(parent32) = u32::try_from(parent)
        {
            self.raw_dense.push(Some(RawName {
                parent: parent32,
                part: RawNamePart::Num(num),
            }));
            self.resolved.dense.push(None);
            return Ok(());
        }
        if self.exists(id) {
            return Err(invalid("duplicate export index"));
        }
        let parent_name = self.resolve(parent).ok_or_else(|| invalid(format!("unknown export index {parent}")))?;
        self.name_buf.clear();
        self.name_buf.push_str(parent_name.as_str());
        self.name_buf.push('n');
        push_usize_ascii(&mut self.name_buf, usize::try_from(num).map_err(|_| invalid("index out of range"))?);
        self.name_buf.push(':');
        let interned = Name::new(&self.name_buf);
        self.resolved.put(id, interned)
    }

    #[inline]
    fn resolve(&mut self, id: usize) -> Option<Name> {
        if let Some(&name) = self.resolved.get(id) {
            return Some(name);
        }
        self.resolve_slow(id)
    }

    #[cold]
    fn resolve_slow(&mut self, id: usize) -> Option<Name> {
        self.resolve_stack.clear();
        let mut cur = id;
        let base_name = loop {
            if let Some(&name) = self.resolved.get(cur) {
                break name;
            }
            let raw = (*self.raw_dense.get(cur)?)?;
            self.resolve_stack.push(cur);
            cur = raw.parent as usize;
        };
        self.name_buf.clear();
        self.name_buf.push_str(base_name.as_str());
        for &node_id in self.resolve_stack.iter().rev() {
            let raw = self.raw_dense[node_id].expect("checked above");
            match raw.part {
                RawNamePart::Str { off, len } => {
                    let start = off as usize;
                    let end = start + len as usize;
                    // SAFETY: `raw_bytes` only ever receives bytes from valid `&str`s.
                    let part = unsafe { std::str::from_utf8_unchecked(&self.raw_bytes[start..end]) };
                    self.name_buf.push('s');
                    push_usize_ascii(&mut self.name_buf, part.len());
                    self.name_buf.push(':');
                    self.name_buf.push_str(part);
                }
                RawNamePart::Num(num) => {
                    let n = usize::try_from(num).ok()?;
                    self.name_buf.push('n');
                    push_usize_ascii(&mut self.name_buf, n);
                    self.name_buf.push(':');
                }
            }
            let interned = Name::new(&self.name_buf);
            self.resolved.dense[node_id] = Some(interned);
        }
        self.resolved.dense[id]
    }
}

pub(crate) struct Export {
    names: NameTable,
    levels: Table<Univ>,
    exprs: ExprTable,
    format_v32: bool,
    /// Reusable scratch buffers for zero-allocation fast-path loading.
    u64_buf: Vec<u64>,
    level_buf: Vec<Univ>,
    param_buf: Vec<Name>,
    empty_levels: Levels,
    /// Diagnostics for the declaration being checked.
    declaration: Option<crate::diag::DeclarationStart>,
}

fn invalid(message: impl Into<String>) -> Error {
    Error::new(message.into())
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| invalid("expected an unsigned export index"))
}

fn lookup<T: Clone>(table: &Table<T>, value: &Value) -> Result<T> {
    let id = index(value)?;
    table
        .get(id)
        .cloned()
        .ok_or_else(|| invalid(format!("unknown export index {id}")))
}

fn insert<T: Clone>(table: &mut Table<T>, key: &Value, value: T) -> Result<()> {
    table.put(index(key)?, value)
}

fn indices<T: Clone>(table: &Table<T>, value: &Value) -> Result<Vec<T>> {
    value
        .as_array()
        .ok_or_else(|| invalid("expected an array of export indices"))?
        .iter()
        .map(|key| lookup(table, key))
        .collect()
}

fn lookup_expr(table: &ExprTable, value: &Value) -> Result<ExprId> {
    let id = index(value)?;
    table
        .get(id)
        .ok_or_else(|| invalid(format!("unknown export index {id}")))
}

fn lookup_name(table: &mut NameTable, value: &Value) -> Result<Name> {
    let id = index(value)?;
    table
        .resolve(id)
        .ok_or_else(|| invalid(format!("unknown export index {id}")))
}

fn name_indices(table: &mut NameTable, value: &Value) -> Result<Vec<Name>> {
    value
        .as_array()
        .ok_or_else(|| invalid("expected an array of export indices"))?
        .iter()
        .map(|key| lookup_name(table, key))
        .collect()
}

impl Export {
    pub(crate) fn take_declaration(&mut self) -> Option<crate::diag::DeclarationStart> {
        self.declaration.take()
    }

    pub(crate) fn reserve(&mut self, file_bytes: u64) {
        let est_exprs = usize::try_from(file_bytes / 56).unwrap_or(0).min(1 << 28);
        self.exprs.reserve(est_exprs);
        let est_names = (est_exprs / 20).max(64);
        self.names.reserve(est_names);
        self.levels.reserve((est_exprs / 64).max(32));
    }

    pub(crate) fn is_format_v32(&self) -> bool {
        self.format_v32
    }

    pub(crate) fn new(meta: &Value, identity_exprs: bool) -> Result<Self> {
        let format_v32 = match meta["format"]["version"].as_str() {
            Some("3.1.0") => false,
            Some("3.2.0") => true,
            _ => return Err(invalid("unsupported: lean4export version")),
        };
        Ok(Self {
            names: NameTable::new(),
            levels: Table::with(0, Univ::ZERO),
            exprs: ExprTable::new(identity_exprs),
            format_v32,
            u64_buf: Vec::with_capacity(8),
            level_buf: Vec::with_capacity(8),
            param_buf: Vec::with_capacity(8),
            empty_levels: crate::arena::level::Levels::empty(),
            declaration: None,
        })
    }

    /// Single-pass, zero-allocation fast path for name, level, expression, and
    /// declaration records on `&[u8]`. Returns `None` for anything unusual,
    /// leaving `Export` and `Kernel` untouched so `serde_json` handles it.
    pub(crate) fn scan_and_apply(&mut self, kernel: &mut Kernel, line: &[u8]) -> Option<Result<bool>> {
        self.u64_buf.clear();
        let scanned = scan_into(line, &mut self.u64_buf)?;
        // Borrow `u64_buf` via a temporary swap to satisfy the borrow checker
        // without allocating.
        let pool = std::mem::take(&mut self.u64_buf);
        let res = self.apply(kernel, scanned, line, &pool);
        self.u64_buf = pool;
        res
    }

    /// Issue software prefetches for the child `Entry` cache lines of a future
    /// scanned expression so `Arena::compute_meta` overlaps DRAM misses.
    #[inline(always)]
    pub(crate) fn prefetch_scanned(&self, kernel: &Kernel, record: Scanned) {
        if let Scanned::Expr(_, expr) = record {
            match expr {
                ScannedExpr::App(a, b) | ScannedExpr::Lam(a, b) | ScannedExpr::Pi(a, b) => {
                    if let Some(id) = self.exprs.get(a as usize) {
                        kernel.prefetch_expr(id);
                    }
                    if let Some(id) = self.exprs.get(b as usize) {
                        kernel.prefetch_expr(id);
                    }
                }
                ScannedExpr::Let(t, v, b) => {
                    if let Some(id) = self.exprs.get(t as usize) {
                        kernel.prefetch_expr(id);
                    }
                    if let Some(id) = self.exprs.get(v as usize) {
                        kernel.prefetch_expr(id);
                    }
                    if let Some(id) = self.exprs.get(b as usize) {
                        kernel.prefetch_expr(id);
                    }
                }
                ScannedExpr::Proj(_, _, e) => {
                    if let Some(id) = self.exprs.get(e as usize) {
                        kernel.prefetch_expr(id);
                    }
                }
                _ => {}
            }
        }
    }

    /// Add a scanned record to the tables: `None` if it needs the general
    /// path (which then reports any error). Returns `Some(Ok(true))` when a
    /// declaration was added, `Some(Ok(false))` for name/level/expr records,
    /// and `Some(Err(err))` when the kernel rejected a declaration.
    pub(crate) fn apply(
        &mut self,
        kernel: &mut Kernel,
        record: Scanned,
        line: &[u8],
        u64_pool: &[u64],
    ) -> Option<Result<bool>> {
        let index = |n: u64| usize::try_from(n).ok();
        let expr = |exprs: &ExprTable, n: u32| exprs.get(n as usize);
        let slice_str = |off: u32, len: u32| -> &str {
            let start = off as usize;
            let end = start + len as usize;
            // SAFETY: `scan_into` validated UTF-8 for all recorded string spans.
            unsafe { std::str::from_utf8_unchecked(&line[start..end]) }
        };
        let (id, node) = match record {
            Scanned::Name(id, parent, part) => {
                let id = id as usize;
                let parent = parent as usize;
                let res = match part {
                    Part::Str(off, len) => self.names.put_raw_str(id, parent, slice_str(off, len)),
                    Part::Num(i) => self.names.put_raw_num(id, parent, u64::from(i)),
                };
                if res.is_err() {
                    return None;
                }
                return Some(Ok(false));
            }
            Scanned::Level(id, item) => {
                let id = id as usize;
                let item = match item {
                    ScannedLevel::Succ(a) => Univ::succ(*self.levels.get(a as usize)?),
                    ScannedLevel::Param(n) => Univ::param(self.names.resolve(n as usize)?),
                    ScannedLevel::Max(a, b) => {
                        Univ::max(*self.levels.get(a as usize)?, *self.levels.get(b as usize)?)
                    }
                    ScannedLevel::Imax(a, b) => {
                        Univ::imax(*self.levels.get(a as usize)?, *self.levels.get(b as usize)?)
                    }
                };
                if self.levels.put(id, item).is_err() {
                    return None;
                }
                return Some(Ok(false));
            }
            Scanned::Decl(decl) => {
                let params_from_pool = |names: &mut NameTable,
                                        param_buf: &mut Vec<Name>,
                                        off: u32,
                                        len: u32|
                 -> Option<crate::arena::name::Params> {
                    if len == 0 {
                        return Some(crate::arena::name::Params::EMPTY);
                    }
                    let slice = &u64_pool[off as usize..off as usize + len as usize];
                    param_buf.clear();
                    for &n in slice {
                        param_buf.push(names.resolve(index(n)?)?);
                    }
                    Some(crate::arena::name::Params::from_names(param_buf.as_slice()))
                };
                match decl {
                    ScannedDecl::Thm {
                        name,
                        ty,
                        val,
                        lp_off,
                        lp_len,
                    } => {
                        let name = self.names.resolve(name as usize)?;
                        let ty = self.exprs.get(ty as usize)?;
                        let val = self.exprs.get(val as usize)?;
                        let params = params_from_pool(&mut self.names, &mut self.param_buf, lp_off, u32::from(lp_len))?;
                        if crate::diag::level() >= crate::diag::BASIC {
                            self.declaration = crate::diag::declaration_start(name.as_str(), "theorem");
                        }
                        let _d = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
                        let res = kernel.add_declaration(name, params, ty, Some(val), false, true);
                        return Some(res.map(|()| true));
                    }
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
                        let name = self.names.resolve(name as usize)?;
                        let ty = self.exprs.get(ty as usize)?;
                        let val = self.exprs.get(val as usize)?;
                        let params = params_from_pool(&mut self.names, &mut self.param_buf, lp_off, lp_len)?;
                        if crate::diag::level() >= crate::diag::BASIC {
                            self.declaration = crate::diag::declaration_start(name.as_str(), "definition");
                        }
                        let _d = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
                        let res = match safety {
                            0 => kernel.add_declaration(name, params, ty, Some(val), true, false),
                            1 => kernel.add_untrusted(name, params, ty, Some(val), true),
                            2 => kernel.add_untrusted(name, params, ty, Some(val), false),
                            _ => return None,
                        };
                        if let Err(err) = res {
                            return Some(Err(err));
                        }
                        let height = if raw_h == 0x3FFF_FFFF { u64::MAX } else { u64::from(raw_h) };
                        kernel.set_height(name, height);
                        return Some(Ok(true));
                    }
                    ScannedDecl::Axiom {
                        name,
                        ty,
                        lp_off,
                        lp_len,
                        is_unsafe,
                    } => {
                        let name = self.names.resolve(name as usize)?;
                        let ty = self.exprs.get(ty as usize)?;
                        let params = params_from_pool(&mut self.names, &mut self.param_buf, lp_off, u32::from(lp_len))?;
                        if crate::diag::level() >= crate::diag::BASIC {
                            self.declaration = crate::diag::declaration_start(name.as_str(), "axiom");
                        }
                        let _d = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
                        let res = if is_unsafe {
                            kernel.add_untrusted(name, params, ty, None, true)
                        } else {
                            kernel.add_declaration(name, params, ty, None, false, false)
                        };
                        return Some(res.map(|()| true));
                    }
                    ScannedDecl::Opaque {
                        name,
                        ty,
                        val,
                        lp_off,
                        lp_len,
                    } => {
                        let name = self.names.resolve(name as usize)?;
                        let ty = self.exprs.get(ty as usize)?;
                        let val = self.exprs.get(val as usize)?;
                        let params = params_from_pool(&mut self.names, &mut self.param_buf, lp_off, u32::from(lp_len))?;
                        if crate::diag::level() >= crate::diag::BASIC {
                            self.declaration = crate::diag::declaration_start(name.as_str(), "opaque");
                        }
                        let _d = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
                        let res = kernel.add_declaration(name, params, ty, Some(val), false, false);
                        return Some(res.map(|()| true));
                    }
                    ScannedDecl::Quot {
                        name,
                        ty,
                        lp_off,
                        lp_len,
                        kind,
                    } => {
                        let name = self.names.resolve(name as usize)?;
                        let ty = self.exprs.get(ty as usize)?;
                        let params = params_from_pool(&mut self.names, &mut self.param_buf, lp_off, u32::from(lp_len))?;
                        let kind = match kind {
                            0 => "type",
                            1 => "ctor",
                            2 => "lift",
                            3 => "ind",
                            _ => return None,
                        };
                        if crate::diag::level() >= crate::diag::BASIC {
                            self.declaration = crate::diag::declaration_start(name.as_str(), "quotient");
                        }
                        let _d = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
                        let res = kernel.add_quotient(kind, name, params, ty);
                        return Some(res.map(|()| true));
                    }
                }
            }
            Scanned::Expr(id, node) => (id as usize, node),
        };
        let node = match node {
            ScannedExpr::App(f, a) => Node::App(expr(&self.exprs, f)?, expr(&self.exprs, a)?),
            ScannedExpr::Lam(t, b) => Node::Lam(expr(&self.exprs, t)?, expr(&self.exprs, b)?),
            ScannedExpr::Pi(t, b) => Node::Pi(expr(&self.exprs, t)?, expr(&self.exprs, b)?),
            ScannedExpr::Bvar(n) => Node::Bvar(n as usize),
            ScannedExpr::Sort(l) => Node::Sort(*self.levels.get(l as usize)?),
            ScannedExpr::Const(name, off, len) => {
                let name = self.names.resolve(name as usize)?;
                let levels = if len == 0 {
                    self.empty_levels
                } else {
                    self.level_buf.clear();
                    let us = &u64_pool[off as usize..off as usize + len as usize];
                    for &u in us {
                        self.level_buf.push(*self.levels.get(index(u)?)?);
                    }
                    Levels::from_univs(self.level_buf.as_slice())
                };
                Node::Const(name, levels)
            }
            ScannedExpr::Let(t, v, b) => {
                Node::Let(expr(&self.exprs, t)?, expr(&self.exprs, v)?, expr(&self.exprs, b)?)
            }
            ScannedExpr::Proj(name, idx, e) => Node::Proj(
                self.names.resolve(name as usize)?,
                idx,
                expr(&self.exprs, e)?,
            ),
            ScannedExpr::Nat(off, len) => {
                let digits = slice_str(off, len);
                let term = kernel.lower_nat_literal(digits).ok()?;
                if self.exprs.put(id, term).is_err() {
                    return None;
                }
                return Some(Ok(false));
            }
            ScannedExpr::Str(off, len) => {
                Node::String(crate::arena::lit::StrLit::new(slice_str(off, len)))
            }
            ScannedExpr::ByteArray(off, len) => {
                let lit = crate::arena::lit::ByteArrayLit::from_hex(slice_str(off, len))?;
                Node::ByteArray(lit)
            }
        };
        let term = kernel.intern(node);
        if self.exprs.put(id, term).is_err() {
            return None;
        }
        Some(Ok(false))
    }

    pub(crate) fn record(&mut self, kernel: &mut Kernel, value: Value) -> Result<bool> {
        let fields = value
            .as_object()
            .ok_or_else(|| invalid("expected an export record"))?;
        let mut payloads = fields
            .iter()
            .filter(|(key, _)| !matches!(key.as_str(), "in" | "il" | "ie"));
        let (tag, data) = payloads
            .next()
            .ok_or_else(|| invalid("missing export record payload"))?;
        if payloads.next().is_some() {
            return Err(invalid("multiple export record payloads"));
        }
        let _build =
            (fields.contains_key("ie") || fields.contains_key("in") || fields.contains_key("il"))
                .then(|| crate::diag::enter(crate::diag::Phase::Build, 0, 0));
        if let Some(id) = fields.get("in") {
            let id = index(id)?;
            let parent = index(&data["pre"])?;
            // Preserve the distinction between string and numeral components.
            match tag.as_str() {
                "str" => {
                    let part = data["str"]
                        .as_str()
                        .ok_or_else(|| invalid("invalid string name component"))?;
                    self.names.put_raw_str(id, parent, part)?;
                }
                "num" => {
                    let part = data["i"]
                        .as_u64()
                        .ok_or_else(|| invalid("expected an unsigned export index"))?;
                    self.names.put_raw_num(id, parent, part)?;
                }
                _ => return Err(invalid(format!("unsupported: name record {tag}"))),
            }
        } else if let Some(id) = fields.get("il") {
            let item = match tag.as_str() {
                "succ" => Univ::succ(lookup(&self.levels, data)?),
                "param" => Univ::param(lookup_name(&mut self.names, data)?),
                "max" => Univ::max(lookup(&self.levels, &data[0])?, lookup(&self.levels, &data[1])?),
                "imax" => Univ::imax(lookup(&self.levels, &data[0])?, lookup(&self.levels, &data[1])?),
                _ => return Err(invalid(format!("unsupported: level record {tag}"))),
            };
            insert(&mut self.levels, id, item)?;
        } else if let Some(id) = fields.get("ie") {
            let id_idx = index(id)?;
            let node = match tag.as_str() {
                "proj" => Node::Proj(
                    lookup_name(&mut self.names, &data["typeName"])?,
                    u32::try_from(index(&data["idx"])?)
                        .map_err(|_| invalid("projection index out of range"))?,
                    lookup_expr(&self.exprs, &data["struct"])?,
                ),
                "bvar" => Node::Bvar(index(data)?),
                "natVal" => {
                    let value = data
                        .as_str()
                        .ok_or_else(|| invalid("expected a natural literal string"))?;
                    let term = kernel.lower_nat_literal(value)?;
                    self.exprs.put(id_idx, term)?;
                    return Ok(false);
                }
                "strVal" => Node::String(crate::arena::lit::StrLit::new(
                    data.as_str()
                        .ok_or_else(|| invalid("expected string literal"))?,
                )),
                "byteArrayVal" => {
                    let hex = data
                        .as_str()
                        .ok_or_else(|| invalid("expected byte array hex string"))?;
                    let lit = crate::arena::lit::ByteArrayLit::from_hex(hex)
                        .ok_or_else(|| invalid("invalid byte array hex literal"))?;
                    Node::ByteArray(lit)
                }
                "sort" => Node::Sort(lookup(&self.levels, data)?),
                "const" => {
                    let us = indices(&self.levels, &data["us"])?;
                    Node::Const(lookup_name(&mut self.names, &data["name"])?, Levels::from_univs(&us))
                }
                "app" => Node::App(lookup_expr(&self.exprs, &data["fn"])?, lookup_expr(&self.exprs, &data["arg"])?),
                "lam" => Node::Lam(lookup_expr(&self.exprs, &data["type"])?, lookup_expr(&self.exprs, &data["body"])?),
                "forallE" => Node::Pi(lookup_expr(&self.exprs, &data["type"])?, lookup_expr(&self.exprs, &data["body"])?),
                "letE" => Node::Let(
                    lookup_expr(&self.exprs, &data["type"])?,
                    lookup_expr(&self.exprs, &data["value"])?,
                    lookup_expr(&self.exprs, &data["body"])?,
                ),
                _ => return Err(invalid(format!("unsupported: expression record {tag}"))),
            };
            let intern = crate::diag::enter(crate::diag::Phase::Intern, 0, 0);
            let term = kernel.intern(node);
            drop(intern);
            self.exprs.put(id_idx, term)?;
        } else {
            if crate::diag::level() >= crate::diag::BASIC {
                let kind = match tag.as_str() {
                    "thm" => "theorem",
                    "def" => "definition",
                    "axiom" => "axiom",
                    "opaque" => "opaque",
                    "quot" => "quotient",
                    "inductive" => "inductive",
                    _ => "declaration",
                };
                let key = if tag == "inductive" {
                    &data["types"][0]["name"]
                } else {
                    &data["name"]
                };
                let decl_name = lookup_name(&mut self.names, key).map_or("", |name| name.as_str());
                self.declaration = crate::diag::declaration_start(decl_name, kind);
            }
            let _declaration = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
            match tag.as_str() {
                "quot" => {
                    let kind = data["kind"]
                        .as_str()
                        .ok_or_else(|| invalid("missing quotient kind"))?;
                    let qname = lookup_name(&mut self.names, &data["name"])?;
                    let qparams = name_indices(&mut self.names, &data["levelParams"])?;
                    let qty = lookup_expr(&self.exprs, &data["type"])?;
                    kernel.add_quotient(kind, qname, qparams, qty)?;
                    return Ok(true);
                }
                "inductive" => {
                    apply_inductive_value(
                        kernel,
                        data,
                        &mut |id| {
                            self.names
                                .resolve(id)
                                .ok_or_else(|| invalid(format!("unknown export index {id}")))
                        },
                        &|id| {
                            self.exprs
                                .get(id)
                                .ok_or_else(|| invalid(format!("unknown export index {id}")))
                        },
                    )?;
                    return Ok(true);
                }
                "axiom" | "def" | "thm" | "opaque" => {
                    // Like Lean's reader of this format; that of 3.1 took no
                    // notice of other keys.
                    if self.format_v32
                        && tag == "axiom"
                        && let Some((key, _)) = data.as_object().and_then(|data| {
                            data.iter().find(|(key, _)| {
                                !["name", "levelParams", "type", "isUnsafe"].contains(&key.as_str())
                            })
                        })
                    {
                        return Err(invalid(format!("unknown key `{key}` in an axiom")));
                    }
                    let value = if tag == "axiom" {
                        None
                    } else {
                        Some(lookup_expr(&self.exprs, &data["value"])?)
                    };
                    let name = lookup_name(&mut self.names, &data["name"])?;
                    let params = name_indices(&mut self.names, &data["levelParams"])?;
                    let ty = lookup_expr(&self.exprs, &data["type"])?;
                    match (
                        tag.as_str(),
                        data["safety"].as_str(),
                        data["isUnsafe"].as_bool(),
                    ) {
                        ("def", Some("unsafe"), _) | ("axiom", _, Some(true)) => {
                            kernel.add_untrusted(name, params, ty, value, true)?;
                        }
                        ("def", Some("partial"), _) => {
                            kernel.add_untrusted(name, params, ty, value, false)?;
                        }
                        ("def", Some("safe"), _) | ("axiom" | "opaque" | "thm", _, _) => {
                            kernel.add_declaration(
                                name,
                                params,
                                ty,
                                value,
                                tag == "def",
                                tag == "thm",
                            )?;
                        }
                        _ => return Err(invalid("invalid declaration safety")),
                    }
                    if tag == "def" {
                        let height = if data["hints"].as_str() == Some("abbrev") {
                            u64::MAX
                        } else {
                            data["hints"]["regular"].as_u64().unwrap_or(0)
                        };
                        kernel.set_height(name, height);
                    }
                    return Ok(true);
                }
                _ => return Err(invalid(format!("unsupported: declaration record {tag}"))),
            }
        }
        Ok(false)
    }
}

fn resolve_name_val(
    v: &Value,
    resolve_name: &mut dyn FnMut(usize) -> Result<Name>,
) -> Result<Name> {
    resolve_name(index(v)?)
}

fn resolve_names_val(
    v: &Value,
    resolve_name: &mut dyn FnMut(usize) -> Result<Name>,
) -> Result<Vec<Name>> {
    v.as_array()
        .ok_or_else(|| invalid("expected an array of export indices"))?
        .iter()
        .map(|k| resolve_name(index(k)?))
        .collect()
}

fn parse_inductive_flags(ty: &Value, format_v32: bool) -> Result<Option<InductiveFlags>> {
    if !format_v32 {
        return Ok(None);
    }
    let bool_field = |key: &str| {
        ty[key]
            .as_bool()
            .ok_or_else(|| invalid(format!("missing or invalid inductive flag {key}")))
    };
    Ok(Some(InductiveFlags {
        is_impredicative: bool_field("isImpredicative")?,
        is_k: bool_field("isK")?,
        has_projections: bool_field("hasProjections")?,
        has_eta: bool_field("hasEta")?,
        has_large_elim: bool_field("hasLargeElim")?,
    }))
}

pub(crate) fn apply_inductive_value(
    kernel: &mut Kernel,
    data: &Value,
    resolve_name: &mut dyn FnMut(usize) -> Result<Name>,
    resolve_expr: &dyn Fn(usize) -> Result<ExprId>,
) -> Result<()> {
    fn array<'a>(data: &'a Value, key: &str) -> Result<&'a [Value]> {
        data[key]
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| invalid(format!("expected inductive {key} array")))
    }
    let get_expr = |v: &Value| -> Result<ExprId> { resolve_expr(index(v)?) };
    let types = array(data, "types")?;
    if types.len() != 1 || index(&types[0]["numNested"])? != 0 {
        return apply_grouped_inductive_value(kernel, data, resolve_name, resolve_expr);
    }
    let ty = &types[0];
    let ctors = array(data, "ctors")?;
    let num_params = index(&ty["numParams"])?;
    let num_indices = index(&ty["numIndices"])?;
    let type_name = resolve_name_val(&ty["name"], resolve_name)?;
    let type_params = resolve_names_val(&ty["levelParams"], resolve_name)?;
    let is_unsafe = ty["isUnsafe"]
        .as_bool()
        .ok_or_else(|| invalid("invalid enumeration safety flag"))?;
    if resolve_names_val(&ty["all"], resolve_name)? != [type_name] {
        return Err(invalid("invalid enumeration metadata"));
    }
    let mut constructors = Vec::new();
    for (i, ctor) in ctors.iter().enumerate() {
        if ctor["isUnsafe"].as_bool() != Some(is_unsafe)
            || index(&ctor["numParams"])? != num_params
            || index(&ctor["cidx"])? != i
            || resolve_name_val(&ctor["induct"], resolve_name)? != type_name
            || resolve_names_val(&ctor["levelParams"], resolve_name)? != type_params
        {
            return Err(invalid("invalid enumeration constructor metadata"));
        }
        let fields = index(&ctor["numFields"])?;
        constructors.push((
            resolve_name_val(&ctor["name"], resolve_name)?,
            get_expr(&ctor["type"])?,
            fields,
        ));
    }
    if resolve_names_val(&ty["ctors"], resolve_name)?
        .iter()
        .ne(constructors.iter().map(|(name, _, _)| name))
    {
        return Err(invalid("invalid enumeration constructor list"));
    }
    let mut recursors = Vec::new();
    for rec in array(data, "recs")? {
        if rec["isUnsafe"].as_bool() != Some(is_unsafe)
            || index(&rec["numParams"])? != num_params
            || index(&rec["numIndices"])? != num_indices
            || rec["numMotives"].as_u64() != Some(1)
            || index(&rec["numMinors"])? != ctors.len()
            || resolve_names_val(&rec["all"], resolve_name)? != [type_name]
        {
            return Err(invalid("invalid enumeration recursor metadata"));
        }
        let mut rules = Vec::new();
        for rule in array(rec, "rules")? {
            rules.push((
                resolve_name_val(&rule["ctor"], resolve_name)?,
                get_expr(&rule["rhs"])?,
                index(&rule["nfields"])?,
            ));
        }
        recursors.push(SimpleRecursor {
            name: resolve_name_val(&rec["name"], resolve_name)?,
            params: resolve_names_val(&rec["levelParams"], resolve_name)?,
            ty: get_expr(&rec["type"])?,
            k: rec["k"]
                .as_bool()
                .ok_or_else(|| invalid("invalid enumeration recursor K flag"))?,
            num_minors: Some(ctors.len()),
            rules,
        });
    }
    let flags = parse_inductive_flags(ty, kernel.is_format_v32())?;
    kernel.add_simple_inductive(SimpleInductive {
        name: type_name,
        num_params,
        num_indices,
        params: type_params,
        ty: get_expr(&ty["type"])?,
        constructors,
        recursors,
        flags,
        is_unsafe,
    })
}

fn apply_grouped_inductive_value(
    kernel: &mut Kernel,
    data: &Value,
    resolve_name: &mut dyn FnMut(usize) -> Result<Name>,
    resolve_expr: &dyn Fn(usize) -> Result<ExprId>,
) -> Result<()> {
    let array = |key: &str| {
        data[key]
            .as_array()
            .ok_or_else(|| invalid(format!("expected {key} array")))
    };
    let get_expr = |v: &Value| -> Result<ExprId> { resolve_expr(index(v)?) };
    let types = array("types")?;
    let ctors = array("ctors")?;
    let recs = array("recs")?;
    let mut members = Vec::with_capacity(types.len());
    for ty in types {
        members.push(resolve_name_val(&ty["name"], resolve_name)?);
    }
    let block_unsafe = types
        .first()
        .and_then(|ty| ty["isUnsafe"].as_bool())
        .ok_or_else(|| invalid("invalid inductive block safety flag"))?;
    let mut block = Vec::new();
    let mut total = 0;
    for ty in types {
        let type_name = resolve_name_val(&ty["name"], resolve_name)?;
        if ty["isUnsafe"].as_bool() != Some(block_unsafe)
            || resolve_names_val(&ty["all"], resolve_name)? != members
        {
            return Err(invalid("invalid inductive block membership"));
        }
        let type_params = resolve_names_val(&ty["levelParams"], resolve_name)?;
        let num_params = index(&ty["numParams"])?;
        let mut constructors = Vec::new();
        for ctor in ctors {
            if resolve_name_val(&ctor["induct"], resolve_name)? != type_name {
                continue;
            }
            if ctor["isUnsafe"].as_bool() != Some(block_unsafe)
                || index(&ctor["numParams"])? != num_params
                || index(&ctor["cidx"])? != constructors.len()
                || resolve_names_val(&ctor["levelParams"], resolve_name)? != type_params
            {
                return Err(invalid("invalid grouped constructor metadata"));
            }
            constructors.push((
                resolve_name_val(&ctor["name"], resolve_name)?,
                get_expr(&ctor["type"])?,
                index(&ctor["numFields"])?,
            ));
        }
        let names = resolve_names_val(&ty["ctors"], resolve_name)?;
        if names
            .iter()
            .ne(constructors.iter().map(|(name, _, _)| name))
        {
            return Err(invalid("invalid grouped constructor membership"));
        }
        total += constructors.len();
        let flags = parse_inductive_flags(ty, kernel.is_format_v32())?;
        block.push((
            SimpleInductive {
                name: type_name,
                params: type_params,
                ty: get_expr(&ty["type"])?,
                num_params,
                num_indices: index(&ty["numIndices"])?,
                constructors,
                recursors: Vec::new(),
                flags,
                is_unsafe: block_unsafe,
            },
            index(&ty["numNested"])?,
        ));
    }
    if total != ctors.len() {
        return Err(invalid("orphan constructor in inductive block"));
    }
    let mut recursors = Vec::new();
    for rec in recs {
        if rec["isUnsafe"].as_bool() != Some(block_unsafe)
            || resolve_names_val(&rec["all"], resolve_name)? != members
            || index(&rec["numMotives"])? != recs.len()
            || index(&rec["numParams"])? != block[0].0.num_params
        {
            return Err(invalid("invalid grouped recursor metadata"));
        }
        let mut rules = Vec::new();
        for r in rec["rules"]
            .as_array()
            .ok_or_else(|| invalid("invalid grouped recursor rules"))?
        {
            rules.push((
                resolve_name_val(&r["ctor"], resolve_name)?,
                get_expr(&r["rhs"])?,
                index(&r["nfields"])?,
            ));
        }
        recursors.push(SimpleRecursor {
            name: resolve_name_val(&rec["name"], resolve_name)?,
            params: resolve_names_val(&rec["levelParams"], resolve_name)?,
            ty: get_expr(&rec["type"])?,
            k: rec["k"]
                .as_bool()
                .ok_or_else(|| invalid("invalid grouped recursor K flag"))?,
            num_minors: Some(index(&rec["numMinors"])?),
            rules,
        });
    }
    let has_large_elim = block
        .first()
        .and_then(|(d, _)| d.flags)
        .map_or(true, |f| f.has_large_elim);
    if has_large_elim {
        let total_rules = recursors.iter().map(|rec| rec.rules.len()).sum::<usize>();
        if recs
            .iter()
            .any(|rec| rec["numMinors"].as_u64() != Some(total_rules as u64))
        {
            return Err(invalid("invalid grouped recursor minor count"));
        }
    }
    kernel.check_inductive_block(block, recursors)
}

/// A zero-allocation, `Copy` name, level, expression, or declaration record,
/// packed to 24 bytes so `(u32, u32, Option<Scanned>)` fits in 32 bytes (2 per
/// 64-byte cache line).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum Scanned {
    Name(u32, u32, Part),
    Level(u32, ScannedLevel),
    Expr(u32, ScannedExpr),
    Decl(ScannedDecl),
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum ScannedDecl {
    Thm {
        name: u32,
        ty: u32,
        val: u32,
        lp_off: u32,
        lp_len: u16,
    },
    /// `lp_meta = (lp_len << 20) | lp_off` (up to 4095 level params, 1M pool offset);
    /// `height_meta = (safety << 30) | height` (`0x3FFF_FFFF` means `abbrev`).
    Def {
        name: u32,
        ty: u32,
        val: u32,
        lp_meta: u32,
        height_meta: u32,
    },
    Axiom {
        name: u32,
        ty: u32,
        lp_off: u32,
        lp_len: u16,
        is_unsafe: bool,
    },
    Opaque {
        name: u32,
        ty: u32,
        val: u32,
        lp_off: u32,
        lp_len: u16,
    },
    Quot {
        name: u32,
        ty: u32,
        lp_off: u32,
        lp_len: u16,
        kind: u8,
    },
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum Part {
    /// Byte `(offset, len)` inside the record line (validated UTF-8).
    Str(u32, u32),
    Num(u32),
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum ScannedLevel {
    Succ(u32),
    Param(u32),
    Max(u32, u32),
    Imax(u32, u32),
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum ScannedExpr {
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Bvar(u32),
    Sort(u32),
    /// `(name_idx, u64_pool_offset, u64_pool_len)`
    Const(u32, u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    /// Byte `(offset, len)` inside the record line (validated UTF-8).
    Nat(u32, u32),
    /// Byte `(offset, len)` inside the record line (validated UTF-8).
    Str(u32, u32),
    /// Byte `(offset, len)` inside the record line (lowercase hex).
    ByteArray(u32, u32),
}

const _: () = assert!(!std::mem::needs_drop::<Scanned>());
const _: () = assert!(std::mem::size_of::<(u32, u32, Option<Scanned>)>() == 32);

/// Zero-allocation scanner for `thm`, `def`, `axiom`, `opaque`, and `quot`
/// declaration records. Falls back to `None` (`serde_json`) on any unexpected
/// key, duplicate key, or out-of-range index.
fn scan_decl(
    tag: &[u8],
    s: &mut super::fast::Scanner<'_>,
    u64_pool: &mut Vec<u64>,
) -> Option<ScannedDecl> {
    s.eat(b'{')?;
    let mut name = 0u32;
    let mut ty = 0u32;
    let mut val = 0u32;
    let mut lp_off = 0u32;
    let mut lp_len = 0u32;
    let mut is_unsafe = false;
    let mut safety = 0u8;
    let mut height = 0u64;
    let mut quot_kind = 0u8;
    // Bitmask of seen keys:
    // 0: name, 1: type, 2: value, 3: levelParams, 4: all, 5: isUnsafe, 6: safety, 7: hints, 8: kind
    let mut seen = 0u16;
    if s.eat(b'}').is_some() {
        return None;
    }
    loop {
        let key = s.string_bytes()?;
        s.eat(b':')?;
        match key {
            b"name" if seen & (1 << 0) == 0 => {
                name = u32::try_from(s.number()?).ok()?;
                seen |= 1 << 0;
            }
            b"type" if seen & (1 << 1) == 0 => {
                ty = u32::try_from(s.number()?).ok()?;
                seen |= 1 << 1;
            }
            b"value" if seen & (1 << 2) == 0 => {
                val = u32::try_from(s.number()?).ok()?;
                seen |= 1 << 2;
            }
            b"levelParams" if seen & (1 << 3) == 0 => {
                let start = u64_pool.len();
                s.number_array_append(u64_pool)?;
                lp_off = u32::try_from(start).ok()?;
                lp_len = u32::try_from(u64_pool.len() - start).ok()?;
                seen |= 1 << 3;
            }
            b"all" if seen & (1 << 4) == 0 => {
                s.skip_number_array()?;
                seen |= 1 << 4;
            }
            b"isUnsafe" if seen & (1 << 5) == 0 => {
                is_unsafe = s.bool_val()?;
                seen |= 1 << 5;
            }
            b"safety" if seen & (1 << 6) == 0 => {
                safety = match s.string_bytes()? {
                    b"safe" => 0,
                    b"unsafe" => 1,
                    b"partial" => 2,
                    _ => return None,
                };
                seen |= 1 << 6;
            }
            b"hints" if seen & (1 << 7) == 0 => {
                match s.peek()? {
                    b'"' => {
                        height = match s.string_bytes()? {
                            b"abbrev" => u64::MAX,
                            b"opaque" => 0,
                            _ => return None,
                        };
                    }
                    b'{' => {
                        s.eat(b'{')?;
                        if s.string_bytes()? != b"regular" {
                            return None;
                        }
                        s.eat(b':')?;
                        height = s.number()?;
                        s.eat(b'}')?;
                    }
                    _ => return None,
                }
                seen |= 1 << 7;
            }
            b"kind" if seen & (1 << 8) == 0 => {
                quot_kind = match s.string_bytes()? {
                    b"type" => 0,
                    b"ctor" => 1,
                    b"lift" => 2,
                    b"ind" => 3,
                    _ => return None,
                };
                seen |= 1 << 8;
            }
            _ => return None,
        }
        if s.eat(b',').is_none() {
            break;
        }
    }
    s.eat(b'}')?;
    const BASE_REQ: u16 = (1 << 0) | (1 << 1) | (1 << 3);
    match tag {
        b"thm" => {
            const REQ: u16 = BASE_REQ | (1 << 2);
            const ALLOWED: u16 = REQ | (1 << 4);
            if (seen & REQ) != REQ || (seen & !ALLOWED) != 0 {
                return None;
            }
            Some(ScannedDecl::Thm {
                name,
                ty,
                val,
                lp_off,
                lp_len: u16::try_from(lp_len).ok()?,
            })
        }
        b"def" => {
            const REQ: u16 = BASE_REQ | (1 << 2) | (1 << 6);
            const ALLOWED: u16 = REQ | (1 << 4) | (1 << 7);
            if (seen & REQ) != REQ || (seen & !ALLOWED) != 0 {
                return None;
            }
            if lp_off >= (1 << 20) || lp_len >= (1 << 12) || safety >= 4 {
                return None;
            }
            const ABBREV_H30: u32 = 0x3FFF_FFFF;
            let h30 = if height == u64::MAX {
                ABBREV_H30
            } else if height < u64::from(ABBREV_H30) {
                height as u32
            } else {
                return None;
            };
            let lp_meta = lp_off | (lp_len << 20);
            let height_meta = h30 | (u32::from(safety) << 30);
            Some(ScannedDecl::Def {
                name,
                ty,
                val,
                lp_meta,
                height_meta,
            })
        }
        b"axiom" => {
            const REQ: u16 = BASE_REQ;
            const ALLOWED: u16 = REQ | (1 << 5);
            if (seen & REQ) != REQ || (seen & !ALLOWED) != 0 {
                return None;
            }
            Some(ScannedDecl::Axiom {
                name,
                ty,
                lp_off,
                lp_len: u16::try_from(lp_len).ok()?,
                is_unsafe,
            })
        }
        b"opaque" => {
            const REQ: u16 = BASE_REQ | (1 << 2);
            const ALLOWED: u16 = REQ | (1 << 4) | (1 << 5);
            if (seen & REQ) != REQ || (seen & !ALLOWED) != 0 {
                return None;
            }
            Some(ScannedDecl::Opaque {
                name,
                ty,
                val,
                lp_off,
                lp_len: u16::try_from(lp_len).ok()?,
            })
        }
        b"quot" => {
            const REQ: u16 = BASE_REQ | (1 << 8);
            if seen != REQ {
                return None;
            }
            Some(ScannedDecl::Quot {
                name,
                ty,
                lp_off,
                lp_len: u16::try_from(lp_len).ok()?,
                kind: quot_kind,
            })
        }
        _ => None,
    }
}

/// Single-pass, zero-allocation scanner for name, level, and expression
/// records. Appends any `const` universe-level index lists into `u64_pool`.
/// Returns `None` for declarations or anything unusual, leaving `u64_pool`
/// truncated back to its prior length.
/// The expression records of an export in the exact form lean4export
/// writes them (keys in order, no spaces): almost every line. Anything
/// else, or anything out of range, is left to [`scan_into`]'s scanner.
#[inline]
fn scan_canonical(line: &[u8], u64_pool: &mut Vec<u64>) -> Option<Scanned> {
    let mut c = Canonical { line, at: 0 };
    let expr = match line.get(2)? {
        b'a' => {
            c.lit(b"{\"app\":{\"arg\":")?;
            let a = c.num()?;
            c.lit(b",\"fn\":")?;
            let f = c.num()?;
            c.lit(b"},\"ie\":")?;
            ScannedExpr::App(f, a)
        }
        b'i' => {
            c.lit(b"{\"ie\":")?;
            let id = c.num()?;
            c.lit(b",\"lam\":{\"binderInfo\":\"")?;
            let (ty, body) = c.binder()?;
            c.lit(b"}}")?;
            return c.end().then_some(Scanned::Expr(id, ScannedExpr::Lam(ty, body)));
        }
        b'f' => {
            c.lit(b"{\"forallE\":{\"binderInfo\":\"")?;
            let (ty, body) = c.binder()?;
            c.lit(b"},\"ie\":")?;
            ScannedExpr::Pi(ty, body)
        }
        b'b' => {
            c.lit(b"{\"bvar\":")?;
            let i = c.num()?;
            c.lit(b",\"ie\":")?;
            ScannedExpr::Bvar(i)
        }
        b's' => {
            c.lit(b"{\"sort\":")?;
            let u = c.num()?;
            c.lit(b",\"ie\":")?;
            ScannedExpr::Sort(u)
        }
        b'c' => {
            c.lit(b"{\"const\":{\"name\":")?;
            let name = c.num()?;
            c.lit(b",\"us\":[")?;
            let start = u64_pool.len();
            if c.peek() == Some(b']') {
                c.at += 1;
            } else {
                loop {
                    let Some(u) = c.num() else {
                        u64_pool.truncate(start);
                        return None;
                    };
                    u64_pool.push(u64::from(u));
                    match c.peek() {
                        Some(b',') => c.at += 1,
                        Some(b']') => {
                            c.at += 1;
                            break;
                        }
                        _ => {
                            u64_pool.truncate(start);
                            return None;
                        }
                    }
                }
            }
            let tail = (|| {
                let len = u32::try_from(u64_pool.len() - start).ok()?;
                let off = u32::try_from(start).ok()?;
                c.lit(b"},\"ie\":")?;
                let id = c.num()?;
                c.lit(b"}")?;
                c.end().then_some((id, off, len))
            })();
            let Some((id, off, len)) = tail else {
                u64_pool.truncate(start);
                return None;
            };
            return Some(Scanned::Expr(id, ScannedExpr::Const(name, off, len)));
        }
        _ => return None,
    };
    let id = c.num()?;
    c.lit(b"}")?;
    c.end().then_some(Scanned::Expr(id, expr))
}

struct Canonical<'a> {
    line: &'a [u8],
    at: usize,
}

impl Canonical<'_> {
    #[inline(always)]
    fn peek(&self) -> Option<u8> {
        self.line.get(self.at).copied()
    }

    #[inline(always)]
    fn end(&self) -> bool {
        self.at == self.line.len()
    }

    #[inline(always)]
    fn lit(&mut self, text: &[u8]) -> Option<()> {
        let end = self.at + text.len();
        (self.line.get(self.at..end)? == text).then(|| self.at = end)
    }

    /// A number as JSON writes it, if it fits in 32 bits.
    #[inline(always)]
    fn num(&mut self) -> Option<u32> {
        let first = self.peek()?.wrapping_sub(b'0');
        if first > 9 {
            return None;
        }
        self.at += 1;
        let mut value = u64::from(first);
        if first != 0 {
            // At most 10 digits fit in 32 bits.
            for _ in 0..9 {
                let d = match self.peek() {
                    Some(b) => b.wrapping_sub(b'0'),
                    None => break,
                };
                if d > 9 {
                    break;
                }
                value = value * 10 + u64::from(d);
                self.at += 1;
            }
        }
        // Not a number of this form: a fraction, an exponent, a leading
        // zero or more digits.
        if matches!(self.peek(), Some(b'0'..=b'9' | b'.' | b'e' | b'E')) {
            return None;
        }
        u32::try_from(value).ok()
    }

    /// The rest of a binder after `"binderInfo":"`: its type and body.
    #[inline(always)]
    fn binder(&mut self) -> Option<(u32, u32)> {
        // The binder info: letters only.
        let start = self.at;
        while self.peek()?.is_ascii_alphabetic() {
            self.at += 1;
        }
        if self.at == start {
            return None;
        }
        self.lit(b"\",\"body\":")?;
        let body = self.num()?;
        self.lit(b",\"name\":")?;
        self.num()?;
        self.lit(b",\"type\":")?;
        let ty = self.num()?;
        Some((ty, body))
    }
}

pub(crate) fn scan_into(line: &[u8], u64_pool: &mut Vec<u64>) -> Option<Scanned> {
    scan_canonical(line, u64_pool).or_else(|| scan_general(line, u64_pool))
}

fn scan_general(line: &[u8], u64_pool: &mut Vec<u64>) -> Option<Scanned> {
    use super::fast::Scanner;

    let base_ptr = line.as_ptr() as usize;
    let pool_mark = u64_pool.len();

    let span_of = |s: &str| -> Option<(u32, u32)> {
        let off = (s.as_ptr() as usize).checked_sub(base_ptr)?;
        Some((u32::try_from(off).ok()?, u32::try_from(s.len()).ok()?))
    };

    enum Payload {
        Name(u32, Part),
        Level(ScannedLevel),
        Expr(ScannedExpr),
    }

    let num32 = |s: &mut Scanner<'_>| -> Option<u32> { u32::try_from(s.number()?).ok() };

    let parse_payload = |tag: &[u8],
                         s: &mut Scanner<'_>,
                         u64_pool: &mut Vec<u64>|
     -> Option<(&'static [u8], Payload)> {
        match tag {
            b"app" => {
                s.eat(b'{')?;
                let (mut seen, mut f, mut a) = (0u8, 0u32, 0u32);
                for _ in 0..2 {
                    match s.string_bytes()? {
                        b"fn" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            f = num32(s)?;
                            seen |= 1;
                        }
                        b"arg" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            a = num32(s)?;
                            seen |= 2;
                        }
                        _ => return None,
                    }
                    if seen != 3 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"ie", Payload::Expr(ScannedExpr::App(f, a))))
            }
            b"lam" | b"forallE" => {
                s.eat(b'{')?;
                let (mut seen, mut ty, mut body) = (0u8, 0u32, 0u32);
                for _ in 0..4 {
                    match s.string_bytes()? {
                        b"type" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            ty = num32(s)?;
                            seen |= 1;
                        }
                        b"body" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            body = num32(s)?;
                            seen |= 2;
                        }
                        b"name" if seen & 4 == 0 => {
                            s.eat(b':')?;
                            s.number()?;
                            seen |= 4;
                        }
                        b"binderInfo" if seen & 8 == 0 => {
                            s.eat(b':')?;
                            let bi = s.string_bytes()?;
                            if !bi.is_ascii() {
                                std::str::from_utf8(bi).ok()?;
                            }
                            seen |= 8;
                        }
                        _ => return None,
                    }
                    if seen != 15 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                let e = if tag == b"lam" {
                    ScannedExpr::Lam(ty, body)
                } else {
                    ScannedExpr::Pi(ty, body)
                };
                Some((b"ie", Payload::Expr(e)))
            }
            b"bvar" => Some((b"ie", Payload::Expr(ScannedExpr::Bvar(num32(s)?)))),
            b"sort" => Some((b"ie", Payload::Expr(ScannedExpr::Sort(num32(s)?)))),
            b"const" => {
                s.eat(b'{')?;
                let (mut seen, mut name) = (0u8, 0u32);
                let (mut off, mut len) = (0u32, 0u32);
                for _ in 0..2 {
                    match s.string_bytes()? {
                        b"name" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            name = num32(s)?;
                            seen |= 1;
                        }
                        b"us" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            let start = u64_pool.len();
                            s.number_array_append(u64_pool)?;
                            off = u32::try_from(start).ok()?;
                            len = u32::try_from(u64_pool.len() - start).ok()?;
                            seen |= 2;
                        }
                        _ => return None,
                    }
                    if seen != 3 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"ie", Payload::Expr(ScannedExpr::Const(name, off, len))))
            }
            b"letE" => {
                s.eat(b'{')?;
                let (mut seen, mut ty, mut val, mut body) = (0u8, 0u32, 0u32, 0u32);
                for _ in 0..5 {
                    match s.string_bytes()? {
                        b"type" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            ty = num32(s)?;
                            seen |= 1;
                        }
                        b"value" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            val = num32(s)?;
                            seen |= 2;
                        }
                        b"body" if seen & 4 == 0 => {
                            s.eat(b':')?;
                            body = num32(s)?;
                            seen |= 4;
                        }
                        b"name" if seen & 8 == 0 => {
                            s.eat(b':')?;
                            s.number()?;
                            seen |= 8;
                        }
                        b"nondep" if seen & 16 == 0 => {
                            s.eat(b':')?;
                            s.bool_val()?;
                            seen |= 16;
                        }
                        _ => return None,
                    }
                    if seen != 31 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"ie", Payload::Expr(ScannedExpr::Let(ty, val, body))))
            }
            b"proj" => {
                s.eat(b'{')?;
                let (mut seen, mut tn, mut idx, mut st) = (0u8, 0u32, 0u32, 0u32);
                for _ in 0..3 {
                    match s.string_bytes()? {
                        b"typeName" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            tn = num32(s)?;
                            seen |= 1;
                        }
                        b"idx" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            idx = num32(s)?;
                            seen |= 2;
                        }
                        b"struct" if seen & 4 == 0 => {
                            s.eat(b':')?;
                            st = num32(s)?;
                            seen |= 4;
                        }
                        _ => return None,
                    }
                    if seen != 7 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"ie", Payload::Expr(ScannedExpr::Proj(tn, idx, st))))
            }
            b"natVal" => {
                let (off, len) = span_of(s.string()?)?;
                Some((b"ie", Payload::Expr(ScannedExpr::Nat(off, len))))
            }
            b"strVal" => {
                let (off, len) = span_of(s.string()?)?;
                Some((b"ie", Payload::Expr(ScannedExpr::Str(off, len))))
            }
            b"byteArrayVal" => {
                let (off, len) = span_of(s.string()?)?;
                Some((b"ie", Payload::Expr(ScannedExpr::ByteArray(off, len))))
            }
            b"str" => {
                s.eat(b'{')?;
                let (mut seen, mut pre, mut off, mut len) = (0u8, 0u32, 0u32, 0u32);
                for _ in 0..2 {
                    match s.string_bytes()? {
                        b"pre" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            pre = num32(s)?;
                            seen |= 1;
                        }
                        b"str" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            let sp = span_of(s.string()?)?;
                            off = sp.0;
                            len = sp.1;
                            seen |= 2;
                        }
                        _ => return None,
                    }
                    if seen != 3 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"in", Payload::Name(pre, Part::Str(off, len))))
            }
            b"num" => {
                s.eat(b'{')?;
                let (mut seen, mut pre, mut i) = (0u8, 0u32, 0u32);
                for _ in 0..2 {
                    match s.string_bytes()? {
                        b"pre" if seen & 1 == 0 => {
                            s.eat(b':')?;
                            pre = num32(s)?;
                            seen |= 1;
                        }
                        b"i" if seen & 2 == 0 => {
                            s.eat(b':')?;
                            i = num32(s)?;
                            seen |= 2;
                        }
                        _ => return None,
                    }
                    if seen != 3 {
                        s.eat(b',')?;
                    }
                }
                s.eat(b'}')?;
                Some((b"in", Payload::Name(pre, Part::Num(i))))
            }
            b"succ" => Some((b"il", Payload::Level(ScannedLevel::Succ(num32(s)?)))),
            b"param" => Some((b"il", Payload::Level(ScannedLevel::Param(num32(s)?)))),
            b"max" | b"imax" => {
                s.eat(b'[')?;
                let a = num32(s)?;
                s.eat(b',')?;
                let b = num32(s)?;
                s.eat(b']')?;
                let l = if tag == b"max" {
                    ScannedLevel::Max(a, b)
                } else {
                    ScannedLevel::Imax(a, b)
                };
                Some((b"il", Payload::Level(l)))
            }
            _ => None,
        }
    };

    let result = (|| -> Option<Scanned> {
        let mut s = Scanner::new(line);
        s.eat(b'{')?;
        let k1 = s.string_bytes()?;
        s.eat(b':')?;
        if matches!(k1, b"thm" | b"def" | b"axiom" | b"opaque" | b"quot") {
            let decl = scan_decl(k1, &mut s, u64_pool)?;
            s.eat(b'}')?;
            if !s.at_end() {
                return None;
            }
            return Some(Scanned::Decl(decl));
        }
        let (id, payload) = if matches!(k1, b"ie" | b"in" | b"il") {
            let id = num32(&mut s)?;
            s.eat(b',')?;
            let tag = s.string_bytes()?;
            s.eat(b':')?;
            let (kind, payload) = parse_payload(tag, &mut s, u64_pool)?;
            if kind != k1 {
                return None;
            }
            s.eat(b'}')?;
            if !s.at_end() {
                return None;
            }
            (id, payload)
        } else {
            let (kind, payload) = parse_payload(k1, &mut s, u64_pool)?;
            s.eat(b',')?;
            let k2 = s.string_bytes()?;
            if k2 != kind {
                return None;
            }
            s.eat(b':')?;
            let id = num32(&mut s)?;
            s.eat(b'}')?;
            if !s.at_end() {
                return None;
            }
            (id, payload)
        };
        Some(match payload {
            Payload::Name(pre, part) => Scanned::Name(id, pre, part),
            Payload::Level(l) => Scanned::Level(id, l),
            Payload::Expr(e) => Scanned::Expr(id, e),
        })
    })();
    if result.is_none() {
        u64_pool.truncate(pool_mark);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_lines_scan_as_the_general_scanner_does() {
        let accepted: &[&[u8]] = &[
            br#"{"app":{"arg":3,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":0,"fn":4294967295},"ie":1848714}"#,
            br#"{"ie":1848711,"lam":{"binderInfo":"default","body":1848710,"name":63,"type":1848705}}"#,
            br#"{"ie":12,"lam":{"binderInfo":"instImplicit","body":0,"name":0,"type":9}}"#,
            br#"{"forallE":{"binderInfo":"implicit","body":9,"name":3,"type":0},"ie":10}"#,
            br#"{"bvar":0,"ie":2}"#,
            br#"{"sort":2,"ie":6}"#,
            br#"{"const":{"name":1,"us":[1]},"ie":7}"#,
            br#"{"const":{"name":1,"us":[]},"ie":7}"#,
            br#"{"const":{"name":1,"us":[1,22,333]},"ie":7}"#,
        ];
        for line in accepted {
            let (mut a, mut b) = (vec![9], vec![9]);
            let canonical = scan_canonical(line, &mut a);
            assert!(canonical.is_some(), "{}", String::from_utf8_lossy(line));
            assert_eq!(canonical, scan_general(line, &mut b), "{}", String::from_utf8_lossy(line));
            assert_eq!(a, b);
        }
        // Other forms are left to the general scanner, which decides them.
        let declined: &[&[u8]] = &[
            br#"{"app":{"fn":7,"arg":3},"ie":8}"#,
            br#"{"app":{"arg":03,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":3.0,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":3e1,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":4294967296,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":3,"fn":7},"ie":8} "#,
            br#"{"app": {"arg":3,"fn":7},"ie":8}"#,
            br#"{"app":{"arg":3,"fn":7},"ie":8}}"#,
            br#"{"app":{"arg":3,"fn":7},"ie":}"#,
            br#"{"ie":1,"lam":{"binderInfo":"de\u0066ault","body":1,"name":6,"type":1}}"#,
            br#"{"ie":1,"lam":{"binderInfo":"","body":1,"name":6,"type":1}}"#,
            br#"{"ie":1,"lam":{"binderInfo":"default","body":1,"name":4294967296,"type":1}}"#,
            br#"{"ie":1,"letE":{"body":1,"name":6,"nondep":false,"type":1,"value":2}}"#,
            br#"{"const":{"name":1,"us":[1,]},"ie":7}"#,
            br#"{"const":{"name":1,"us":[1]},"ie":7"#,
            br#"{"in":1,"str":{"pre":0,"str":"Add"}}"#,
            br#"{"il":1,"param":2}"#,
        ];
        for line in declined {
            let mut a = vec![9];
            assert_eq!(scan_canonical(line, &mut a), None, "{}", String::from_utf8_lossy(line));
            assert_eq!(a, vec![9]);
        }
    }

    #[test]
    fn table_sparse_entries_survive_dense_growth() {
        let mut table = Table::with(0, "zero");
        // Far beyond DENSE_SLACK so it lands in `sparse`.
        let far = DENSE_SLACK + 500;
        table.put(far, "far").unwrap();
        assert_eq!(table.get(far), Some(&"far"));
        // Grow `dense` in steps until it covers `far`.
        let mut cur = 0;
        while cur <= far + 10 {
            cur += DENSE_SLACK / 2;
            if cur == far {
                cur += 1;
            }
            table.put(cur, "dense").unwrap();
        }
        assert!(table.dense.len() > far);
        // The sparse entry must still be visible and reject duplicates.
        assert_eq!(table.get(far), Some(&"far"));
        assert!(table.put(far, "dup").is_err());
    }
}

#[cfg(feature = "attribution")]
impl Export {
    pub(crate) fn profile_memory(&self) -> serde_json::Value {
        use crate::attribution::vector as info;
        serde_json::json!({
            "names.resolved.dense":info(&self.names.resolved.dense),
            "names.raw_dense":info(&self.names.raw_dense),
            "names.raw_bytes":info(&self.names.raw_bytes),
            "levels.dense":info(&self.levels.dense),
            "exprs.table.dense":info(&self.exprs.table.dense),
            "u64_buf":info(&self.u64_buf),
            "level_buf":info(&self.level_buf),
            "param_buf":info(&self.param_buf),
            "runs":self.exprs.runs.as_ref().map(info),
        })
    }
}
