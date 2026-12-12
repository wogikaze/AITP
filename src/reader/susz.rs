//! Susz 1 binary input: zero-copy `mmap` decoding onto the shared loader
//! backend ([`crate::reader::loader`]) with parallel direct-to-Arena proof
//! block decoding.
//!
//! Architecture (fast path for large multi-threaded inputs):
//! 1. **Single-pass `MAIN` decode directly into `Arena::nodes` (2 MiB THP
//!    `BulkSlab` #1) + `RawNameSlab`**:
//!    - Pure expressions (`App`/`Lam`/`Pi`/`Let`/`BVar`/`Nat`/`Str`) are
//!      written directly through `ArenaSeqCursor` with zero `Vec<ExprId>`.
//!    - Names are recorded as zero-copy 16-byte `CompactRawName` offsets into
//!      the mapped Susz file (no formatting, no `RwLock`, unused binder names
//!      skipped).
//!    - Declarations are queued as lightweight `SuszDecl` records (with simple
//!      inductives extracted into shared [`RawSimpleInductive`]).
//! 2. **Parallel 32-shard `Name` interning + `Level` / 1-element `Levels`**:
//!    - Calls shared [`resolve_names_parallel`] on only actually-referenced
//!      names (shrinking `Name::raw()` ~3× on Mathlib).
//! 3. **Parallel `MAIN` patching + parallel `PROOFS` block decoding directly
//!    into `Arena::nodes` (2 MiB THP `BulkSlab` #2)**:
//!    - All `ThmBlock` proof blocks are assigned disjoint Arena slices and
//!      decoded in parallel across all workers via `susz::read::decode_block`,
//!      eliminating worker overlay hash-table churn and `nbe.invalidate()`
//!      session resets during checking.
//!    - Rare `us_len >= 2` / `Str` / `BigNat` patches are resolved on the main
//!      thread, and the mapped file is immediately unmapped before checking.
//! 4. **Parallel `SimpleInductive` precheck + file-order declaration
//!    registration** via shared [`precheck_simple_inductive_ro`],
//!    [`register_fast_decl`], and [`register_raw_simple_inductive`].

use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::ArenaSeqCursor,
        level::{Levels, Univ},
        lit::{NatLit, StrLit},
        name::Name,
    },
    error::{Error, Result},
    hash::{HashMap, HashSet},
    kernel::{
        Kernel,
        inductive::{SimpleInductive, SimpleRecursor},
    },
    reader::loader::{
        CompactRawName, FastDeclKind, FileBytes, ParamsCache, RawNameSlab, RawSimpleInductive,
        format_raw_name, precheck_simple_inductive_ro, register_fast_decl,
        register_raw_simple_inductive, resolve_names_parallel,
    },
};
use std::{
    cell::RefCell,
    fmt::Write as _,
    sync::{
        Arc,
        atomic::{AtomicU8, AtomicUsize, Ordering},
    },
    time::Instant,
};
use susz::read::{
    BlockRef, Class, Component, Decl, Expr, Failure, File, Head, Hints, Ids, Inductive, Level, Ref,
    State, Stop, Visit, decode, decode_block,
};

const INLINE_NAT_LIMIT: u64 = 1u64 << 63;

fn invalid(msg: impl Into<String>) -> Error {
    Error::new(msg.into())
}

fn susz_failure(failure: Failure) -> Error {
    if failure.class.declines() {
        Error::new(format!("susz: unsupported: {failure}"))
    } else {
        Error::new(failure.to_string())
    }
}

#[inline]
fn to_usize(v: u64) -> Result<usize> {
    usize::try_from(v).map_err(|_| invalid("index out of range"))
}

#[inline(always)]
fn try_inline_nat_le(bytes: &[u8]) -> Option<NatLit> {
    if bytes.len() <= 8 {
        let mut buf = [0u8; 8];
        buf[..bytes.len()].copy_from_slice(bytes);
        let val = u64::from_le_bytes(buf);
        if val < INLINE_NAT_LIMIT {
            return Some(NatLit::from_u64(val));
        }
    }
    None
}

/// Shared read-only Susz MAIN state and tables for lazy proof-block decoding
/// on worker threads (used for fallback / explicit `AITP_SUSZ_LAZY_BLOCKS=1`
/// and for preserving exact declaration-order `RuleP` reporting).
pub(crate) struct SuszProofContext {
    bytes: Arc<FileBytes>,
    state: State,
    names: Vec<Name>,
    levels: Vec<Univ>,
    exprs: Vec<ExprId>,
    blocks: HashMap<Name, BlockRef>,
}

thread_local! {
    static BLOCK_SCRATCH: RefCell<(Vec<ExprId>, Vec<Univ>)> = const { RefCell::new((Vec::new(), Vec::new())) };
}

impl SuszProofContext {
    #[inline]
    pub(crate) fn block_for(&self, name: &Name) -> Option<BlockRef> {
        self.blocks.get(name).copied()
    }

    /// Decode a single Susz proof block directly into `kernel`'s overlay arena
    /// and return its root expression (the theorem's proof term).
    pub(crate) fn decode_block(&self, block: BlockRef, kernel: &mut Kernel) -> Result<ExprId> {
        let (mut block_exprs, mut level_buf) = BLOCK_SCRATCH.with(|cell| {
            let mut guard = cell.borrow_mut();
            (std::mem::take(&mut guard.0), std::mem::take(&mut guard.1))
        });
        block_exprs.clear();
        let cap = usize::try_from(block.exprs).unwrap_or(0).min(1 << 20);
        if block_exprs.capacity() < cap {
            block_exprs.reserve(cap - block_exprs.len());
        }

        let res = decode_block(&self.bytes, &self.state, block, |k, expr| {
            debug_assert_eq!(k as usize, block_exprs.len());
            let term = lower_expr(
                kernel,
                &self.names,
                &self.levels,
                &self.exprs,
                &block_exprs,
                expr,
                &mut level_buf,
            )?;
            block_exprs.push(term);
            Ok(())
        });

        let out = match res {
            Ok(()) => block_exprs
                .last()
                .copied()
                .ok_or_else(|| invalid("proof block without a value")),
            Err(Stop::File(failure)) => Err(susz_failure(failure)),
            Err(Stop::Visitor(err)) => Err(err),
        };

        if block_exprs.capacity() > (1 << 16) {
            block_exprs = Vec::new();
        } else {
            block_exprs.clear();
        }
        if level_buf.capacity() > 256 {
            level_buf = Vec::new();
        } else {
            level_buf.clear();
        }
        BLOCK_SCRATCH.with(|cell| {
            let mut guard = cell.borrow_mut();
            guard.0 = block_exprs;
            guard.1 = level_buf;
        });

        out
    }
}

#[inline]
fn resolve_ref(exprs: &[ExprId], block_exprs: &[ExprId], r: Ref) -> Result<ExprId> {
    match r {
        Ref::Main(id) => exprs
            .get(id as usize)
            .copied()
            .ok_or_else(|| invalid(format!("unknown MAIN expression {id}"))),
        Ref::Block(k) => block_exprs
            .get(k as usize)
            .copied()
            .ok_or_else(|| invalid(format!("unknown block expression {k}"))),
    }
}

#[inline]
fn lower_expr(
    kernel: &mut Kernel,
    names: &[Name],
    levels: &[Univ],
    exprs: &[ExprId],
    block_exprs: &[ExprId],
    expr: &Expr<'_>,
    level_buf: &mut Vec<Univ>,
) -> Result<ExprId> {
    let node = match expr {
        Expr::App(f, a) => Node::App(
            resolve_ref(exprs, block_exprs, *f)?,
            resolve_ref(exprs, block_exprs, *a)?,
        ),
        Expr::Lam(bi, _, t, b) => {
            if *bi > 3 {
                return Err(invalid("invalid binder info in Susz record"));
            }
            Node::Lam(
                resolve_ref(exprs, block_exprs, *t)?,
                resolve_ref(exprs, block_exprs, *b)?,
            )
        }
        Expr::Pi(bi, _, t, b) => {
            if *bi > 3 {
                return Err(invalid("invalid binder info in Susz record"));
            }
            Node::Pi(
                resolve_ref(exprs, block_exprs, *t)?,
                resolve_ref(exprs, block_exprs, *b)?,
            )
        }
        Expr::BVar(n) => Node::Bvar(to_usize(*n)?),
        Expr::Sort(l) => Node::Sort(levels[*l as usize]),
        Expr::Const(n, us) => {
            let name = names[*n as usize];
            let ls = if us.is_empty() {
                Levels::EMPTY
            } else {
                level_buf.clear();
                for u in us.iter() {
                    level_buf.push(levels[u as usize]);
                }
                Levels::from_univs(level_buf.as_slice())
            };
            Node::Const(name, ls)
        }
        Expr::Let(_, t, v, b) => Node::Let(
            resolve_ref(exprs, block_exprs, *t)?,
            resolve_ref(exprs, block_exprs, *v)?,
            resolve_ref(exprs, block_exprs, *b)?,
        ),
        Expr::Nat(bytes) => return kernel.lower_nat_le_bytes(bytes),
        Expr::Str(s) => Node::String(StrLit::new(s)),
        Expr::Proj(n, idx, s) => Node::Proj(
            names[*n as usize],
            u32::try_from(*idx).map_err(|_| invalid("projection index out of range"))?,
            resolve_ref(exprs, block_exprs, *s)?,
        ),
    };
    Ok(kernel.intern(node))
}

// ---------------------------------------------------------------------------
// Fast multi-threaded Susz loader on top of the shared `reader::loader` backend

#[derive(Clone, Copy)]
enum RawLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Copy)]
enum MainPatch {
    Const {
        slot: u32,
        name: u32,
        us_off: u32,
        us_len: u16,
    },
    Sort {
        slot: u32,
        lvl: u32,
    },
    Proj {
        slot: u32,
        name: u32,
        idx: u32,
        st: u32,
    },
}

#[derive(Clone, Copy)]
enum ProofPatch {
    ConstMulti {
        slot: u32,
        name: u32,
        us_off: u32,
        us_len: u16,
    },
    ProjName {
        slot: u32,
        name: u32,
        idx: u32,
        st: ExprId,
    },
    Str {
        slot: u32,
        off: usize,
        len: usize,
    },
    BigNat {
        slot: u32,
        off: usize,
        len: usize,
    },
}

#[derive(Clone, Copy)]
enum SuszFastDecl {
    Thm { val: u32 },
    ThmBlock { block: BlockRef },
    Def { val: u32, safety: u8, height: u64 },
    Axiom { is_unsafe: bool },
    Opaque { val: u32 },
    Quot { kind: u8 },
}

struct OwnedHead {
    name: u32,
    params: Vec<u32>,
    ty: u32,
}

struct OwnedIndType {
    head: OwnedHead,
    num_params: u64,
    num_indices: u64,
    all: Vec<u32>,
    ctors: Vec<u32>,
    num_nested: u64,
    is_unsafe: bool,
}

struct OwnedIndCtor {
    head: OwnedHead,
    induct: u32,
    cidx: u64,
    num_params: u64,
    num_fields: u64,
    is_unsafe: bool,
}

struct OwnedIndRec {
    head: OwnedHead,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    all: Vec<u32>,
    k: bool,
    is_unsafe: bool,
    rules: Vec<(u32, u32, u64)>,
}

struct OwnedInductive {
    types: Vec<OwnedIndType>,
    ctors: Vec<OwnedIndCtor>,
    recs: Vec<OwnedIndRec>,
}

enum SuszDecl {
    Fast {
        index: u32,
        name: u32,
        lp_off: u32,
        lp_len: u32,
        ty: u32,
        kind: SuszFastDecl,
    },
    SimpleInd {
        index: u32,
        raw: Box<RawSimpleInductive>,
    },
    FallbackInd {
        index: u32,
        raw: Box<OwnedInductive>,
    },
}

struct SuszFastVisit {
    bytes_base: usize,
    bytes_len: usize,
    zero_copy_names: bool,
    raw_names: RawNameSlab,
    total_in: usize,
    overflow_name_bytes: Vec<u8>,
    needed_in: Vec<u8>,
    raw_levels: Vec<RawLevel>,
    cursor: ArenaSeqCursor,
    main_exprs: usize,
    main_patches: Vec<MainPatch>,
    main_multi_patches: Vec<(u32, u32, u32, u16)>,
    us_pool: Vec<u32>,
    lp_pool: Vec<u32>,
    decls: Vec<SuszDecl>,
    /// `(decl_vec_idx, block)` for every `ThmBlock` seen in `MAIN`.
    proof_blocks: Vec<(usize, BlockRef)>,
    total_proof_exprs: u64,
    count_overflow: bool,
}

impl SuszFastVisit {
    #[inline(always)]
    fn mark_name(&mut self, id: u32) {
        if let Some(slot) = self.needed_in.get_mut(id as usize) {
            *slot = 1;
        }
    }

    #[inline(always)]
    fn push_lp(&mut self, ids: Ids<'_>) -> (u32, u32) {
        let off = self.lp_pool.len() as u32;
        for id in ids.iter() {
            self.mark_name(id);
            self.lp_pool.push(id);
        }
        (off, self.lp_pool.len() as u32 - off)
    }

    #[inline(always)]
    fn collect_ids(&mut self, ids: Ids<'_>) -> Vec<u32> {
        let mut out = Vec::with_capacity(usize::try_from(ids.len()).unwrap_or(0));
        for id in ids.iter() {
            self.mark_name(id);
            out.push(id);
        }
        out
    }

    /// Try to extract a standard single-type, single-recursor non-nested
    /// inductive directly into shared [`RawSimpleInductive`] for parallel
    /// read-only precheck. Returns `None` for grouped / multi-recursor /
    /// unusual cases, which fall back to `OwnedInductive`.
    fn try_extract_simple_ind(&mut self, ind: &Inductive<'_>) -> Option<Box<RawSimpleInductive>> {
        if ind.types.len() != 1 || ind.recs.len() != 1 {
            return None;
        }
        let ty = &ind.types[0];
        if ty.num_nested != 0 || ty.is_unsafe {
            return None;
        }
        let num_params = usize::try_from(ty.num_params).ok()?;
        let num_indices = usize::try_from(ty.num_indices).ok()?;
        let type_name = ty.head.name;

        // Require raw ID match on `ty.all == [type_name]`. If duplicate name IDs
        // exist, fall back to `OwnedInductive` which compares resolved `Name`s.
        let mut all_iter = ty.all.iter();
        if all_iter.next() != Some(type_name) || all_iter.next().is_some() {
            return None;
        }

        let params: Vec<u32> = ty.head.params.iter().collect();
        let mut constructors = Vec::with_capacity(ind.ctors.len());
        let mut ty_ctors_iter = ty.ctors.iter();
        for (i, ctor) in ind.ctors.iter().enumerate() {
            if ctor.is_unsafe
                || usize::try_from(ctor.num_params).ok()? != num_params
                || usize::try_from(ctor.cidx).ok()? != i
                || ctor.induct != type_name
                || !ctor.head.params.iter().eq(params.iter().copied())
            {
                return None;
            }
            let fields = usize::try_from(ctor.num_fields).ok()?;
            if fields > 512 {
                return None;
            }
            if ty_ctors_iter.next() != Some(ctor.head.name) {
                return None;
            }
            constructors.push((ctor.head.name, ctor.head.ty, fields));
        }
        if ty_ctors_iter.next().is_some() {
            return None;
        }

        let rec = &ind.recs[0];
        if rec.is_unsafe
            || usize::try_from(rec.num_params).ok()? != num_params
            || usize::try_from(rec.num_indices).ok()? != num_indices
            || rec.num_motives != 1
            || usize::try_from(rec.num_minors).ok()? != ind.ctors.len()
        {
            return None;
        }
        let mut rec_all_iter = rec.all.iter();
        if rec_all_iter.next() != Some(type_name) || rec_all_iter.next().is_some() {
            return None;
        }
        let rec_params: Vec<u32> = rec.head.params.iter().collect();
        let mut rec_rules = Vec::with_capacity(rec.rules.len());
        for rule in &rec.rules {
            rec_rules.push((rule.ctor, rule.rhs, usize::try_from(rule.nfields).ok()?));
        }

        // Mark all referenced names as needed.
        self.mark_name(type_name);
        self.mark_name(rec.head.name);
        for &p in &params {
            self.mark_name(p);
        }
        for &p in &rec_params {
            self.mark_name(p);
        }
        for &(cn, _, _) in &constructors {
            self.mark_name(cn);
        }
        for &(rn, _, _) in &rec_rules {
            self.mark_name(rn);
        }

        Some(Box::new(RawSimpleInductive {
            name: type_name,
            num_params,
            num_indices,
            params,
            ty: ty.head.ty,
            constructors,
            rec_name: rec.head.name,
            rec_params,
            rec_ty: rec.head.ty,
            rec_k: rec.k,
            rec_rules,
            prechecked: None,
        }))
    }

    fn extract_owned_ind(&mut self, ind: &Inductive<'_>) -> Box<OwnedInductive> {
        let mut types = Vec::with_capacity(ind.types.len());
        for ty in &ind.types {
            self.mark_name(ty.head.name);
            let params = self.collect_ids(ty.head.params);
            let all = self.collect_ids(ty.all);
            let ctors = self.collect_ids(ty.ctors);
            types.push(OwnedIndType {
                head: OwnedHead {
                    name: ty.head.name,
                    params,
                    ty: ty.head.ty,
                },
                num_params: ty.num_params,
                num_indices: ty.num_indices,
                all,
                ctors,
                num_nested: ty.num_nested,
                is_unsafe: ty.is_unsafe,
            });
        }
        let mut ctors = Vec::with_capacity(ind.ctors.len());
        for ctor in &ind.ctors {
            self.mark_name(ctor.head.name);
            self.mark_name(ctor.induct);
            let params = self.collect_ids(ctor.head.params);
            ctors.push(OwnedIndCtor {
                head: OwnedHead {
                    name: ctor.head.name,
                    params,
                    ty: ctor.head.ty,
                },
                induct: ctor.induct,
                cidx: ctor.cidx,
                num_params: ctor.num_params,
                num_fields: ctor.num_fields,
                is_unsafe: ctor.is_unsafe,
            });
        }
        let mut recs = Vec::with_capacity(ind.recs.len());
        for rec in &ind.recs {
            self.mark_name(rec.head.name);
            let params = self.collect_ids(rec.head.params);
            let all = self.collect_ids(rec.all);
            let mut rules = Vec::with_capacity(rec.rules.len());
            for rule in &rec.rules {
                self.mark_name(rule.ctor);
                rules.push((rule.ctor, rule.rhs, rule.nfields));
            }
            recs.push(OwnedIndRec {
                head: OwnedHead {
                    name: rec.head.name,
                    params,
                    ty: rec.head.ty,
                },
                num_params: rec.num_params,
                num_indices: rec.num_indices,
                num_motives: rec.num_motives,
                num_minors: rec.num_minors,
                all,
                k: rec.k,
                is_unsafe: rec.is_unsafe,
                rules,
            });
        }
        Box::new(OwnedInductive { types, ctors, recs })
    }
}

impl<'a> Visit<'a> for SuszFastVisit {
    type Error = Error;

    #[inline(always)]
    fn name(&mut self, id: u32, prefix: u32, part: Component<'a>) -> Result<()> {
        if (id as usize) >= self.total_in {
            self.count_overflow = true;
            return Ok(());
        }
        let rec = match part {
            Component::Str(s) => {
                let slen = s.len();
                if self.zero_copy_names
                    && (s.as_ptr() as usize) >= self.bytes_base
                    && (s.as_ptr() as usize) + slen <= self.bytes_base + self.bytes_len
                {
                    let off = (s.as_ptr() as usize - self.bytes_base) as u32;
                    CompactRawName::str_seg(prefix, off, slen as u32, 0)
                } else {
                    let off = u32::try_from(self.overflow_name_bytes.len())
                        .map_err(|_| invalid("name string pool overflow"))?;
                    self.overflow_name_bytes.extend_from_slice(s.as_bytes());
                    CompactRawName::str_seg(prefix, off, slen as u32, 1)
                }
            }
            Component::Num(n) => {
                let _ = to_usize(n)?;
                CompactRawName::num_seg(prefix, n)
            }
        };
        unsafe {
            self.raw_names.write(id as usize, rec);
        }
        Ok(())
    }

    #[inline(always)]
    fn level(&mut self, id: u32, level: Level) -> Result<()> {
        debug_assert_eq!(id as usize, self.raw_levels.len());
        let rl = match level {
            Level::Succ(a) => RawLevel::Succ(a),
            Level::Max(a, b) => RawLevel::Max(a, b),
            Level::IMax(a, b) => RawLevel::IMax(a, b),
            Level::Param(n) => {
                self.mark_name(n);
                RawLevel::Param(n)
            }
        };
        self.raw_levels.push(rl);
        Ok(())
    }

    #[inline(always)]
    fn expr(&mut self, id: u32, expr: &Expr<'a>) -> Result<()> {
        if (id as usize) >= self.main_exprs {
            self.count_overflow = true;
            return Ok(());
        }
        debug_assert_eq!(id as usize, self.cursor.index());
        let node = match expr {
            Expr::App(Ref::Main(f), Ref::Main(a)) => unsafe {
                Node::App(
                    ExprId::from_raw_unchecked(*f + 1),
                    ExprId::from_raw_unchecked(*a + 1),
                )
            },
            Expr::Lam(bi, _, Ref::Main(t), Ref::Main(b)) => {
                if *bi > 3 {
                    return Err(invalid("invalid binder info in Susz record"));
                }
                unsafe {
                    Node::Lam(
                        ExprId::from_raw_unchecked(*t + 1),
                        ExprId::from_raw_unchecked(*b + 1),
                    )
                }
            }
            Expr::Pi(bi, _, Ref::Main(t), Ref::Main(b)) => {
                if *bi > 3 {
                    return Err(invalid("invalid binder info in Susz record"));
                }
                unsafe {
                    Node::Pi(
                        ExprId::from_raw_unchecked(*t + 1),
                        ExprId::from_raw_unchecked(*b + 1),
                    )
                }
            }
            Expr::BVar(n) => Node::Bvar(to_usize(*n)?),
            Expr::Sort(l) => {
                self.main_patches.push(MainPatch::Sort { slot: id, lvl: *l });
                Node::Bvar(0)
            }
            Expr::Const(n, us) => {
                self.mark_name(*n);
                let us_off = self.us_pool.len() as u32;
                let mut us_len = 0u16;
                for u in us.iter() {
                    self.us_pool.push(u);
                    us_len = us_len
                        .checked_add(1)
                        .ok_or_else(|| invalid("universe level list too long"))?;
                }
                if us_len >= 2 {
                    self.main_multi_patches.push((id, *n, us_off, us_len));
                } else {
                    self.main_patches.push(MainPatch::Const {
                        slot: id,
                        name: *n,
                        us_off,
                        us_len,
                    });
                }
                Node::Bvar(0)
            }
            Expr::Let(_, Ref::Main(t), Ref::Main(v), Ref::Main(b)) => unsafe {
                Node::Let(
                    ExprId::from_raw_unchecked(*t + 1),
                    ExprId::from_raw_unchecked(*v + 1),
                    ExprId::from_raw_unchecked(*b + 1),
                )
            },
            Expr::Nat(bytes) => {
                let lit = match try_inline_nat_le(bytes) {
                    Some(v) => v,
                    None => Kernel::nat_lit_from_le_bytes(bytes)?,
                };
                Node::Nat(lit)
            }
            Expr::Str(s) => Node::String(StrLit::new(s)),
            Expr::Proj(n, idx, Ref::Main(s)) => {
                let idx_u32 = u32::try_from(*idx)
                    .map_err(|_| invalid("projection index out of range"))?;
                self.mark_name(*n);
                self.main_patches.push(MainPatch::Proj {
                    slot: id,
                    name: *n,
                    idx: idx_u32,
                    st: *s,
                });
                Node::Bvar(0)
            }
            _ => return Err(invalid("unexpected block reference in MAIN expression")),
        };
        unsafe {
            self.cursor.push(node);
        }
        Ok(())
    }

    #[inline(always)]
    fn open_block(&mut self, _block: &BlockRef) -> bool {
        // Proof blocks are decoded in parallel in Phase 3 directly into `Arena`.
        false
    }

    fn decl(&mut self, index: u32, _offset: u64, decl: &Decl<'a>) -> Result<()> {
        if self.count_overflow {
            return Ok(());
        }
        match decl {
            Decl::Quot { head, kind } => {
                if *kind > 3 {
                    return Err(invalid(format!("invalid quotient kind {kind}")));
                }
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::Quot { kind: *kind },
                });
            }
            Decl::Axiom { head, is_unsafe } => {
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::Axiom {
                        is_unsafe: *is_unsafe,
                    },
                });
            }
            Decl::Defn {
                head,
                value,
                hints,
                safety,
                ..
            } => {
                if *safety > 2 {
                    return Err(invalid(format!("invalid definition safety {safety}")));
                }
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                let height = match hints {
                    Hints::Abbrev => u64::MAX,
                    Hints::Regular(h) => *h,
                    Hints::Opaque => 0,
                };
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::Def {
                        val: *value,
                        safety: *safety,
                        height,
                    },
                });
            }
            Decl::Opaque { head, value, .. } => {
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::Opaque { val: *value },
                });
            }
            Decl::Thm { head, value, .. } => {
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::Thm { val: *value },
                });
            }
            Decl::ThmBlock { head, block, .. } => {
                self.mark_name(head.name);
                let (lp_off, lp_len) = self.push_lp(head.params);
                let decl_vec_idx = self.decls.len();
                self.proof_blocks.push((decl_vec_idx, *block));
                self.total_proof_exprs = self.total_proof_exprs.saturating_add(block.exprs);
                self.decls.push(SuszDecl::Fast {
                    index,
                    name: head.name,
                    lp_off,
                    lp_len,
                    ty: head.ty,
                    kind: SuszFastDecl::ThmBlock { block: *block },
                });
            }
            Decl::Inductive(ind) => {
                if let Some(raw) = self.try_extract_simple_ind(ind) {
                    self.decls.push(SuszDecl::SimpleInd { index, raw });
                } else {
                    let raw = self.extract_owned_ind(ind);
                    self.decls.push(SuszDecl::FallbackInd { index, raw });
                }
            }
        }
        Ok(())
    }
}

fn register_owned_inductive(
    kernel: &mut Kernel,
    ind: &OwnedInductive,
    resolved_names: &[Name],
) -> Result<()> {
    let checkpoint = kernel.checkpoint();
    let res = if ind.types.len() == 1 && ind.types[0].num_nested == 0 {
        register_owned_simple_inductive(kernel, ind, resolved_names)
    } else {
        register_owned_grouped_inductive(kernel, ind, resolved_names)
    };
    if res.is_ok() && kernel.checkpoint() > checkpoint {
        kernel.discard_temporary(checkpoint);
    }
    res
}

fn resolve_name_vec(ids: &[u32], resolved_names: &[Name]) -> Vec<Name> {
    ids.iter().map(|&id| resolved_names[id as usize]).collect()
}

fn register_owned_simple_inductive(
    kernel: &mut Kernel,
    ind: &OwnedInductive,
    resolved_names: &[Name],
) -> Result<()> {
    let ty = &ind.types[0];
    let num_params = to_usize(ty.num_params)?;
    let num_indices = to_usize(ty.num_indices)?;
    let type_name = resolved_names[ty.head.name as usize];
    let type_params = resolve_name_vec(&ty.head.params, resolved_names);
    let type_expr = ExprId::from_raw(ty.head.ty + 1).unwrap();
    if ty.is_unsafe || resolve_name_vec(&ty.all, resolved_names) != [type_name] {
        return Err(invalid("invalid enumeration metadata"));
    }
    let mut constructors = Vec::with_capacity(ind.ctors.len());
    for (i, ctor) in ind.ctors.iter().enumerate() {
        let ctor_name = resolved_names[ctor.head.name as usize];
        let ctor_params = resolve_name_vec(&ctor.head.params, resolved_names);
        let ctor_ty = ExprId::from_raw(ctor.head.ty + 1).unwrap();
        if ctor.is_unsafe
            || to_usize(ctor.num_params)? != num_params
            || to_usize(ctor.cidx)? != i
            || resolved_names[ctor.induct as usize] != type_name
            || ctor_params != type_params
        {
            return Err(invalid("invalid enumeration constructor metadata"));
        }
        let fields = to_usize(ctor.num_fields)?;
        if fields > 512 {
            return Err(invalid("unsupported: more than 512 constructor fields"));
        }
        constructors.push((ctor_name, ctor_ty, fields));
    }
    if resolve_name_vec(&ty.ctors, resolved_names)
        .iter()
        .ne(constructors.iter().map(|(name, _, _)| name))
    {
        return Err(invalid("invalid enumeration constructor list"));
    }
    let mut recursors = Vec::with_capacity(ind.recs.len());
    for rec in &ind.recs {
        let rec_name = resolved_names[rec.head.name as usize];
        let rec_params = resolve_name_vec(&rec.head.params, resolved_names);
        let rec_ty = ExprId::from_raw(rec.head.ty + 1).unwrap();
        if rec.is_unsafe
            || to_usize(rec.num_params)? != num_params
            || to_usize(rec.num_indices)? != num_indices
            || rec.num_motives != 1
            || to_usize(rec.num_minors)? != ind.ctors.len()
            || resolve_name_vec(&rec.all, resolved_names) != [type_name]
        {
            return Err(invalid("invalid enumeration recursor metadata"));
        }
        let mut rules = Vec::with_capacity(rec.rules.len());
        for &(ctor_id, rhs_id, nfields) in &rec.rules {
            rules.push((
                resolved_names[ctor_id as usize],
                ExprId::from_raw(rhs_id + 1).unwrap(),
                to_usize(nfields)?,
            ));
        }
        recursors.push(SimpleRecursor {
            name: rec_name,
            params: rec_params,
            ty: rec_ty,
            k: rec.k,
            rules,
        });
    }
    kernel.add_simple_inductive(SimpleInductive {
        name: type_name,
        num_params,
        num_indices,
        params: type_params,
        ty: type_expr,
        constructors,
        recursors,
    })
}

fn register_owned_grouped_inductive(
    kernel: &mut Kernel,
    ind: &OwnedInductive,
    resolved_names: &[Name],
) -> Result<()> {
    if ind.types.is_empty() {
        return Err(invalid("empty inductive block"));
    }
    let members: Vec<Name> = ind
        .types
        .iter()
        .map(|ty| resolved_names[ty.head.name as usize])
        .collect();
    let mut block = Vec::with_capacity(ind.types.len());
    let mut total = 0usize;
    for ty in &ind.types {
        let type_name = resolved_names[ty.head.name as usize];
        let type_params = resolve_name_vec(&ty.head.params, resolved_names);
        let type_expr = ExprId::from_raw(ty.head.ty + 1).unwrap();
        if ty.is_unsafe || resolve_name_vec(&ty.all, resolved_names) != members {
            return Err(invalid("invalid inductive block membership"));
        }
        let num_params = to_usize(ty.num_params)?;
        let mut constructors = Vec::new();
        for ctor in &ind.ctors {
            if resolved_names[ctor.induct as usize] != type_name {
                continue;
            }
            let ctor_name = resolved_names[ctor.head.name as usize];
            let ctor_params = resolve_name_vec(&ctor.head.params, resolved_names);
            let ctor_ty = ExprId::from_raw(ctor.head.ty + 1).unwrap();
            if ctor.is_unsafe
                || to_usize(ctor.num_params)? != num_params
                || to_usize(ctor.cidx)? != constructors.len()
                || ctor_params != type_params
            {
                return Err(invalid("invalid grouped constructor metadata"));
            }
            constructors.push((ctor_name, ctor_ty, to_usize(ctor.num_fields)?));
        }
        let ctor_names = resolve_name_vec(&ty.ctors, resolved_names);
        if ctor_names
            .iter()
            .ne(constructors.iter().map(|(name, _, _)| name))
        {
            return Err(invalid("invalid grouped constructor membership"));
        }
        total += constructors.len();
        block.push((
            SimpleInductive {
                name: type_name,
                params: type_params,
                ty: type_expr,
                num_params,
                num_indices: to_usize(ty.num_indices)?,
                constructors,
                recursors: Vec::new(),
            },
            to_usize(ty.num_nested)?,
        ));
    }
    if total != ind.ctors.len() {
        return Err(invalid("orphan constructor in inductive block"));
    }
    let mut recursors = Vec::with_capacity(ind.recs.len());
    for rec in &ind.recs {
        let rec_name = resolved_names[rec.head.name as usize];
        let rec_params = resolve_name_vec(&rec.head.params, resolved_names);
        let rec_ty = ExprId::from_raw(rec.head.ty + 1).unwrap();
        if rec.is_unsafe
            || resolve_name_vec(&rec.all, resolved_names) != members
            || to_usize(rec.num_motives)? != ind.recs.len()
            || to_usize(rec.num_params)? != block[0].0.num_params
        {
            return Err(invalid("invalid grouped recursor metadata"));
        }
        let mut rules = Vec::with_capacity(rec.rules.len());
        for &(ctor_id, rhs_id, nfields) in &rec.rules {
            rules.push((
                resolved_names[ctor_id as usize],
                ExprId::from_raw(rhs_id + 1).unwrap(),
                to_usize(nfields)?,
            ));
        }
        recursors.push(SimpleRecursor {
            name: rec_name,
            params: rec_params,
            ty: rec_ty,
            k: rec.k,
            rules,
        });
    }
    let total_rules = recursors.iter().map(|rec| rec.rules.len()).sum::<usize>();
    if ind
        .recs
        .iter()
        .any(|rec| rec.num_minors != total_rules as u64)
    {
        return Err(invalid("invalid grouped recursor minor count"));
    }
    kernel.check_inductive_block(block, recursors)
}

fn check_susz_fast(
    bytes: Arc<FileBytes>,
    file: File<'_>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    let timing = std::env::var("AITP_LOAD_TIMING").is_ok_and(|v| v == "1");
    let t0 = Instant::now();
    let load_span = crate::profiler::enter_span("load_susz");

    kernel.disable_arena_index();
    kernel.defer_checks();

    let max_cap = bytes.len();
    let total_in = (file.counts[0] as usize).min(max_cap).max(1);
    let total_il = (file.counts[1] as usize).min(max_cap).max(1);
    let main_exprs = (file.counts[2] as usize).min(max_cap);
    let est_decls = (file.counts[3] as usize).min(max_cap);

    let raw_names = RawNameSlab::alloc(total_in)
        .ok_or_else(|| invalid("failed to allocate Susz name table"))?;
    unsafe {
        raw_names.write(0, CompactRawName::ANON);
    }
    let mut needed_in = vec![0u8; total_in];
    needed_in[0] = 1;

    let mut raw_levels = Vec::with_capacity(total_il);
    raw_levels.push(RawLevel::Zero);

    let (arena_start, main_writer) = kernel.prepare_unindexed_batch(main_exprs);
    debug_assert_eq!(arena_start, 0);
    let cursor = main_writer.seq_cursor(0, main_exprs);

    let bytes_slice: &[u8] = &bytes[..];
    let mut visit = SuszFastVisit {
        bytes_base: bytes_slice.as_ptr() as usize,
        bytes_len: bytes_slice.len(),
        zero_copy_names: bytes_slice.len() <= u32::MAX as usize,
        raw_names,
        total_in,
        overflow_name_bytes: Vec::new(),
        needed_in,
        raw_levels,
        cursor,
        main_exprs,
        main_patches: Vec::with_capacity(main_exprs / 6),
        main_multi_patches: Vec::with_capacity(main_exprs / 64),
        us_pool: Vec::with_capacity(main_exprs / 12),
        lp_pool: Vec::with_capacity(est_decls),
        decls: Vec::with_capacity(est_decls),
        proof_blocks: Vec::with_capacity(est_decls),
        total_proof_exprs: 0,
        count_overflow: false,
    };

    let decoded = match decode(&file, &mut visit) {
        Ok(d) => d,
        Err(Stop::File(failure)) => return Err(susz_failure(failure)),
        Err(Stop::Visitor(err)) => return Err(err),
    };
    drop(file);
    if visit.count_overflow || visit.cursor.index() != main_exprs {
        return Err(invalid("susz MAIN count mismatch"));
    }
    unsafe {
        kernel.commit_unindexed_batch(main_exprs);
    }
    let t1 = Instant::now();

    let SuszFastVisit {
        raw_names,
        overflow_name_bytes,
        needed_in,
        raw_levels,
        main_patches,
        main_multi_patches,
        us_pool,
        lp_pool,
        mut decls,
        proof_blocks,
        total_proof_exprs,
        ..
    } = visit;

    // Phase 2a: Parallel 32-shard `Name` interning (only referenced names!).
    let needed_atomic: &[AtomicU8] = unsafe {
        std::slice::from_raw_parts(needed_in.as_ptr() as *const AtomicU8, needed_in.len())
    };
    let slab_slices: [&[u8]; 2] = [&bytes[..], overflow_name_bytes.as_slice()];
    let (resolved_names, nat_names, mut max_name_bound) =
        resolve_names_parallel(raw_names.as_slice(), &slab_slices, needed_atomic, threads);
    let t2 = Instant::now();

    // Phase 2b: Resolve `Level`s and precompute 1-element `[u]` `Levels` table
    // (gives every worker lock-free O(1) lookup for both MAIN and PROOFS).
    let mut resolved_levels: Vec<Univ> = Vec::with_capacity(raw_levels.len());
    for rl in &raw_levels {
        let u = match *rl {
            RawLevel::Zero => Univ::ZERO,
            RawLevel::Succ(a) => Univ::succ(resolved_levels[a as usize]),
            RawLevel::Max(a, b) => {
                Univ::max(resolved_levels[a as usize], resolved_levels[b as usize])
            }
            RawLevel::IMax(a, b) => {
                Univ::imax(resolved_levels[a as usize], resolved_levels[b as usize])
            }
            RawLevel::Param(n) => Univ::param(resolved_names[n as usize]),
        };
        resolved_levels.push(u);
    }
    drop(raw_levels);
    let empty_levels = Levels::EMPTY;
    let mut single_levels: Vec<Levels> = Vec::with_capacity(resolved_levels.len());
    for &u in &resolved_levels {
        single_levels.push(Levels::from_univs(&[u]));
    }
    let t3 = Instant::now();

    // Phase 3: Parallel `MAIN` patching + parallel `PROOFS` block decoding directly
    // into `Arena::nodes` (2 MiB THP `BulkSlab` #2).
    let total_proof_usize = usize::try_from(total_proof_exprs)
        .map_err(|_| invalid("proof expression count overflow"))?;
    if main_exprs
        .checked_add(total_proof_usize)
        .is_none_or(|sum| sum >= u32::MAX as usize)
    {
        return Err(invalid("expression arena index overflow"));
    }

    // Compute disjoint `[rel_start..rel_start + block.exprs)` for every `ThmBlock`.
    // Partition large blocks (`>= 512` exprs) to the front so P-cores start them
    // immediately and slow LP-E cores never stall the tail barrier.
    let mut large_jobs: Vec<(usize, BlockRef, usize)> = Vec::new();
    let mut small_jobs: Vec<(usize, BlockRef, usize)> = Vec::with_capacity(proof_blocks.len());
    let mut block_root_for_decl: Vec<u32> = vec![0; decls.len()];
    let mut rel_cursor = 0usize;
    for (decl_vec_idx, block) in proof_blocks {
        let count = block.exprs as usize;
        if count >= 512 {
            large_jobs.push((decl_vec_idx, block, rel_cursor));
        } else {
            small_jobs.push((decl_vec_idx, block, rel_cursor));
        }
        rel_cursor += count;
        block_root_for_decl[decl_vec_idx] = (main_exprs + rel_cursor) as u32; // raw ExprId (1-based)
    }
    debug_assert_eq!(rel_cursor, total_proof_usize);
    let mut block_jobs = Vec::with_capacity(large_jobs.len() + small_jobs.len());
    block_jobs.extend_from_slice(&large_jobs);
    block_jobs.extend_from_slice(&small_jobs);
    drop(large_jobs);
    drop(small_jobs);

    let (proof_base, writer) = kernel.prepare_unindexed_batch(total_proof_usize);
    debug_assert_eq!(proof_base, main_exprs);

    struct ProofWorkerOut {
        patches: Vec<ProofPatch>,
        us_pool: Vec<u32>,
        /// Earliest structural (non-RuleP) failure seen by this worker.
        structural_err: Option<(usize, Error)>,
        /// Declaration-level (`RuleP` / visitor) failures by `decl_vec_idx`.
        decl_errs: Vec<(usize, BlockRef, Error)>,
    }

    let n_workers = threads.min(24).max(1);
    let mut worker_outs: Vec<Option<ProofWorkerOut>> = (0..n_workers).map(|_| None).collect();
    let next_block = AtomicUsize::new(0);
    let next_patch_chunk = AtomicUsize::new(0);
    let main_patch_chunk_size = 16_384usize;
    let num_main_patch_chunks = main_patches.len().div_ceil(main_patch_chunk_size);
    let bytes_ref: &[u8] = &bytes[..];
    let bytes_base = bytes_ref.as_ptr() as usize;
    let state_ref = &decoded.state;

    std::thread::scope(|scope| {
        let main_patches = &main_patches;
        let us_pool = &us_pool;
        let resolved_names = &resolved_names;
        let resolved_levels = &resolved_levels;
        let single_levels = &single_levels;
        let needed_in = &needed_in;
        let block_jobs = &block_jobs;
        let next_block = &next_block;
        let next_patch_chunk = &next_patch_chunk;

        for slot in worker_outs.iter_mut() {
            scope.spawn(move || {
                // 3a: Parallel patch of `MAIN` `Sort` / `Proj` / `Const(us_len <= 1)`.
                loop {
                    let cidx = next_patch_chunk.fetch_add(1, Ordering::Relaxed);
                    if cidx >= num_main_patch_chunks {
                        break;
                    }
                    let start = cidx * main_patch_chunk_size;
                    let end = (start + main_patch_chunk_size).min(main_patches.len());
                    for p in &main_patches[start..end] {
                        let (slot, node) = match *p {
                            MainPatch::Const {
                                slot,
                                name,
                                us_off,
                                us_len,
                            } => {
                                let levels = match us_len {
                                    0 => empty_levels,
                                    1 => single_levels[us_pool[us_off as usize] as usize],
                                    _ => continue,
                                };
                                (slot, Node::Const(resolved_names[name as usize], levels))
                            }
                            MainPatch::Sort { slot, lvl } => {
                                (slot, Node::Sort(resolved_levels[lvl as usize]))
                            }
                            MainPatch::Proj {
                                slot,
                                name,
                                idx,
                                st,
                            } => (
                                slot,
                                Node::Proj(resolved_names[name as usize], idx, unsafe {
                                    ExprId::from_raw_unchecked(st + 1)
                                }),
                            ),
                        };
                        unsafe {
                            writer.write_one(slot as usize, node);
                        }
                    }
                }

                // 3b: Parallel work-stealing decode of `PROOFS` blocks directly into `Arena`.
                let mut patches = Vec::with_capacity(4096);
                let mut w_us_pool = Vec::with_capacity(4096);
                let mut structural_err: Option<(usize, Error)> = None;
                let mut decl_errs: Vec<(usize, BlockRef, Error)> = Vec::new();
                let total_jobs = block_jobs.len();

                loop {
                    let cur = next_block.load(Ordering::Relaxed);
                    if cur >= total_jobs {
                        break;
                    }
                    let rem = total_jobs - cur;
                    let batch = if rem > 32_768 {
                        64
                    } else if rem > 2048 {
                        16
                    } else {
                        4
                    };
                    let bstart = next_block.fetch_add(batch, Ordering::Relaxed);
                    if bstart >= total_jobs {
                        break;
                    }
                    let bend = (bstart + batch).min(total_jobs);
                    for &(decl_vec_idx, block, rel_start) in &block_jobs[bstart..bend] {
                        let abs_start = proof_base + rel_start;
                        let abs_end = abs_start + block.exprs as usize;
                        let mut cursor = writer.seq_cursor(abs_start, abs_end);

                        let res = decode_block(bytes_ref, state_ref, block, |k, expr| {
                            let cur_slot = (abs_start + k as usize) as u32;
                            #[inline(always)]
                            fn resolve_r(abs_start: usize, r: Ref) -> ExprId {
                                match r {
                                    Ref::Main(id) => unsafe { ExprId::from_raw_unchecked(id + 1) },
                                    Ref::Block(b) => unsafe {
                                        ExprId::from_raw_unchecked((abs_start + b as usize) as u32 + 1)
                                    },
                                }
                            }
                            let node = match expr {
                                Expr::App(f, a) => {
                                    Node::App(resolve_r(abs_start, *f), resolve_r(abs_start, *a))
                                }
                                Expr::Lam(bi, _, t, b) => {
                                    if *bi > 3 {
                                        return Err(invalid("invalid binder info in Susz record"));
                                    }
                                    Node::Lam(resolve_r(abs_start, *t), resolve_r(abs_start, *b))
                                }
                                Expr::Pi(bi, _, t, b) => {
                                    if *bi > 3 {
                                        return Err(invalid("invalid binder info in Susz record"));
                                    }
                                    Node::Pi(resolve_r(abs_start, *t), resolve_r(abs_start, *b))
                                }
                                Expr::BVar(n) => Node::Bvar(to_usize(*n)?),
                                Expr::Sort(l) => Node::Sort(resolved_levels[*l as usize]),
                                Expr::Const(n, us) => {
                                    let n_idx = *n as usize;
                                    let ulen = us.len();
                                    if needed_in.get(n_idx).copied().unwrap_or(0) != 0 && ulen <= 1
                                    {
                                        let levels = if ulen == 0 {
                                            empty_levels
                                        } else {
                                            let u0 = us.iter().next().unwrap();
                                            single_levels[u0 as usize]
                                        };
                                        Node::Const(resolved_names[n_idx], levels)
                                    } else {
                                        let us_off = w_us_pool.len() as u32;
                                        let mut us_len = 0u16;
                                        for u in us.iter() {
                                            w_us_pool.push(u);
                                            us_len = us_len.checked_add(1).ok_or_else(|| {
                                                invalid("universe level list too long")
                                            })?;
                                        }
                                        patches.push(ProofPatch::ConstMulti {
                                            slot: cur_slot,
                                            name: *n,
                                            us_off,
                                            us_len,
                                        });
                                        Node::Bvar(0)
                                    }
                                }
                                Expr::Let(_, t, v, b) => Node::Let(
                                    resolve_r(abs_start, *t),
                                    resolve_r(abs_start, *v),
                                    resolve_r(abs_start, *b),
                                ),
                                Expr::Nat(nb) => match try_inline_nat_le(nb) {
                                    Some(lit) => Node::Nat(lit),
                                    None => {
                                        let off = nb.as_ptr() as usize - bytes_base;
                                        patches.push(ProofPatch::BigNat {
                                            slot: cur_slot,
                                            off,
                                            len: nb.len(),
                                        });
                                        Node::Bvar(0)
                                    }
                                },
                                Expr::Str(s) => {
                                    let off = s.as_ptr() as usize - bytes_base;
                                    patches.push(ProofPatch::Str {
                                        slot: cur_slot,
                                        off,
                                        len: s.len(),
                                    });
                                    Node::Bvar(0)
                                }
                                Expr::Proj(n, idx, s) => {
                                    let idx_u32 = u32::try_from(*idx)
                                        .map_err(|_| invalid("projection index out of range"))?;
                                    let rs = resolve_r(abs_start, *s);
                                    let n_idx = *n as usize;
                                    if needed_in.get(n_idx).copied().unwrap_or(0) != 0 {
                                        Node::Proj(resolved_names[n_idx], idx_u32, rs)
                                    } else {
                                        patches.push(ProofPatch::ProjName {
                                            slot: cur_slot,
                                            name: *n,
                                            idx: idx_u32,
                                            st: rs,
                                        });
                                        Node::Bvar(0)
                                    }
                                }
                            };
                            unsafe {
                                cursor.push(node);
                            }
                            Ok(())
                        });

                        if let Err(stop) = res {
                            // Zero-fill any uninitialized tail slots in this block so `Arena`
                            // stays completely initialized even on error paths.
                            while cursor.index() < cursor.end() {
                                unsafe {
                                    cursor.push(Node::Bvar(0));
                                }
                            }
                            match stop {
                                Stop::File(f) if f.class != Class::RuleP => {
                                    if structural_err
                                        .as_ref()
                                        .is_none_or(|(prev, _)| decl_vec_idx < *prev)
                                    {
                                        structural_err = Some((decl_vec_idx, susz_failure(f)));
                                    }
                                }
                                Stop::File(f) => {
                                    decl_errs.push((decl_vec_idx, block, susz_failure(f)));
                                }
                                Stop::Visitor(err) => {
                                    decl_errs.push((decl_vec_idx, block, err));
                                }
                            }
                        }
                    }
                }

                *slot = Some(ProofWorkerOut {
                    patches,
                    us_pool: w_us_pool,
                    structural_err,
                    decl_errs,
                });
            });
        }
    });

    unsafe {
        kernel.commit_unindexed_batch(total_proof_usize);
    }
    let t4 = Instant::now();

    // Check for any structural proof-block failure (file-level rejection).
    let mut earliest_structural: Option<(usize, Error)> = None;
    let mut deferred_block_errs: HashMap<usize, BlockRef> = HashMap::default();
    for out in worker_outs.iter_mut().flatten() {
        if let Some((idx, err)) = out.structural_err.take()
            && earliest_structural
                .as_ref()
                .is_none_or(|(prev, _)| idx < *prev)
        {
            earliest_structural = Some((idx, err));
        }
        for (idx, block, _err) in out.decl_errs.drain(..) {
            deferred_block_errs.insert(idx, block);
        }
    }
    if let Some((_, err)) = earliest_structural {
        return Err(err);
    }

    // Phase 3c: Main-thread resolution of rare `us_len >= 2`, `Str`, `BigNat`,
    // and any unreferenced names in hostile blocks.
    let mut pair_cache: HashMap<(u32, u32), Levels> = HashMap::default();
    let mut u_buf: Vec<Univ> = Vec::with_capacity(8);
    let mut name_stack: Vec<u32> = Vec::new();
    let mut name_buf: Vec<u8> = Vec::new();
    let mut resolve_levels_slice = |pool: &[u32], off: u32, len: u16| -> Levels {
        match len {
            0 => empty_levels,
            1 => single_levels[pool[off as usize] as usize],
            2 => {
                let u0 = pool[off as usize];
                let u1 = pool[off as usize + 1];
                *pair_cache.entry((u0, u1)).or_insert_with(|| {
                    Levels::from_univs(&[
                        resolved_levels[u0 as usize],
                        resolved_levels[u1 as usize],
                    ])
                })
            }
            _ => {
                u_buf.clear();
                for &u in &pool[off as usize..off as usize + len as usize] {
                    u_buf.push(resolved_levels[u as usize]);
                }
                Levels::from_univs(&u_buf)
            }
        }
    };

    for &(slot, name, us_off, us_len) in &main_multi_patches {
        let levels = resolve_levels_slice(&us_pool, us_off, us_len);
        unsafe {
            writer.write_one(slot as usize, Node::Const(resolved_names[name as usize], levels));
        }
    }
    drop(main_multi_patches);

    let slab_slices_main: [&[u8]; 2] = [&bytes[..], overflow_name_bytes.as_slice()];
    let mut resolve_maybe_unseen_name = |n: u32| -> Name {
        let idx = n as usize;
        if needed_in.get(idx).copied().unwrap_or(0) != 0 {
            return resolved_names[idx];
        }
        format_raw_name(
            n,
            raw_names.as_slice(),
            &slab_slices_main,
            &mut name_stack,
            &mut name_buf,
        );
        let s = unsafe { std::str::from_utf8_unchecked(&name_buf) };
        let interned = Name::new(s);
        max_name_bound = max_name_bound.max(interned.raw() as usize + 1);
        interned
    };

    for out in worker_outs.iter().flatten() {
        for p in &out.patches {
            let (slot, node) = match *p {
                ProofPatch::ConstMulti {
                    slot,
                    name,
                    us_off,
                    us_len,
                } => {
                    let levels = resolve_levels_slice(&out.us_pool, us_off, us_len);
                    let nm = resolve_maybe_unseen_name(name);
                    (slot, Node::Const(nm, levels))
                }
                ProofPatch::ProjName {
                    slot,
                    name,
                    idx,
                    st,
                } => {
                    let nm = resolve_maybe_unseen_name(name);
                    (slot, Node::Proj(nm, idx, st))
                }
                ProofPatch::Str { slot, off, len } => {
                    let s = unsafe { std::str::from_utf8_unchecked(&bytes[off..off + len]) };
                    (slot, Node::String(StrLit::new(s)))
                }
                ProofPatch::BigNat { slot, off, len } => {
                    let lit = Kernel::nat_lit_from_le_bytes(&bytes[off..off + len])?;
                    (slot, Node::Nat(lit))
                }
            };
            unsafe {
                writer.write_one(slot as usize, node);
            }
        }
    }

    // Free all temporary load tables BEFORE checking (including `mmap`ping out
    // the Susz file on the 100% common valid-file path!).
    drop(worker_outs);
    drop(main_patches);
    drop(us_pool);
    drop(block_jobs);
    drop(single_levels);
    drop(raw_names);
    drop(overflow_name_bytes);
    drop(needed_in);
    let fallback_ctx_bytes = if deferred_block_errs.is_empty() {
        drop(bytes);
        None
    } else {
        Some((bytes, decoded.state, resolved_levels))
    };

    // Phase 4a: Parallel read-only precheck of all `RawSimpleInductive` declarations.
    let arena_ref = kernel.arena();
    let simple_ind_indices: Vec<usize> = decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| matches!(d, SuszDecl::SimpleInd { .. }).then_some(i))
        .collect();
    if !simple_ind_indices.is_empty() {
        let decls_ptr = decls.as_mut_ptr() as usize;
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let resolved_names = &resolved_names;
            let simple_ind_indices = &simple_ind_indices;
            let next = &next;
            for _ in 0..n_workers.min(simple_ind_indices.len()) {
                scope.spawn(move || {
                    let mut domains_buf = Vec::with_capacity(64);
                    let mut stack = Vec::with_capacity(128);
                    let mut seen = HashSet::default();
                    loop {
                        let k = next.fetch_add(16, Ordering::Relaxed);
                        if k >= simple_ind_indices.len() {
                            break;
                        }
                        let end = (k + 16).min(simple_ind_indices.len());
                        for &di in &simple_ind_indices[k..end] {
                            // SAFETY: every index in `simple_ind_indices` is unique and claimed once.
                            let d = unsafe { &mut *(decls_ptr as *mut SuszDecl).add(di) };
                            if let SuszDecl::SimpleInd { raw, .. } = d {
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
    }
    let t5 = Instant::now();

    // Phase 4b: Register all declarations in exact file order using shared `loader`!
    kernel.reserve_decls(decls.len());
    kernel.reserve_local_fast(max_name_bound);
    let mut params_cache = ParamsCache::new();
    let mut decl_count = 0usize;
    let mut n_ind_pre = 0usize;
    let mut n_ind_fall = 0usize;
    let mut n_ind_grp = 0usize;
    let mut err_blocks_map: HashMap<Name, BlockRef> = HashMap::default();

    for (decl_vec_idx, d) in decls.iter().enumerate() {
        let (index, res, needs_discard): (u32, Result<()>, bool) = match d {
            SuszDecl::Fast {
                index,
                name,
                lp_off,
                lp_len,
                ty,
                kind,
            } => {
                kernel.set_line(*index as usize + 1);
                let lps = &lp_pool[*lp_off as usize..*lp_off as usize + *lp_len as usize];
                let params = params_cache.resolve_slice(lps, &resolved_names);
                let nm = resolved_names[*name as usize];
                let ty_id = ExprId::from_raw(*ty + 1).unwrap();
                match *kind {
                    SuszFastDecl::ThmBlock { block } => {
                        if deferred_block_errs.contains_key(&decl_vec_idx) {
                            err_blocks_map.insert(nm, block);
                            (
                                *index,
                                kernel.add_susz_thm_block(nm, params, ty_id, block),
                                false,
                            )
                        } else {
                            let val_id = ExprId::from_raw(block_root_for_decl[decl_vec_idx])
                                .unwrap();
                            let (r, disc) = register_fast_decl(
                                kernel,
                                nm,
                                params,
                                ty_id,
                                FastDeclKind::Thm { val: val_id },
                                &nat_names,
                            );
                            (*index, r, disc)
                        }
                    }
                    SuszFastDecl::Thm { val } => {
                        let (r, disc) = register_fast_decl(
                            kernel,
                            nm,
                            params,
                            ty_id,
                            FastDeclKind::Thm {
                                val: ExprId::from_raw(val + 1).unwrap(),
                            },
                            &nat_names,
                        );
                        (*index, r, disc)
                    }
                    SuszFastDecl::Def {
                        val,
                        safety,
                        height,
                    } => {
                        let (r, disc) = register_fast_decl(
                            kernel,
                            nm,
                            params,
                            ty_id,
                            FastDeclKind::Def {
                                val: ExprId::from_raw(val + 1).unwrap(),
                                safety,
                                height,
                            },
                            &nat_names,
                        );
                        (*index, r, disc)
                    }
                    SuszFastDecl::Axiom { is_unsafe } => {
                        let (r, disc) = register_fast_decl(
                            kernel,
                            nm,
                            params,
                            ty_id,
                            FastDeclKind::Axiom { is_unsafe },
                            &nat_names,
                        );
                        (*index, r, disc)
                    }
                    SuszFastDecl::Opaque { val } => {
                        let (r, disc) = register_fast_decl(
                            kernel,
                            nm,
                            params,
                            ty_id,
                            FastDeclKind::Opaque {
                                val: ExprId::from_raw(val + 1).unwrap(),
                            },
                            &nat_names,
                        );
                        (*index, r, disc)
                    }
                    SuszFastDecl::Quot { kind } => {
                        let (r, disc) = register_fast_decl(
                            kernel,
                            nm,
                            params,
                            ty_id,
                            FastDeclKind::Quot { kind },
                            &nat_names,
                        );
                        (*index, r, disc)
                    }
                }
            }
            SuszDecl::SimpleInd { index, raw } => {
                kernel.set_line(*index as usize + 1);
                let (r, used_pre) = register_raw_simple_inductive(kernel, raw, &resolved_names);
                if used_pre {
                    n_ind_pre += 1;
                } else {
                    n_ind_fall += 1;
                }
                (*index, r, false)
            }
            SuszDecl::FallbackInd { index, raw } => {
                kernel.set_line(*index as usize + 1);
                n_ind_grp += 1;
                (
                    *index,
                    register_owned_inductive(kernel, raw, &resolved_names),
                    false,
                )
            }
        };

        if let Err(err) = res {
            if !skip_checks {
                if let Some((fb_bytes, fb_state, fb_levels)) = fallback_ctx_bytes
                    && !err_blocks_map.is_empty()
                {
                    let main_expr_ids: Vec<ExprId> = (0..main_exprs as u32)
                        .map(|i| ExprId::from_raw(i + 1).unwrap())
                        .collect();
                    let ctx = Arc::new(SuszProofContext {
                        bytes: fb_bytes,
                        state: fb_state,
                        names: resolved_names,
                        levels: fb_levels,
                        exprs: main_expr_ids,
                        blocks: err_blocks_map,
                    });
                    kernel.set_susz_context(ctx);
                }
                let tasks = kernel.take_tasks();
                if let Some(failure) = crate::scheduler::check_parallel(kernel, tasks, threads) {
                    return Err(failure);
                }
            }
            let _ = index;
            return Err(err);
        }
        if needs_discard {
            let cp = kernel.checkpoint();
            kernel.discard_temporary(cp);
        }
        decl_count += 1;
    }

    drop(load_span);
    let t6 = Instant::now();
    if timing {
        eprintln!(
            "[aitp susz_timing] total={:.3}s | main={:.3}s names={:.3}s levels={:.3}s proofs_par={:.3}s patch+ind={:.3}s decls={:.3}s (pre={n_ind_pre} fall={n_ind_fall} grp={n_ind_grp})",
            (t6 - t0).as_secs_f64(),
            (t1 - t0).as_secs_f64(),
            (t2 - t1).as_secs_f64(),
            (t3 - t2).as_secs_f64(),
            (t4 - t3).as_secs_f64(),
            (t5 - t4).as_secs_f64(),
            (t6 - t5).as_secs_f64(),
        );
    }

    if !skip_checks {
        if let Some((fb_bytes, fb_state, fb_levels)) = fallback_ctx_bytes
            && !err_blocks_map.is_empty()
        {
            let main_expr_ids: Vec<ExprId> = (0..main_exprs as u32)
                .map(|i| ExprId::from_raw(i + 1).unwrap())
                .collect();
            let ctx = Arc::new(SuszProofContext {
                bytes: fb_bytes,
                state: fb_state,
                names: resolved_names,
                levels: fb_levels,
                exprs: main_expr_ids,
                blocks: err_blocks_map,
            });
            kernel.set_susz_context(ctx);
        } else {
            drop(resolved_names);
        }
        drop(decls);
        drop(lp_pool);
        drop(block_root_for_decl);
        let tasks = kernel.take_tasks();
        if let Some(failure) = crate::scheduler::check_parallel(kernel, tasks, threads) {
            return Err(failure);
        }
    }
    Ok(decl_count)
}

// ---------------------------------------------------------------------------
// Simple direct-interning Susz visitor (used for small / single-threaded files)

struct SuszVisit<'k> {
    kernel: &'k mut Kernel,
    lazy_blocks: bool,
    names: Vec<Name>,
    levels: Vec<Univ>,
    exprs: Vec<ExprId>,
    block_exprs: Vec<ExprId>,
    blocks: HashMap<Name, BlockRef>,
    name_buf: String,
    level_buf: Vec<Univ>,
    count: usize,
}

impl SuszVisit<'_> {
    #[inline]
    fn resolve_names(&self, ids: Ids<'_>) -> Vec<Name> {
        let mut out = Vec::with_capacity(usize::try_from(ids.len()).unwrap_or(0));
        for id in ids.iter() {
            out.push(self.names[id as usize]);
        }
        out
    }

    #[inline]
    fn head(&self, head: &Head<'_>) -> (Name, Vec<Name>, ExprId) {
        (
            self.names[head.name as usize],
            self.resolve_names(head.params),
            self.exprs[head.ty as usize],
        )
    }

    fn handle_decl(&mut self, decl: &Decl<'_>) -> Result<()> {
        let _declaration = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
        match decl {
            Decl::Quot { head, kind } => {
                let kind = match kind {
                    0 => "type",
                    1 => "ctor",
                    2 => "lift",
                    3 => "ind",
                    other => return Err(invalid(format!("invalid quotient kind {other}"))),
                };
                let (name, params, ty) = self.head(head);
                self.kernel.add_quotient(kind, name, params, ty)
            }
            Decl::Axiom { head, is_unsafe } => {
                let (name, params, ty) = self.head(head);
                if *is_unsafe {
                    self.kernel.add_untrusted(name, params, ty, None, true)
                } else {
                    self.kernel
                        .add_declaration(name, params, ty, None, false, false)
                }
            }
            Decl::Defn {
                head,
                value,
                hints,
                safety,
                ..
            } => {
                let (name, params, ty) = self.head(head);
                let val = self.exprs[*value as usize];
                match safety {
                    0 => self
                        .kernel
                        .add_declaration(name, params, ty, Some(val), true, false)?,
                    1 => self
                        .kernel
                        .add_untrusted(name, params, ty, Some(val), true)?,
                    2 => self
                        .kernel
                        .add_untrusted(name, params, ty, Some(val), false)?,
                    other => return Err(invalid(format!("invalid definition safety {other}"))),
                }
                let height = match hints {
                    Hints::Abbrev => u64::MAX,
                    Hints::Regular(h) => *h,
                    Hints::Opaque => 0,
                };
                self.kernel.set_height(name, height);
                Ok(())
            }
            Decl::Opaque { head, value, .. } => {
                let (name, params, ty) = self.head(head);
                let val = self.exprs[*value as usize];
                self.kernel
                    .add_declaration(name, params, ty, Some(val), false, false)
            }
            Decl::Thm { head, value, .. } => {
                let (name, params, ty) = self.head(head);
                let val = self.exprs[*value as usize];
                self.kernel
                    .add_declaration(name, params, ty, Some(val), false, true)
            }
            Decl::ThmBlock { head, block, .. } => {
                let (name, params, ty) = self.head(head);
                if self.lazy_blocks {
                    self.blocks.insert(name, *block);
                    self.kernel.add_susz_thm_block(name, params, ty, *block)
                } else {
                    let val = self
                        .block_exprs
                        .last()
                        .copied()
                        .ok_or_else(|| invalid("proof block without a value"))?;
                    self.kernel
                        .add_declaration(name, params, ty, Some(val), false, true)
                }
            }
            Decl::Inductive(ind) => self.handle_inductive(ind),
        }
    }

    fn handle_inductive(&mut self, ind: &Inductive<'_>) -> Result<()> {
        if ind.types.len() == 1 && ind.types[0].num_nested == 0 {
            self.simple_inductive(ind)
        } else {
            self.grouped_inductive(ind)
        }
    }

    fn simple_inductive(&mut self, ind: &Inductive<'_>) -> Result<()> {
        let ty = &ind.types[0];
        let num_params = to_usize(ty.num_params)?;
        let num_indices = to_usize(ty.num_indices)?;
        let (type_name, type_params, type_expr) = self.head(&ty.head);
        if ty.is_unsafe || self.resolve_names(ty.all) != [type_name] {
            return Err(invalid("invalid enumeration metadata"));
        }
        let mut constructors = Vec::with_capacity(ind.ctors.len());
        for (i, ctor) in ind.ctors.iter().enumerate() {
            let (ctor_name, ctor_params, ctor_ty) = self.head(&ctor.head);
            if ctor.is_unsafe
                || to_usize(ctor.num_params)? != num_params
                || to_usize(ctor.cidx)? != i
                || self.names[ctor.induct as usize] != type_name
                || ctor_params != type_params
            {
                return Err(invalid("invalid enumeration constructor metadata"));
            }
            let fields = to_usize(ctor.num_fields)?;
            if fields > 512 {
                return Err(invalid("unsupported: more than 512 constructor fields"));
            }
            constructors.push((ctor_name, ctor_ty, fields));
        }
        if self
            .resolve_names(ty.ctors)
            .iter()
            .ne(constructors.iter().map(|(name, _, _)| name))
        {
            return Err(invalid("invalid enumeration constructor list"));
        }
        let mut recursors = Vec::with_capacity(ind.recs.len());
        for rec in &ind.recs {
            let (rec_name, rec_params, rec_ty) = self.head(&rec.head);
            if rec.is_unsafe
                || to_usize(rec.num_params)? != num_params
                || to_usize(rec.num_indices)? != num_indices
                || rec.num_motives != 1
                || to_usize(rec.num_minors)? != ind.ctors.len()
                || self.resolve_names(rec.all) != [type_name]
            {
                return Err(invalid("invalid enumeration recursor metadata"));
            }
            let mut rules = Vec::with_capacity(rec.rules.len());
            for rule in &rec.rules {
                rules.push((
                    self.names[rule.ctor as usize],
                    self.exprs[rule.rhs as usize],
                    to_usize(rule.nfields)?,
                ));
            }
            recursors.push(SimpleRecursor {
                name: rec_name,
                params: rec_params,
                ty: rec_ty,
                k: rec.k,
                rules,
            });
        }
        self.kernel.add_simple_inductive(SimpleInductive {
            name: type_name,
            num_params,
            num_indices,
            params: type_params,
            ty: type_expr,
            constructors,
            recursors,
        })
    }

    fn grouped_inductive(&mut self, ind: &Inductive<'_>) -> Result<()> {
        if ind.types.is_empty() {
            return Err(invalid("empty inductive block"));
        }
        let members: Vec<Name> = ind
            .types
            .iter()
            .map(|ty| self.names[ty.head.name as usize])
            .collect();
        let mut block = Vec::with_capacity(ind.types.len());
        let mut total = 0usize;
        for ty in &ind.types {
            let (type_name, type_params, type_expr) = self.head(&ty.head);
            if ty.is_unsafe || self.resolve_names(ty.all) != members {
                return Err(invalid("invalid inductive block membership"));
            }
            let num_params = to_usize(ty.num_params)?;
            let mut constructors = Vec::new();
            for ctor in &ind.ctors {
                if self.names[ctor.induct as usize] != type_name {
                    continue;
                }
                let (ctor_name, ctor_params, ctor_ty) = self.head(&ctor.head);
                if ctor.is_unsafe
                    || to_usize(ctor.num_params)? != num_params
                    || to_usize(ctor.cidx)? != constructors.len()
                    || ctor_params != type_params
                {
                    return Err(invalid("invalid grouped constructor metadata"));
                }
                constructors.push((ctor_name, ctor_ty, to_usize(ctor.num_fields)?));
            }
            let ctor_names = self.resolve_names(ty.ctors);
            if ctor_names
                .iter()
                .ne(constructors.iter().map(|(name, _, _)| name))
            {
                return Err(invalid("invalid grouped constructor membership"));
            }
            total += constructors.len();
            block.push((
                SimpleInductive {
                    name: type_name,
                    params: type_params,
                    ty: type_expr,
                    num_params,
                    num_indices: to_usize(ty.num_indices)?,
                    constructors,
                    recursors: Vec::new(),
                },
                to_usize(ty.num_nested)?,
            ));
        }
        if total != ind.ctors.len() {
            return Err(invalid("orphan constructor in inductive block"));
        }
        let mut recursors = Vec::with_capacity(ind.recs.len());
        for rec in &ind.recs {
            let (rec_name, rec_params, rec_ty) = self.head(&rec.head);
            if rec.is_unsafe
                || self.resolve_names(rec.all) != members
                || to_usize(rec.num_motives)? != ind.recs.len()
                || to_usize(rec.num_params)? != block[0].0.num_params
            {
                return Err(invalid("invalid grouped recursor metadata"));
            }
            let mut rules = Vec::with_capacity(rec.rules.len());
            for rule in &rec.rules {
                rules.push((
                    self.names[rule.ctor as usize],
                    self.exprs[rule.rhs as usize],
                    to_usize(rule.nfields)?,
                ));
            }
            recursors.push(SimpleRecursor {
                name: rec_name,
                params: rec_params,
                ty: rec_ty,
                k: rec.k,
                rules,
            });
        }
        let total_rules = recursors.iter().map(|rec| rec.rules.len()).sum::<usize>();
        if ind
            .recs
            .iter()
            .any(|rec| rec.num_minors != total_rules as u64)
        {
            return Err(invalid("invalid grouped recursor minor count"));
        }
        self.kernel.check_inductive_block(block, recursors)
    }
}

impl<'a> Visit<'a> for SuszVisit<'_> {
    type Error = Error;

    #[inline]
    fn name(&mut self, id: u32, prefix: u32, part: Component<'a>) -> Result<()> {
        debug_assert_eq!(id as usize, self.names.len());
        let parent = self.names[prefix as usize].as_str();
        self.name_buf.clear();
        self.name_buf.push_str(parent);
        match part {
            Component::Str(s) => {
                let _ = write!(self.name_buf, "s{}:{s}", s.len());
            }
            Component::Num(n) => {
                let n = to_usize(n)?;
                let _ = write!(self.name_buf, "n{n}:");
            }
        }
        self.names.push(Name::new(&self.name_buf));
        Ok(())
    }

    #[inline]
    fn level(&mut self, id: u32, level: Level) -> Result<()> {
        debug_assert_eq!(id as usize, self.levels.len());
        let u = match level {
            Level::Succ(a) => Univ::succ(self.levels[a as usize]),
            Level::Max(a, b) => Univ::max(self.levels[a as usize], self.levels[b as usize]),
            Level::IMax(a, b) => Univ::imax(self.levels[a as usize], self.levels[b as usize]),
            Level::Param(n) => Univ::param(self.names[n as usize]),
        };
        self.levels.push(u);
        Ok(())
    }

    #[inline]
    fn expr(&mut self, id: u32, expr: &Expr<'a>) -> Result<()> {
        debug_assert_eq!(id as usize, self.exprs.len());
        let term = lower_expr(
            self.kernel,
            &self.names,
            &self.levels,
            &self.exprs,
            &[],
            expr,
            &mut self.level_buf,
        )?;
        self.exprs.push(term);
        Ok(())
    }

    #[inline]
    fn open_block(&mut self, block: &BlockRef) -> bool {
        if self.lazy_blocks {
            return false;
        }
        self.block_exprs.clear();
        let cap = usize::try_from(block.exprs).unwrap_or(0).min(1 << 20);
        if self.block_exprs.capacity() < cap {
            self.block_exprs.reserve(cap - self.block_exprs.len());
        }
        true
    }

    #[inline]
    fn block_expr(&mut self, k: u32, expr: &Expr<'_>) -> Result<()> {
        debug_assert_eq!(k as usize, self.block_exprs.len());
        let term = lower_expr(
            self.kernel,
            &self.names,
            &self.levels,
            &self.exprs,
            &self.block_exprs,
            expr,
            &mut self.level_buf,
        )?;
        self.block_exprs.push(term);
        Ok(())
    }

    fn decl(&mut self, index: u32, _offset: u64, decl: &Decl<'a>) -> Result<()> {
        self.kernel.set_line(index as usize + 1);
        let checkpoint = self.kernel.checkpoint();
        self.handle_decl(decl)?;
        self.count += 1;
        self.kernel.discard_temporary(checkpoint);
        Ok(())
    }
}

/// Checks a whole Susz 1 file and returns the number of declarations added.
pub(crate) fn check_susz(
    bytes: Arc<FileBytes>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    let file = File::open(&bytes[..]).map_err(susz_failure)?;

    let main_exprs = file.counts[2] as usize;
    let unindexed_override = std::env::var("AITP_UNINDEXED_ARENA").ok();
    let use_unindexed = match unindexed_override.as_deref() {
        Some("1") => true,
        Some("0") => false,
        _ => crate::scheduler::unindexed_by_default(threads, main_exprs >= 250_000, skip_checks),
    };
    let force_lazy_blocks = std::env::var("AITP_SUSZ_LAZY_BLOCKS").is_ok_and(|v| v == "1");
    let defer = threads > 1 || use_unindexed || skip_checks;

    if use_unindexed && defer && !force_lazy_blocks {
        // SAFETY: `File<'a>` borrows `&bytes[..]` only inside `check_susz_fast`,
        // which drops `file` before `bytes` is moved or dropped.
        let file_detached: File<'static> = unsafe { std::mem::transmute(file) };
        return check_susz_fast(bytes, file_detached, kernel, threads, skip_checks);
    }

    if use_unindexed {
        kernel.disable_arena_index();
    } else if main_exprs >= 64
        && std::env::var("AITP_PRESIZE").map_or(true, |value| value != "0")
    {
        kernel.reserve_nodes(main_exprs);
    }
    if defer {
        kernel.defer_checks();
    }
    let lazy_blocks = defer;

    // Cap pre-allocations against file byte length so a hostile trailer cannot OOM.
    let max_cap = bytes.len();
    let mut names = Vec::with_capacity((file.counts[0] as usize).min(max_cap).max(1));
    names.push(Name::new(""));
    let mut levels = Vec::with_capacity((file.counts[1] as usize).min(max_cap).max(1));
    levels.push(Univ::ZERO);
    let exprs = Vec::with_capacity(main_exprs.min(max_cap));

    let load_span = crate::profiler::enter_span("load_susz");
    let mut visit = SuszVisit {
        kernel,
        lazy_blocks,
        names,
        levels,
        exprs,
        block_exprs: Vec::new(),
        blocks: HashMap::default(),
        name_buf: String::with_capacity(128),
        level_buf: Vec::with_capacity(8),
        count: 0,
    };

    let decoded = decode(&file, &mut visit);
    drop(load_span);

    match decoded {
        Ok(decoded) => {
            let count = visit.count;
            let SuszVisit {
                kernel,
                names,
                levels,
                exprs,
                blocks,
                ..
            } = visit;
            if !skip_checks {
                if lazy_blocks && !blocks.is_empty() {
                    let ctx = Arc::new(SuszProofContext {
                        bytes,
                        state: decoded.state,
                        names,
                        levels,
                        exprs,
                        blocks,
                    });
                    kernel.set_susz_context(ctx);
                }
                let tasks = kernel.take_tasks();
                if let Some(failure) = crate::scheduler::check_parallel(kernel, tasks, threads) {
                    return Err(failure);
                }
            }
            Ok(count)
        }
        Err(Stop::File(failure)) => Err(susz_failure(failure)),
        Err(Stop::Visitor(err)) => {
            if !skip_checks {
                let count = visit.count;
                let SuszVisit {
                    kernel,
                    names,
                    levels,
                    exprs,
                    blocks,
                    ..
                } = visit;
                let tasks = kernel.take_tasks();
                if !tasks.is_empty() {
                    if lazy_blocks && !blocks.is_empty() {
                        let mut main = file.main();
                        let mut seen = 0usize;
                        for ev in &mut main {
                            if let Ok(susz::read::Event::Decl { .. }) = ev {
                                seen += 1;
                                if seen > count {
                                    break;
                                }
                            }
                        }
                        let state = main.into_state();
                        drop(file);
                        let ctx = Arc::new(SuszProofContext {
                            bytes,
                            state,
                            names,
                            levels,
                            exprs,
                            blocks,
                        });
                        kernel.set_susz_context(ctx);
                    }
                    if let Some(failure) = crate::scheduler::check_parallel(kernel, tasks, threads)
                    {
                        return Err(failure);
                    }
                }
            }
            Err(err)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pack_ndjson_str(ndjson: &str) -> Vec<u8> {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "aitp_susz_test_{}_{}.ndjson",
            std::process::id(),
            id
        ));
        std::fs::write(&path, ndjson).expect("write temp ndjson");
        let res = susz::pack::pack_to_vec(
            path.to_str().unwrap(),
            &susz::pack::Options { threads: 1 },
        );
        let _ = std::fs::remove_file(&path);
        res.expect("pack ndjson").0
    }

    #[test]
    fn susz_fast_path_checks_packed_export() {
        let ndjson = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"T\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n\
{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n\
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n\
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n\
{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":3,\"value\":4}}\n";
        let packed = pack_ndjson_str(ndjson);
        let bytes = Arc::new(FileBytes::Owned(packed));
        let file = File::open(&bytes[..]).expect("open packed susz");
        let file_detached: File<'static> = unsafe { std::mem::transmute(file) };
        let mut kernel = Kernel::default();
        let count = check_susz_fast(bytes, file_detached, &mut kernel, 2, false)
            .expect("fast susz check must accept");
        assert_eq!(count, 3);
    }

    #[test]
    fn susz_fast_path_rejects_bad_proof() {
        let ndjson = "\
{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Q\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n\
{\"in\":4,\"str\":{\"pre\":0,\"str\":\"T\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n\
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n\
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}\n\
{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":1}}\n\
{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":2,\"value\":3}}\n";
        let packed = pack_ndjson_str(ndjson);
        let bytes = Arc::new(FileBytes::Owned(packed));
        let file = File::open(&bytes[..]).expect("open packed susz");
        let file_detached: File<'static> = unsafe { std::mem::transmute(file) };
        let mut kernel = Kernel::default();
        let err = check_susz_fast(bytes, file_detached, &mut kernel, 2, false)
            .expect_err("type mismatch must be rejected");
        assert!(err.to_string().contains("type mismatch"));
    }
}
