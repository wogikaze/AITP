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
//!      eliminating worker overlay hash-table churn and session resets
//!      during checking.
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
        inductive::{InductiveFlags, SimpleInductive, SimpleRecursor},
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
        atomic::{AtomicU8, AtomicU64, AtomicUsize, Ordering},
    },
    time::Instant,
};
use susz::read::{
    BlockRef, Class, Component, Decl, Expr, Failure, File, Head, Hints, Ids, Inductive, Level, Ref,
    State, Stop, Visit, decode, decode_block,
};

const INLINE_NAT_LIMIT: u64 = 1u64 << 63;

fn map_susz_flags(flags: Option<susz::read::IndFlags>) -> Option<InductiveFlags> {
    flags.map(|f| InductiveFlags {
        is_impredicative: f.is_impredicative,
        is_k: f.is_k,
        has_projections: f.has_projections,
        has_eta: f.has_eta,
        has_large_elim: f.has_large_elim,
    })
}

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

/// Backing bytes for lazy proof-block reads: either an open OS file read via
/// `pread` (so the 637 MB `mmap` is unmapped immediately after `load_susz`,
/// keeping `RssFile` near 0 MB!) or an in-memory `Arc<FileBytes>` fallback.
enum SuszBacking {
    #[cfg(unix)]
    File(Arc<std::fs::File>),
    Bytes(Arc<FileBytes>),
}

/// Backing tables for [`SuszProofContext`].
enum SuszBlockSource {
    /// Legacy serial `SuszVisit` path (`State` + explicit `Vec<ExprId>`).
    Serial {
        bytes: Arc<FileBytes>,
        state: State,
        exprs: Vec<ExprId>,
    },
    /// Fast `check_susz_fast` lazy path: `Ref::Main(id)` maps directly to
    /// `ExprId::from_raw_unchecked(id + 1)` (0 bytes for `exprs`), and blocks
    /// are decoded directly into worker overlays without hash-consing.
    Fast {
        backing: SuszBacking,
        own: Option<LazyOwnTables>,
        state: Option<State>,
        main_exprs: u32,
        single_levels: Vec<Levels>,
    },
}

/// Shared read-only Susz MAIN state and tables for lazy proof-block decoding
/// on worker threads.
pub(crate) struct SuszProofContext {
    source: SuszBlockSource,
    /// Only populated for fallback `Serial` / non-`own` paths; empty when `LazyOwnTables` is used.
    names: Vec<Name>,
    levels: Vec<Univ>,
    /// Sorted by `Name` for compact memory (~35 MB smaller than `HashMap` on Mathlib).
    blocks: Vec<(Name, BlockRef)>,
    /// Total expressions stored out-of-line in lazy `PROOFS` blocks (used for
    /// `heap_limit_for` and `compact_arena` sizing to match NDJSON).
    total_proof_exprs: usize,
}

thread_local! {
    static BLOCK_SCRATCH: RefCell<(Vec<ExprId>, Vec<Univ>, Vec<u8>)> =
        const { RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
}

impl SuszProofContext {
    /// Whether lazy decoding may call `Name::new(...)` during checking.
    #[inline]
    pub(crate) fn needs_name_interner(&self) -> bool {
        matches!(self.source, SuszBlockSource::Serial { .. })
    }

    /// Total expressions in out-of-line lazy `PROOFS` blocks.
    #[inline]
    pub(crate) fn total_proof_exprs(&self) -> usize {
        self.total_proof_exprs
    }

    /// Whether `MAIN` expression IDs in this context can be remapped in place
    /// by `compact_arena`.
    #[inline]
    pub(crate) fn can_remap(&self) -> bool {
        matches!(
            self.source,
            SuszBlockSource::Fast { own: Some(_), .. }
        )
    }

    /// Rewrite every `MAIN` expression reference in `LazyOwnTables::fexprs`
    /// through `remap` (1-based raw `ExprId` per old 0-based index) after
    /// `compact_arena`.
    pub(crate) fn remap_main_exprs(
        &mut self,
        remap: &crate::arena::interner::CompactRemap,
        new_main_exprs: u32,
    ) {
        if let SuszBlockSource::Fast {
            own: Some(own),
            main_exprs,
            ..
        } = &mut self.source
        {
            for id in &mut own.fexprs {
                let mapped = remap.map_raw(*id as usize);
                debug_assert!(mapped != 0);
                *id = mapped - 1;
            }
            *main_exprs = new_main_exprs;
        }
    }
    fn sorted_blocks(map: HashMap<Name, BlockRef>) -> Vec<(Name, BlockRef)> {
        let mut v: Vec<(Name, BlockRef)> = map.into_iter().collect();
        v.sort_unstable_by_key(|&(name, _)| name.raw());
        v.shrink_to_fit();
        v
    }

    #[inline]
    pub(crate) fn block_for(&self, name: &Name) -> Option<BlockRef> {
        let target = name.raw();
        self.blocks
            .binary_search_by_key(&target, |&(n, _)| n.raw())
            .ok()
            .map(|idx| self.blocks[idx].1)
    }

    /// Decode a single Susz proof block directly into `kernel`'s overlay arena
    /// and return its root expression (the theorem's proof term).
    pub(crate) fn decode_block(&self, block: BlockRef, kernel: &mut Kernel) -> Result<ExprId> {
        let (mut block_exprs, mut level_buf, mut raw_buf) = BLOCK_SCRATCH.with(|cell| {
            let mut guard = cell.borrow_mut();
            (
                std::mem::take(&mut guard.0),
                std::mem::take(&mut guard.1),
                std::mem::take(&mut guard.2),
            )
        });
        block_exprs.clear();
        let cap = usize::try_from(block.exprs).unwrap_or(0).min(1 << 20);
        if block_exprs.capacity() < cap {
            block_exprs.reserve(cap - block_exprs.len());
        }

        let out = match &self.source {
            SuszBlockSource::Serial {
                bytes,
                state,
                exprs,
            } => {
                let res = decode_block(bytes, state, block, |k, expr| {
                    debug_assert_eq!(k as usize, block_exprs.len());
                    let term = lower_expr(
                        kernel,
                        &self.names,
                        &self.levels,
                        exprs,
                        &block_exprs,
                        expr,
                        &mut level_buf,
                    )?;
                    block_exprs.push(term);
                    Ok(())
                });
                match res {
                    Ok(()) => block_exprs
                        .last()
                        .copied()
                        .ok_or_else(|| invalid("proof block without a value")),
                    Err(Stop::File(failure)) => Err(susz_failure(failure)),
                    Err(Stop::Visitor(err)) => Err(err),
                }
            }
            SuszBlockSource::Fast {
                backing,
                own,
                state,
                main_exprs,
                single_levels,
            } => {
                let main_limit = *main_exprs;
                if let Some(own) = own {
                    let block_slice: Result<&[u8]> = match backing {
                        #[cfg(unix)]
                        SuszBacking::File(f) => {
                            use std::os::unix::fs::FileExt;
                            let blen = usize::try_from(block.length)
                                .map_err(|_| invalid("proof block length overflow"))?;
                            raw_buf.resize(blen, 0);
                            f.read_exact_at(&mut raw_buf[..blen], block.offset)
                                .map_err(|e| invalid(format!("susz pread block failed: {e}")))?;
                            Ok(&raw_buf[..blen])
                        }
                        SuszBacking::Bytes(b) => {
                            let start = usize::try_from(block.offset)
                                .ok()
                                .filter(|&s| s <= b.len())
                                .ok_or_else(|| invalid("proof block offset out of range"))?;
                            let blen = usize::try_from(block.length)
                                .map_err(|_| invalid("proof block length overflow"))?;
                            let end = start
                                .checked_add(blen)
                                .filter(|&e| e <= b.len())
                                .ok_or_else(|| invalid("proof block end out of range"))?;
                            Ok(&b[start..end])
                        }
                    };
                    match block_slice {
                        Err(e) => Err(e),
                        Ok(slice) => {
                            let mut vis_err: Option<Error> = None;
                            let res = decode_block_lazy_slice(slice, &block, own, |k, expr| {
                                debug_assert_eq!(k as usize, block_exprs.len());
                                let resolve = |r: Ref| -> Result<ExprId> {
                                    match r {
                                        Ref::Main(id) if id < main_limit => {
                                            Ok(unsafe { ExprId::from_raw_unchecked(id + 1) })
                                        }
                                        Ref::Main(id) => {
                                            Err(invalid(format!("unknown MAIN expr {id}")))
                                        }
                                        Ref::Block(bk) => block_exprs
                                            .get(bk as usize)
                                            .copied()
                                            .ok_or_else(|| {
                                                invalid(format!("unknown block expr {bk}"))
                                            }),
                                    }
                                };
                                let node_res: Result<ExprId> = (|| {
                                    let node = match expr {
                                        LazyOwnExpr::App(f, a) => {
                                            Node::App(resolve(*f)?, resolve(*a)?)
                                        }
                                        LazyOwnExpr::Lam(bi, t, b) => {
                                            if *bi > 3 {
                                                return Err(invalid(
                                                    "invalid binder info in Susz record",
                                                ));
                                            }
                                            Node::Lam(resolve(*t)?, resolve(*b)?)
                                        }
                                        LazyOwnExpr::Pi(bi, t, b) => {
                                            if *bi > 3 {
                                                return Err(invalid(
                                                    "invalid binder info in Susz record",
                                                ));
                                            }
                                            Node::Pi(resolve(*t)?, resolve(*b)?)
                                        }
                                        LazyOwnExpr::Let(t, v, b) => {
                                            Node::Let(resolve(*t)?, resolve(*v)?, resolve(*b)?)
                                        }
                                        LazyOwnExpr::BVar(n) => Node::Bvar(to_usize(*n)?),
                                        LazyOwnExpr::Sort(l) => Node::Sort(self.levels[*l as usize]),
                                        LazyOwnExpr::Const(name, us) => {
                                            let ls = match us.len() {
                                                0 => Levels::EMPTY,
                                                1 => single_levels[us[0] as usize],
                                                _ => {
                                                    level_buf.clear();
                                                    for &u in *us {
                                                        level_buf.push(self.levels[u as usize]);
                                                    }
                                                    Levels::from_univs(level_buf.as_slice())
                                                }
                                            };
                                            Node::Const(*name, ls)
                                        }
                                        LazyOwnExpr::Nat(bytes) => {
                                            let lit = if let Some(inline) = try_inline_nat_le(bytes)
                                            {
                                                inline
                                            } else {
                                                Kernel::nat_lit_from_le_bytes(bytes)?
                                            };
                                            Node::Nat(lit)
                                        }
                                        LazyOwnExpr::Str(bytes) => {
                                            let s = std::str::from_utf8(bytes).map_err(|_| {
                                                invalid("invalid UTF-8 in Susz string")
                                            })?;
                                            Node::String(StrLit::new(s))
                                        }
                                        LazyOwnExpr::Proj(name, idx, s) => {
                                            let idx = u32::try_from(*idx).map_err(|_| {
                                                invalid("projection index out of range")
                                            })?;
                                            Node::Proj(*name, idx, resolve(*s)?)
                                        }
                                    };
                                    Ok(kernel.push_unindexed_expr(node))
                                })();
                                match node_res {
                                    Ok(term) => {
                                        block_exprs.push(term);
                                        Ok(())
                                    }
                                    Err(err) => {
                                        vis_err = Some(err);
                                        Err(())
                                    }
                                }
                            });
                            match res {
                                Ok(()) => block_exprs
                                    .last()
                                    .copied()
                                    .ok_or_else(|| invalid("proof block without a value")),
                                Err(()) => Err(vis_err
                                    .unwrap_or_else(|| invalid("invalid Susz proof block"))),
                            }
                        }
                    }
                } else if let (Some(st), SuszBacking::Bytes(bytes)) = (state, backing) {
                    let resolve_name = |n: u32| -> Result<Name> {
                        let name = self.names.get(n as usize).copied().unwrap_or(Name::from_raw(0));
                        if name.raw() != 0 {
                            Ok(name)
                        } else {
                            Err(invalid(format!("unknown Susz name {n}")))
                        }
                    };
                    let res = decode_block(bytes, st, block, |k, expr| {
                        debug_assert_eq!(k as usize, block_exprs.len());
                        let resolve = |r: Ref| -> Result<ExprId> {
                            match r {
                                Ref::Main(id) if id < main_limit => {
                                    Ok(unsafe { ExprId::from_raw_unchecked(id + 1) })
                                }
                                Ref::Main(id) => Err(invalid(format!("unknown MAIN expr {id}"))),
                                Ref::Block(bk) => block_exprs
                                    .get(bk as usize)
                                    .copied()
                                    .ok_or_else(|| invalid(format!("unknown block expr {bk}"))),
                            }
                        };
                        let node = match expr {
                            Expr::App(f, a) => Node::App(resolve(*f)?, resolve(*a)?),
                            Expr::Lam(bi, _, t, b) => {
                                if *bi > 3 {
                                    return Err(invalid("invalid binder info in Susz record"));
                                }
                                Node::Lam(resolve(*t)?, resolve(*b)?)
                            }
                            Expr::Pi(bi, _, t, b) => {
                                if *bi > 3 {
                                    return Err(invalid("invalid binder info in Susz record"));
                                }
                                Node::Pi(resolve(*t)?, resolve(*b)?)
                            }
                            Expr::BVar(n) => Node::Bvar(to_usize(*n)?),
                            Expr::Sort(l) => Node::Sort(self.levels[*l as usize]),
                            Expr::Const(n, us) => {
                                let name = resolve_name(*n)?;
                                let ls = match us.len() {
                                    0 => Levels::EMPTY,
                                    1 => single_levels[us.iter().next().unwrap() as usize],
                                    _ => {
                                        level_buf.clear();
                                        for u in us.iter() {
                                            level_buf.push(self.levels[u as usize]);
                                        }
                                        Levels::from_univs(level_buf.as_slice())
                                    }
                                };
                                Node::Const(name, ls)
                            }
                            Expr::Let(_, t, v, b) => {
                                Node::Let(resolve(*t)?, resolve(*v)?, resolve(*b)?)
                            }
                            Expr::Nat(bytes) => {
                                let lit = if let Some(inline) = try_inline_nat_le(bytes) {
                                    inline
                                } else {
                                    Kernel::nat_lit_from_le_bytes(bytes)?
                                };
                                Node::Nat(lit)
                            }
                            Expr::Str(s) => Node::String(StrLit::new(s)),
                            Expr::Proj(n, idx, s) => {
                                let name = resolve_name(*n)?;
                                let idx = u32::try_from(*idx)
                                    .map_err(|_| invalid("projection index out of range"))?;
                                Node::Proj(name, idx, resolve(*s)?)
                            }
                        };
                        block_exprs.push(kernel.push_unindexed_expr(node));
                        Ok(())
                    });
                    #[cfg(unix)]
                    bytes.release_range(block.offset as usize, block.length as usize);
                    match res {
                        Ok(()) => block_exprs
                            .last()
                            .copied()
                            .ok_or_else(|| invalid("proof block without a value")),
                        Err(Stop::File(failure)) => Err(susz_failure(failure)),
                        Err(Stop::Visitor(err)) => Err(err),
                    }
                } else {
                    Err(invalid("missing Susz proof-block decoder"))
                }
            }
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
        if raw_buf.capacity() > (1 << 18) {
            raw_buf = Vec::new();
        } else {
            raw_buf.clear();
        }
        BLOCK_SCRATCH.with(|cell| {
            let mut guard = cell.borrow_mut();
            guard.0 = block_exprs;
            guard.1 = level_buf;
            guard.2 = raw_buf;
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
    flags: Option<InductiveFlags>,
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
        if ty.num_nested != 0 {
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
            if ctor.is_unsafe != ty.is_unsafe
                || usize::try_from(ctor.num_params).ok()? != num_params
                || usize::try_from(ctor.cidx).ok()? != i
                || ctor.induct != type_name
                || !ctor.head.params.iter().eq(params.iter().copied())
            {
                return None;
            }
            let fields = usize::try_from(ctor.num_fields).ok()?;
            if ty_ctors_iter.next() != Some(ctor.head.name) {
                return None;
            }
            constructors.push((ctor.head.name, ctor.head.ty, fields));
        }
        if ty_ctors_iter.next().is_some() {
            return None;
        }

        let rec = &ind.recs[0];
        if rec.is_unsafe != ty.is_unsafe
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
            flags: map_susz_flags(ty.flags),
            is_unsafe: ty.is_unsafe,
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
                flags: map_susz_flags(ty.flags),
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
    if resolve_name_vec(&ty.all, resolved_names) != [type_name] {
        return Err(invalid("invalid enumeration metadata"));
    }
    let mut constructors = Vec::with_capacity(ind.ctors.len());
    for (i, ctor) in ind.ctors.iter().enumerate() {
        let ctor_name = resolved_names[ctor.head.name as usize];
        let ctor_params = resolve_name_vec(&ctor.head.params, resolved_names);
        let ctor_ty = ExprId::from_raw(ctor.head.ty + 1).unwrap();
        if ctor.is_unsafe != ty.is_unsafe
            || to_usize(ctor.num_params)? != num_params
            || to_usize(ctor.cidx)? != i
            || resolved_names[ctor.induct as usize] != type_name
            || ctor_params != type_params
        {
            return Err(invalid("invalid enumeration constructor metadata"));
        }
        let fields = to_usize(ctor.num_fields)?;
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
        if rec.is_unsafe != ty.is_unsafe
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
            num_minors: None,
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
        flags: ty.flags,
        is_unsafe: ty.is_unsafe,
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
    let block_unsafe = ind.types.first().is_some_and(|ty| ty.is_unsafe);
    let mut block = Vec::with_capacity(ind.types.len());
    let mut total = 0usize;
    for ty in &ind.types {
        let type_name = resolved_names[ty.head.name as usize];
        let type_params = resolve_name_vec(&ty.head.params, resolved_names);
        let type_expr = ExprId::from_raw(ty.head.ty + 1).unwrap();
        if ty.is_unsafe != block_unsafe || resolve_name_vec(&ty.all, resolved_names) != members {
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
            if ctor.is_unsafe != block_unsafe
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
                flags: ty.flags,
                is_unsafe: block_unsafe,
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
        if rec.is_unsafe != block_unsafe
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
            num_minors: None,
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

// ---------------------------------------------------------------------------
// Parallel MAIN decode (INDEX-chunked, NDJSON-loader style)
//
// The serial crate `decode` pass validates every record and maintains a
// canonical-name hash table while streaming MAIN through a `Visit` callback;
// that single-threaded pass dominates Susz load time. This path instead:
//   1. parses the INDEX section entries (declaration byte offsets in MAIN),
//   2. runs a cheap parallel *count* pass over byte ranges delimited by
//      INDEX offsets to learn every chunk's starting name/level/expr/decl
//      counters (prefix sums, validated against the trailer counts),
//   3. decodes each chunk in parallel directly into the arena / raw-name
//      slab (disjoint slices), exactly like the NDJSON chunk scanner.
// Any irregularity (missing INDEX, count mismatch, out-of-range reference,
// RuleP violation in a proof block, ...) abandons the attempt and the caller
// resets the kernel and re-runs the serial crate-based loader, mirroring the
// NDJSON loader's fallback-to-sequential contract.

#[inline(always)]
fn pv(b: &[u8], p: &mut usize) -> Option<u64> {
    if b.len() - *p >= 8 {
        let w = unsafe { (b.as_ptr().add(*p) as *const u64).read_unaligned() }.to_le();
        if let Some(v) = word_varint(w, p) {
            return Some(v);
        }
        // >8-byte varint or nonminimal within 8 bytes: slow path decides.
    }
    pv_slow(b, p)
}

#[inline(always)]
fn pv_slow(b: &[u8], p: &mut usize) -> Option<u64> {
    let mut v: u64 = 0;
    let mut i: u32 = 0;
    loop {
        let x = *b.get(*p)?;
        *p += 1;
        if i == 9 {
            if x & 0x80 != 0 || x > 1 || x == 0 {
                return None;
            }
            return Some(v | (1u64 << 63));
        }
        v |= ((x & 0x7f) as u64) << (7 * i);
        if x < 0x80 {
            if x == 0 && i > 0 {
                return None;
            }
            return Some(v);
        }
        i += 1;
    }
}

/// SWAR varint decode from an aligned 8-byte little-endian window (mirrors
/// the `susz` crate's fast path): minimal varints of at most 8 bytes.
#[inline(always)]
fn word_varint(w: u64, p: &mut usize) -> Option<u64> {
    const HIGH: u64 = 0x8080_8080_8080_8080;
    if w & 0x80 == 0 {
        *p += 1;
        return Some(w & 0x7f);
    }
    if w & 0x8000 == 0 {
        let hi = (w >> 8) & 0x7f;
        if hi == 0 {
            return None;
        }
        *p += 2;
        return Some((w & 0x7f) | hi << 7);
    }
    if w & 0x80_0000 == 0 {
        let hi = (w >> 16) & 0x7f;
        if hi == 0 {
            return None;
        }
        *p += 3;
        return Some((w & 0x7f) | (w >> 1) & 0x3f80 | hi << 14);
    }
    if w & 0x8000_0000 == 0 {
        let hi = (w >> 24) & 0x7f;
        if hi == 0 {
            return None;
        }
        *p += 4;
        return Some((w & 0x7f) | (w >> 1) & 0x3f80 | (w >> 2) & 0x1f_c000 | hi << 21);
    }
    let stop = !w & HIGH;
    if stop == 0 {
        return None;
    }
    let n = stop.trailing_zeros() / 8 + 1;
    if (w >> (8 * (n - 1))) & 0xff == 0 {
        return None;
    }
    let x = if n == 8 {
        w
    } else {
        w & ((1u64 << (8 * n)) - 1)
    };
    let x = (x & 0x007f_007f_007f_007f) | ((x & 0x7f00_7f00_7f00_7f00) >> 1);
    let x = (x & 0x0000_3fff_0000_3fff) | ((x & 0x3fff_0000_3fff_0000) >> 2);
    let x = (x & 0x0fff_ffff) | ((x & 0x0fff_ffff_0000_0000) >> 4);
    *p += n as usize;
    Some(x)
}

#[inline(always)]
fn sv(b: &[u8], p: &mut usize) -> Option<()> {
    if b.len() - *p >= 8 {
        let w = unsafe { (b.as_ptr().add(*p) as *const u64).read_unaligned() }.to_le();
        let stop = !w & 0x8080_8080_8080_8080u64;
        if stop != 0 {
            *p += (stop.trailing_zeros() / 8 + 1) as usize;
            return Some(());
        }
        // varint longer than 8 bytes: byte loop below decides.
    }
    let mut n = 0u32;
    loop {
        let x = *b.get(*p)?;
        *p += 1;
        n += 1;
        if n > 10 {
            return None;
        }
        if x < 0x80 {
            return Some(());
        }
    }
}

#[inline(always)]
fn pbyte(b: &[u8], p: &mut usize) -> Option<u8> {
    let x = *b.get(*p)?;
    *p += 1;
    Some(x)
}

#[inline]
fn skip_ids_count(b: &[u8], p: &mut usize) -> Option<()> {
    let n = pv(b, p)?;
    for _ in 0..n {
        sv(b, p)?;
    }
    Some(())
}

#[inline]
fn skip_head(b: &[u8], p: &mut usize) -> Option<()> {
    sv(b, p)?;
    skip_ids_count(b, p)?;
    sv(b, p)
}

fn skip_decl(b: &[u8], p: &mut usize, proofs_len: &mut u64) -> Option<()> {
    let kind = pbyte(b, p)?;
    if kind > 8 {
        return None;
    }
    match kind {
        0 => {
            skip_head(b, p)?;
            pbyte(b, p)?;
        }
        1 => {
            skip_head(b, p)?;
            sv(b, p)?;
            let h = pbyte(b, p)?;
            if h > 2 {
                return None;
            }
            if h == 2 {
                sv(b, p)?;
            }
            if pbyte(b, p)? > 2 {
                return None;
            }
            skip_ids_count(b, p)?;
        }
        2 => {
            skip_head(b, p)?;
            sv(b, p)?;
            skip_ids_count(b, p)?;
        }
        3 => {
            skip_head(b, p)?;
            sv(b, p)?;
            pbyte(b, p)?;
            skip_ids_count(b, p)?;
        }
        4 => {
            skip_head(b, p)?;
            if pbyte(b, p)? > 3 {
                return None;
            }
        }
        5 | 7 | 8 => {
            let flagged = kind != 5;
            let reflexive = kind != 8;
            let nt = pv(b, p)?;
            for _ in 0..nt {
                skip_head(b, p)?;
                pbyte(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                skip_ids_count(b, p)?;
                skip_ids_count(b, p)?;
                sv(b, p)?;
                pbyte(b, p)?;
                if reflexive {
                    pbyte(b, p)?;
                }
                if flagged {
                    for _ in 0..5 {
                        pbyte(b, p)?;
                    }
                }
            }
            let nc = pv(b, p)?;
            for _ in 0..nc {
                skip_head(b, p)?;
                pbyte(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
            }
            let nr = pv(b, p)?;
            for _ in 0..nr {
                skip_head(b, p)?;
                pbyte(b, p)?;
                skip_ids_count(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                sv(b, p)?;
                let nru = pv(b, p)?;
                for _ in 0..nru {
                    sv(b, p)?;
                    sv(b, p)?;
                    sv(b, p)?;
                }
                pbyte(b, p)?;
            }
        }
        6 => {
            skip_head(b, p)?;
            *proofs_len = proofs_len.checked_add(pv(b, p)?)?;
            sv(b, p)?;
            skip_ids_count(b, p)?;
        }
        _ => return None,
    }
    Some(())
}

#[derive(Clone, Copy)]
struct ChunkCount {
    names: u32,
    levels: u32,
    exprs: u32,
    decls: u32,
    frontier: [u32; 3],
    proofs_len: u64,
    ok: bool,
}

fn count_chunk(m: &[u8], start: usize, end: usize) -> ChunkCount {
    let b = &m[start..end];
    let mut p = 0usize;
    let mut c = ChunkCount {
        names: 0,
        levels: 0,
        exprs: 0,
        decls: 0,
        frontier: [0; 3],
        proofs_len: 0,
        ok: true,
    };
    macro_rules! fail {
        () => {{
            c.ok = false;
            break;
        }};
    }
    macro_rules! pv_or {
        ($e:expr) => {
            match $e {
                Some(v) => v,
                None => fail!(),
            }
        };
    }
    while p < b.len() {
        let tag = match pbyte(b, &mut p) {
            Some(t) => t,
            None => fail!(),
        };
        match tag {
            1 => {
                if sv(b, &mut p).is_none() {
                    fail!()
                }
                let n = pv_or!(pv(b, &mut p));
                let n = match usize::try_from(n) {
                    Ok(v) => v,
                    Err(_) => fail!(),
                };
                if n > b.len() - p {
                    fail!()
                }
                p += n;
                c.names += 1;
            }
            2 => {
                if sv(b, &mut p).is_none() || sv(b, &mut p).is_none() {
                    fail!()
                }
                c.names += 1;
            }
            3 | 6 => {
                if sv(b, &mut p).is_none() {
                    fail!()
                }
                c.levels += 1;
            }
            4 | 5 => {
                if sv(b, &mut p).is_none() || sv(b, &mut p).is_none() {
                    fail!()
                }
                c.levels += 1;
            }
            7 | 8 => {
                if sv(b, &mut p).is_none() {
                    fail!()
                }
                c.exprs += 1;
            }
            9 => {
                if sv(b, &mut p).is_none() || skip_ids_count(b, &mut p).is_none() {
                    fail!()
                }
                c.exprs += 1;
            }
            10 => {
                if sv(b, &mut p).is_none() || sv(b, &mut p).is_none() {
                    fail!()
                }
                c.exprs += 1;
            }
            11 | 12 => {
                if pbyte(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                {
                    fail!()
                }
                c.exprs += 1;
            }
            13 => {
                if sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                {
                    fail!()
                }
                c.exprs += 1;
            }
            14 | 15 => {
                let n = pv_or!(pv(b, &mut p));
                let n = match usize::try_from(n) {
                    Ok(v) => v,
                    Err(_) => fail!(),
                };
                if n > b.len() - p {
                    fail!()
                }
                p += n;
                c.exprs += 1;
            }
            16 => {
                if sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                    || sv(b, &mut p).is_none()
                {
                    fail!()
                }
                c.exprs += 1;
            }
            18 => {
                if skip_decl(b, &mut p, &mut c.proofs_len).is_none() {
                    fail!()
                }
                c.decls += 1;
            }
            19 => {
                let k = pv_or!(pbyte(b, &mut p));
                if k > 2 || sv(b, &mut p).is_none() {
                    fail!()
                }
                c.frontier[k as usize] += 1;
            }
            _ => fail!(),
        }
    }
    if p != b.len() {
        c.ok = false;
    }
    c
}

#[derive(Clone, Copy)]
struct IndexEntry {
    kind: u8,
    offset: u64,
    block_len: u64,
}

fn parse_index_entries(bytes: &[u8], file: &File<'_>) -> Option<Vec<IndexEntry>> {
    let s = file.section(susz::format::SEC_INDEX)?;
    let b = &bytes[s.offset as usize..(s.offset + s.length) as usize];
    let mut p = 0usize;
    let nd = pv(b, &mut p)?;
    if nd != file.counts[3] as u64 || nd as usize > b.len() {
        return None;
    }
    let mut entries: Vec<IndexEntry> = Vec::with_capacity(nd as usize);
    let (mut off, mut boff) = (0u64, 0u64);
    for i in 0..nd {
        let kind = pbyte(b, &mut p)?;
        if kind > 8 {
            return None;
        }
        off = off.checked_add(pv(b, &mut p)?)?;
        if i > 0 && off <= entries[i as usize - 1].offset {
            return None;
        }
        let block_len = if kind == 6 {
            let l = pv(b, &mut p)?;
            boff = boff.checked_add(l)?;
            l
        } else {
            0
        };
        entries.push(IndexEntry {
            kind,
            offset: off,
            block_len,
        });
    }
    let _ = boff;
    Some(entries)
}

struct ChunkPlan {
    start: usize,
    end: usize,
    decl_start: u32,
    decl_end: u32,
    expr_start: u32,
    expr_end: u32,
    name_start: u32,
    name_end: u32,
    level_start: u32,
    level_end: u32,
    frontier_start: [u32; 3],
    proofs_start: u64,
}

fn build_chunk_plans(
    m: &[u8],
    entries: &[IndexEntry],
    threads: usize,
    counts: [u32; 4],
) -> Option<Vec<ChunkPlan>> {
    if counts[0] == 0 || counts[1] == 0 || entries.is_empty() {
        return None;
    }
    if entries.iter().any(|e| e.offset as usize >= m.len()) {
        return None;
    }
    let workers = threads.min(24).max(1);
    let target = workers * 16;
    let main_len = m.len() as u64;
    let mut bounds: Vec<u32> = vec![0];
    let mut ei = 0usize;
    for k in 1..target {
        let want = main_len * k as u64 / target as u64;
        while ei < entries.len() && entries[ei].offset < want {
            ei += 1;
        }
        if ei >= entries.len() {
            break;
        }
        let d = ei as u32;
        if d > *bounds.last().unwrap() {
            bounds.push(d);
        }
    }
    let nch = bounds.len();
    let mut ranges: Vec<(usize, usize, u32, u32)> = Vec::with_capacity(nch);
    for i in 0..nch {
        let ds = bounds[i];
        let de = if i + 1 < nch {
            bounds[i + 1]
        } else {
            entries.len() as u32
        };
        let bs = if i == 0 {
            0
        } else {
            entries[ds as usize].offset as usize
        };
        let be = if i + 1 < nch {
            entries[bounds[i + 1] as usize].offset as usize
        } else {
            m.len()
        };
        if bs > be || be > m.len() {
            return None;
        }
        ranges.push((bs, be, ds, de));
    }
    let mut counts_v: Vec<Option<ChunkCount>> = (0..nch).map(|_| None).collect();
    let counts_ptr = counts_v.as_mut_ptr() as usize;
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(nch.max(1)) {
            let ranges = &ranges;
            let next = &next;
            scope.spawn(crate::sampler::worker(move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= nch {
                    break;
                }
                let (bs, be, _, _) = ranges[i];
                let c = count_chunk(m, bs, be);
                unsafe {
                    *(counts_ptr as *mut Option<ChunkCount>).add(i) = Some(c);
                }
            }));
        }
    });
    let mut plans = Vec::with_capacity(nch);
    let (mut nm, mut lv, mut ex, mut pf) = (1u32, 1u32, 0u32, 0u64);
    let mut fr = [0u32; 3];
    for (i, slot) in counts_v.iter().enumerate() {
        let c = (*slot)?;
        if !c.ok {
            return None;
        }
        let (bs, be, ds, de) = ranges[i];
        if c.decls != de - ds {
            return None;
        }
        let plan = ChunkPlan {
            start: bs,
            end: be,
            decl_start: ds,
            decl_end: de,
            expr_start: ex,
            expr_end: ex.checked_add(c.exprs)?,
            name_start: nm,
            name_end: nm.checked_add(c.names)?,
            level_start: lv,
            level_end: lv.checked_add(c.levels)?,
            frontier_start: fr,
            proofs_start: pf,
        };
        ex = plan.expr_end;
        nm = plan.name_end;
        lv = plan.level_end;
        pf = pf.checked_add(c.proofs_len)?;
        for k in 0..3 {
            fr[k] = fr[k].checked_add(c.frontier[k])?;
        }
        plans.push(plan);
    }
    if nm != counts[0] || lv != counts[1] || ex != counts[2] {
        return None;
    }
    Some(plans)
}

struct Phase1Out {
    raw_names: RawNameSlab,
    overflow_name_bytes: Vec<u8>,
    needed_in: Vec<u8>,
    raw_levels: Vec<RawLevel>,
    main_patches: Vec<MainPatch>,
    main_multi_patches: Vec<(u32, u32, u32, u16)>,
    us_pool: Vec<u32>,
    lp_pool: Vec<u32>,
    decls: Vec<SuszDecl>,
    proof_blocks: Vec<(usize, BlockRef)>,
    total_proof_exprs: u64,
    main_str_patches: Vec<(u32, u32, u32)>,
    main_big_patches: Vec<(u32, u32, u32)>,
    own_tables: Option<OwnTables>,
    serial_state: Option<State>,
}

fn serial_phase1(
    bytes_slice: &[u8],
    file: &File<'_>,
    kernel: &mut Kernel,
    total_in: usize,
    total_il: usize,
    main_exprs: usize,
    est_decls: usize,
) -> Result<Phase1Out> {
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
    let decoded = match decode(file, &mut visit) {
        Ok(d) => d,
        Err(Stop::File(failure)) => return Err(susz_failure(failure)),
        Err(Stop::Visitor(err)) => return Err(err),
    };
    if visit.count_overflow || visit.cursor.index() != main_exprs {
        return Err(invalid("susz MAIN count mismatch"));
    }
    unsafe {
        kernel.commit_unindexed_batch(main_exprs);
    }
    let SuszFastVisit {
        raw_names,
        overflow_name_bytes,
        needed_in,
        raw_levels,
        main_patches,
        main_multi_patches,
        us_pool,
        lp_pool,
        decls,
        proof_blocks,
        total_proof_exprs,
        ..
    } = visit;
    Ok(Phase1Out {
        raw_names,
        overflow_name_bytes,
        needed_in,
        raw_levels,
        main_patches,
        main_multi_patches,
        us_pool,
        lp_pool,
        decls,
        proof_blocks,
        total_proof_exprs,
        main_str_patches: Vec::new(),
        main_big_patches: Vec::new(),
        own_tables: None,
        serial_state: Some(decoded.state),
    })
}

struct ChunkDecodeOut {
    ok: bool,
    patches: Vec<MainPatch>,
    multi: Vec<(u32, u32, u32, u16)>,
    us_pool: Vec<u32>,
    lp_pool: Vec<u32>,
    decls: Vec<SuszDecl>,
    proof_blocks: Vec<(usize, BlockRef)>,
    total_proof_exprs: u64,
    levels: Vec<(u32, RawLevel)>,
    frontier: [Vec<u32>; 3],
    str_patches: Vec<(u32, u32, u32)>,
    big_patches: Vec<(u32, u32, u32)>,
}

impl ChunkDecodeOut {
    fn failed() -> Self {
        Self {
            ok: false,
            patches: Vec::new(),
            multi: Vec::new(),
            us_pool: Vec::new(),
            lp_pool: Vec::new(),
            decls: Vec::new(),
            proof_blocks: Vec::new(),
            total_proof_exprs: 0,
            levels: Vec::new(),
            frontier: [Vec::new(), Vec::new(), Vec::new()],
            str_patches: Vec::new(),
            big_patches: Vec::new(),
        }
    }
}

struct ChunkScanner<'a> {
    b: &'a [u8],
    p: usize,
    abs_base: u64,
    name_next: u32,
    level_next: u32,
    expr_next: u32,
    decl_idx: u32,
    decl_start: u32,
    proofs_used: u64,
    proofs_off: u64,
    proofs_total: u64,
    frontier_base: [u32; 3],
    frontier_counts: [u32; 3],
    raw_names: &'a RawNameSlab,
    needed: &'a [AtomicU8],
    entries: &'a [IndexEntry],
    cursor: ArenaSeqCursor,
    patches: Vec<MainPatch>,
    multi: Vec<(u32, u32, u32, u16)>,
    us_pool: Vec<u32>,
    lp_pool: Vec<u32>,
    decls: Vec<SuszDecl>,
    proof_blocks: Vec<(usize, BlockRef)>,
    total_proof_exprs: u64,
    levels_out: Vec<(u32, RawLevel)>,
    frontier_out: [Vec<u32>; 3],
    str_patches: Vec<(u32, u32, u32)>,
    big_patches: Vec<(u32, u32, u32)>,
}

impl<'a> ChunkScanner<'a> {
    #[inline]
    fn v(&mut self) -> Option<u64> {
        pv(self.b, &mut self.p)
    }

    #[inline]
    fn byte(&mut self) -> Option<u8> {
        pbyte(self.b, &mut self.p)
    }

    fn boolean(&mut self) -> Option<bool> {
        match self.byte()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn enm(&mut self, max: u8) -> Option<u8> {
        let x = self.byte()?;
        if x > max {
            None
        } else {
            Some(x)
        }
    }

    fn back(&mut self) -> Option<u32> {
        let d = self.v()?;
        if d == 0 || d > self.expr_next as u64 {
            return None;
        }
        Some(self.expr_next - d as u32)
    }

    fn name_id(&mut self) -> Option<u32> {
        let x = self.v()?;
        if x >= self.name_next as u64 {
            return None;
        }
        Some(x as u32)
    }

    fn level_id(&mut self) -> Option<u32> {
        let x = self.v()?;
        if x >= self.level_next as u64 {
            return None;
        }
        Some(x as u32)
    }

    #[inline]
    fn mark(&self, id: u32) {
        self.needed[id as usize].store(1, Ordering::Relaxed);
    }

    fn ids_vec(&mut self, mark: bool) -> Option<Vec<u32>> {
        let n = self.v()?;
        let cap = (n.min((self.b.len() - self.p) as u64)) as usize;
        let mut out = Vec::with_capacity(cap);
        for _ in 0..n {
            let id = self.name_id()?;
            if mark {
                self.mark(id);
            }
            out.push(id);
        }
        Some(out)
    }

    fn skip_ids(&mut self) -> Option<()> {
        let n = self.v()?;
        for _ in 0..n {
            self.name_id()?;
        }
        Some(())
    }

    fn head(&mut self) -> Option<(u32, Vec<u32>, u32)> {
        let name = self.name_id()?;
        self.mark(name);
        let params = self.ids_vec(true)?;
        let ty = self.back()?;
        Some((name, params, ty))
    }

    fn fast_decl(
        &mut self,
        index: u32,
        name: u32,
        params: Vec<u32>,
        ty: u32,
        kind: SuszFastDecl,
    ) -> Option<()> {
        let lp_off = u32::try_from(self.lp_pool.len()).ok()?;
        let lp_len = u32::try_from(params.len()).ok()?;
        self.lp_pool.extend_from_slice(&params);
        self.decls.push(SuszDecl::Fast {
            index,
            name,
            lp_off,
            lp_len,
            ty,
            kind,
        });
        Some(())
    }

    fn scan_name(&mut self, tag: u8) -> Option<()> {
        let pre = self.name_id()?;
        let rec = if tag == 1 {
            let len = usize::try_from(self.v()?).ok()?;
            if len > self.b.len() - self.p {
                return None;
            }
            let s = &self.b[self.p..self.p + len];
            std::str::from_utf8(s).ok()?;
            let off = u32::try_from(self.abs_base + self.p as u64).ok()?;
            let lenu = u32::try_from(len).ok()?;
            self.p += len;
            CompactRawName::str_seg(pre, off, lenu, 0)
        } else {
            CompactRawName::num_seg(pre, self.v()?)
        };
        let id = self.name_next;
        unsafe {
            self.raw_names.write(id as usize, rec);
        }
        self.name_next += 1;
        Some(())
    }

    fn scan_level(&mut self, tag: u8) -> Option<()> {
        let rl = match tag {
            3 => RawLevel::Succ(self.level_id()?),
            4 => RawLevel::Max(self.level_id()?, self.level_id()?),
            5 => RawLevel::IMax(self.level_id()?, self.level_id()?),
            _ => {
                let n = self.name_id()?;
                self.mark(n);
                RawLevel::Param(n)
            }
        };
        let id = self.level_next;
        self.levels_out.push((id, rl));
        self.level_next += 1;
        Some(())
    }

    fn scan_expr(&mut self, tag: u8) -> Option<()> {
        let id = self.expr_next;
        let node = match tag {
            7 => Node::Bvar(usize::try_from(self.v()?).ok()?),
            8 => {
                let lvl = self.level_id()?;
                self.patches.push(MainPatch::Sort { slot: id, lvl });
                Node::Bvar(0)
            }
            9 => {
                let name = self.name_id()?;
                self.mark(name);
                let cnt = self.v()?;
                let us_off = u32::try_from(self.us_pool.len()).ok()?;
                let mut us_len: u16 = 0;
                for _ in 0..cnt {
                    let u = self.level_id()?;
                    self.us_pool.push(u);
                    us_len = us_len.checked_add(1)?;
                }
                if us_len >= 2 {
                    self.multi.push((id, name, us_off, us_len));
                } else {
                    self.patches.push(MainPatch::Const {
                        slot: id,
                        name,
                        us_off,
                        us_len,
                    });
                }
                Node::Bvar(0)
            }
            10 => {
                let f = self.back()?;
                let a = self.back()?;
                unsafe {
                    Node::App(
                        ExprId::from_raw_unchecked(f + 1),
                        ExprId::from_raw_unchecked(a + 1),
                    )
                }
            }
            11 | 12 => {
                let _bi = self.enm(3)?;
                let _n = self.name_id()?;
                let t = self.back()?;
                let b = self.back()?;
                unsafe {
                    if tag == 11 {
                        Node::Lam(
                            ExprId::from_raw_unchecked(t + 1),
                            ExprId::from_raw_unchecked(b + 1),
                        )
                    } else {
                        Node::Pi(
                            ExprId::from_raw_unchecked(t + 1),
                            ExprId::from_raw_unchecked(b + 1),
                        )
                    }
                }
            }
            13 => {
                let _n = self.name_id()?;
                let t = self.back()?;
                let v = self.back()?;
                let b = self.back()?;
                unsafe {
                    Node::Let(
                        ExprId::from_raw_unchecked(t + 1),
                        ExprId::from_raw_unchecked(v + 1),
                        ExprId::from_raw_unchecked(b + 1),
                    )
                }
            }
            14 => {
                let len = usize::try_from(self.v()?).ok()?;
                if len > self.b.len() - self.p {
                    return None;
                }
                if len > 0 && self.b[self.p + len - 1] == 0 {
                    return None;
                }
                let bytes = &self.b[self.p..self.p + len];
                match try_inline_nat_le(bytes) {
                    Some(lit) => {
                        self.p += len;
                        Node::Nat(lit)
                    }
                    None => {
                        let off = u32::try_from(self.abs_base + self.p as u64).ok()?;
                        let lenu = u32::try_from(len).ok()?;
                        self.p += len;
                        self.big_patches.push((id, off, lenu));
                        Node::Bvar(0)
                    }
                }
            }
            15 => {
                let len = usize::try_from(self.v()?).ok()?;
                if len > self.b.len() - self.p {
                    return None;
                }
                let s = &self.b[self.p..self.p + len];
                std::str::from_utf8(s).ok()?;
                let off = u32::try_from(self.abs_base + self.p as u64).ok()?;
                let lenu = u32::try_from(len).ok()?;
                self.p += len;
                self.str_patches.push((id, off, lenu));
                Node::Bvar(0)
            }
            16 => {
                let name = self.name_id()?;
                self.mark(name);
                let idx = u32::try_from(self.v()?).ok()?;
                let st = self.back()?;
                self.patches.push(MainPatch::Proj {
                    slot: id,
                    name,
                    idx,
                    st,
                });
                Node::Bvar(0)
            }
            _ => return None,
        };
        unsafe {
            self.cursor.push(node);
        }
        self.expr_next += 1;
        Some(())
    }

    fn scan_frontier(&mut self) -> Option<()> {
        let kind = self.enm(2)?;
        let d = self.v()?;
        let next = match kind {
            0 => self.name_next,
            1 => self.level_next,
            _ => self.expr_next,
        };
        if d == 0 || d > next as u64 {
            return None;
        }
        let item = next - d as u32;
        self.frontier_out[kind as usize].push(item);
        self.frontier_counts[kind as usize] += 1;
        Some(())
    }

    fn scan_owned_inductive(
        &mut self,
        flagged: bool,
        reflexive: bool,
    ) -> Option<OwnedInductive> {
        let nt = self.v()?;
        let mut types = Vec::new();
        for _ in 0..nt {
            let (name, params, ty) = self.head()?;
            let is_unsafe = self.boolean()?;
            let num_params = self.v()?;
            let num_indices = self.v()?;
            let all = self.ids_vec(true)?;
            let ctors = self.ids_vec(true)?;
            let num_nested = self.v()?;
            let _is_rec = self.boolean()?;
            if reflexive {
                self.boolean()?;
            }
            let flags = if flagged {
                let mut f = [false; 5];
                for slot in &mut f {
                    *slot = self.boolean()?;
                }
                Some(susz::read::IndFlags::from_array(f))
            } else {
                None
            };
            types.push(OwnedIndType {
                head: OwnedHead { name, params, ty },
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                flags: map_susz_flags(flags),
                is_unsafe,
            });
        }
        let nc = self.v()?;
        let mut ctors = Vec::new();
        for _ in 0..nc {
            let (name, params, ty) = self.head()?;
            let is_unsafe = self.boolean()?;
            let induct = self.name_id()?;
            self.mark(induct);
            let cidx = self.v()?;
            let num_params = self.v()?;
            let num_fields = self.v()?;
            ctors.push(OwnedIndCtor {
                head: OwnedHead { name, params, ty },
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            });
        }
        let nr = self.v()?;
        let mut recs = Vec::new();
        for _ in 0..nr {
            let (name, params, ty) = self.head()?;
            let is_unsafe = self.boolean()?;
            let all = self.ids_vec(true)?;
            let num_params = self.v()?;
            let num_indices = self.v()?;
            let num_motives = self.v()?;
            let num_minors = self.v()?;
            let nru = self.v()?;
            let mut rules = Vec::new();
            for _ in 0..nru {
                let ctor = self.name_id()?;
                self.mark(ctor);
                let nfields = self.v()?;
                let rhs = self.back()?;
                rules.push((ctor, rhs, nfields));
            }
            let k = self.boolean()?;
            recs.push(OwnedIndRec {
                head: OwnedHead { name, params, ty },
                num_params,
                num_indices,
                num_motives,
                num_minors,
                all,
                k,
                is_unsafe,
                rules,
            });
        }
        Some(OwnedInductive { types, ctors, recs })
    }

    fn scan_decl(&mut self) -> Option<()> {
        let index = self.decl_idx;
        let kind = self.enm(8)?;
        let entry = self
            .entries
            .get((self.decl_idx - self.decl_start) as usize)?;
        if entry.kind != kind {
            return None;
        }
        match kind {
            0 => {
                let (name, params, ty) = self.head()?;
                let is_unsafe = self.boolean()?;
                self.fast_decl(index, name, params, ty, SuszFastDecl::Axiom { is_unsafe })?;
            }
            1 => {
                let (name, params, ty) = self.head()?;
                let val = self.back()?;
                let h = self.enm(2)?;
                let height = match h {
                    0 => 0,
                    1 => u64::MAX,
                    _ => self.v()?,
                };
                let safety = self.enm(2)?;
                self.skip_ids()?;
                self.fast_decl(
                    index,
                    name,
                    params,
                    ty,
                    SuszFastDecl::Def {
                        val,
                        safety,
                        height,
                    },
                )?;
            }
            2 => {
                let (name, params, ty) = self.head()?;
                let val = self.back()?;
                self.skip_ids()?;
                self.fast_decl(index, name, params, ty, SuszFastDecl::Thm { val })?;
            }
            3 => {
                let (name, params, ty) = self.head()?;
                let val = self.back()?;
                let _is_unsafe = self.boolean()?;
                self.skip_ids()?;
                self.fast_decl(index, name, params, ty, SuszFastDecl::Opaque { val })?;
            }
            4 => {
                let (name, params, ty) = self.head()?;
                let k = self.enm(3)?;
                self.fast_decl(index, name, params, ty, SuszFastDecl::Quot { kind: k })?;
            }
            5 | 7 | 8 => {
                let flagged = kind != 5;
                let reflexive = kind != 8;
                let owned = self.scan_owned_inductive(flagged, reflexive)?;
                if let Some(raw) = try_simple_from_owned(&owned) {
                    self.decls.push(SuszDecl::SimpleInd { index, raw });
                } else {
                    self.decls.push(SuszDecl::FallbackInd {
                        index,
                        raw: Box::new(owned),
                    });
                }
            }
            6 => {
                let (name, params, ty) = self.head()?;
                let length = self.v()?;
                let exprs = self.v()?;
                if exprs == 0 || exprs > length / 2 || exprs > u32::MAX as u64 {
                    return None;
                }
                if entry.block_len != length {
                    return None;
                }
                if length > self.proofs_total - self.proofs_used {
                    return None;
                }
                let snapshot = [
                    self.frontier_base[0] + self.frontier_counts[0],
                    self.frontier_base[1] + self.frontier_counts[1],
                    self.frontier_base[2] + self.frontier_counts[2],
                ];
                let block = BlockRef {
                    decl: index,
                    name,
                    offset: self.proofs_off + self.proofs_used,
                    length,
                    exprs,
                    frontier: snapshot,
                };
                self.skip_ids()?;
                self.proofs_used += length;
                let dvidx = self.decls.len();
                self.proof_blocks.push((dvidx, block));
                self.total_proof_exprs += exprs;
                self.fast_decl(
                    index,
                    name,
                    params,
                    ty,
                    SuszFastDecl::ThmBlock { block },
                )?;
            }
            _ => return None,
        }
        self.decl_idx += 1;
        Some(())
    }

    fn run(mut self, plan: &ChunkPlan) -> Option<ChunkDecodeOut> {
        while self.p < self.b.len() {
            let tag = self.byte()?;
            match tag {
                1 | 2 => self.scan_name(tag)?,
                3..=6 => self.scan_level(tag)?,
                7..=16 => self.scan_expr(tag)?,
                18 => self.scan_decl()?,
                19 => self.scan_frontier()?,
                _ => return None,
            }
        }
        if self.expr_next != plan.expr_end
            || self.name_next != plan.name_end
            || self.level_next != plan.level_end
            || self.decl_idx != plan.decl_end
            || self.cursor.index() != plan.expr_end as usize
        {
            return None;
        }
        Some(ChunkDecodeOut {
            ok: true,
            patches: self.patches,
            multi: self.multi,
            us_pool: self.us_pool,
            lp_pool: self.lp_pool,
            decls: self.decls,
            proof_blocks: self.proof_blocks,
            total_proof_exprs: self.total_proof_exprs,
            levels: self.levels_out,
            frontier: self.frontier_out,
            str_patches: self.str_patches,
            big_patches: self.big_patches,
        })
    }
}

fn try_simple_from_owned(ind: &OwnedInductive) -> Option<Box<RawSimpleInductive>> {
    if ind.types.len() != 1 || ind.recs.len() != 1 {
        return None;
    }
    let ty = &ind.types[0];
    if ty.num_nested != 0 {
        return None;
    }
    let num_params = usize::try_from(ty.num_params).ok()?;
    let num_indices = usize::try_from(ty.num_indices).ok()?;
    let type_name = ty.head.name;
    if ty.all.len() != 1 || ty.all[0] != type_name {
        return None;
    }
    let params = ty.head.params.clone();
    let mut constructors = Vec::with_capacity(ind.ctors.len());
    for (i, ctor) in ind.ctors.iter().enumerate() {
        if ctor.is_unsafe != ty.is_unsafe
            || usize::try_from(ctor.num_params).ok()? != num_params
            || usize::try_from(ctor.cidx).ok()? != i
            || ctor.induct != type_name
            || ctor.head.params != params
        {
            return None;
        }
        let fields = usize::try_from(ctor.num_fields).ok()?;
        if fields > 512 {
            return None;
        }
        if ty.ctors.get(i) != Some(&ctor.head.name) {
            return None;
        }
        constructors.push((ctor.head.name, ctor.head.ty, fields));
    }
    if ty.ctors.len() != constructors.len() {
        return None;
    }
    let rec = &ind.recs[0];
    if rec.is_unsafe != ty.is_unsafe
        || usize::try_from(rec.num_params).ok()? != num_params
        || usize::try_from(rec.num_indices).ok()? != num_indices
        || rec.num_motives != 1
        || usize::try_from(rec.num_minors).ok()? != ind.ctors.len()
    {
        return None;
    }
    if rec.all.len() != 1 || rec.all[0] != type_name {
        return None;
    }
    let mut rec_rules = Vec::with_capacity(rec.rules.len());
    for &(ctor_id, rhs_id, nfields) in &rec.rules {
        rec_rules.push((ctor_id, rhs_id, usize::try_from(nfields).ok()?));
    }
    Some(Box::new(RawSimpleInductive {
        name: type_name,
        num_params,
        num_indices,
        params,
        ty: ty.head.ty,
        constructors,
        rec_name: rec.head.name,
        rec_params: rec.head.params.clone(),
        rec_ty: rec.head.ty,
        rec_k: rec.k,
        rec_rules,
        flags: ty.flags,
        is_unsafe: ty.is_unsafe,
        prechecked: None,
    }))
}

struct OwnTables {
    frontier: [Vec<u32>; 3],
    decl_of: Vec<u32>,
}

/// Pre-resolved frontier tables for lazy proof decoding (replaces both
/// `decl_of: Vec<u32>` and `SuszProofContext::names: Vec<Name>`).
struct LazyOwnTables {
    fnames: Vec<(Name, u32)>,
    flevels: Vec<u32>,
    fexprs: Vec<u32>,
}

enum LazyOwnExpr<'a, 'b> {
    App(Ref, Ref),
    Lam(u8, Ref, Ref),
    Pi(u8, Ref, Ref),
    Let(Ref, Ref, Ref),
    BVar(u64),
    Sort(u32),
    Const(Name, &'b [u32]),
    Nat(&'a [u8]),
    Str(&'a [u8]),
    Proj(Name, u64, Ref),
}

fn decode_block_lazy_slice<'a, E>(
    b: &'a [u8],
    block: &BlockRef,
    own: &LazyOwnTables,
    mut f: impl FnMut(u32, &LazyOwnExpr<'a, '_>) -> std::result::Result<(), E>,
) -> std::result::Result<(), ()> {
    let fnames = &own.fnames[..(block.frontier[0] as usize).min(own.fnames.len())];
    let flevels = &own.flevels[..(block.frontier[1] as usize).min(own.flevels.len())];
    let fexprs = &own.fexprs[..(block.frontier[2] as usize).min(own.fexprs.len())];
    let mut p = 0usize;
    let mut us_buf: Vec<u32> = Vec::new();
    let mut k: u64 = 0;
    while k < block.exprs {
        let tag = pbyte(b, &mut p).ok_or(())?;
        let expr = match tag {
            7 => LazyOwnExpr::BVar(pv(b, &mut p).ok_or(())?),
            8 => LazyOwnExpr::Sort(own_at(flevels, pv(b, &mut p).ok_or(())?).ok_or(())?),
            9 => {
                let ni = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                let &(name, decl_of) = fnames.get(ni).ok_or(())?;
                if decl_of == u32::MAX || decl_of >= block.decl || name.raw() == 0 {
                    return Err(());
                }
                let cnt = pv(b, &mut p).ok_or(())?;
                us_buf.clear();
                for _ in 0..cnt {
                    us_buf.push(own_at(flevels, pv(b, &mut p).ok_or(())?).ok_or(())?);
                }
                LazyOwnExpr::Const(name, &us_buf)
            }
            10 => {
                let f1 = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let f2 = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                LazyOwnExpr::App(f1, f2)
            }
            11 | 12 => {
                let bi = pbyte(b, &mut p).ok_or(())?;
                if bi > 3 {
                    return Err(());
                }
                let ni = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if ni >= fnames.len() {
                    return Err(());
                }
                let t = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let bb = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                if tag == 11 {
                    LazyOwnExpr::Lam(bi, t, bb)
                } else {
                    LazyOwnExpr::Pi(bi, t, bb)
                }
            }
            13 => {
                let ni = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if ni >= fnames.len() {
                    return Err(());
                }
                let t = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let v = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let bb = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                LazyOwnExpr::Let(t, v, bb)
            }
            14 => {
                let len = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if len > b.len() - p {
                    return Err(());
                }
                let s = &b[p..p + len];
                if len > 0 && s[len - 1] == 0 {
                    return Err(());
                }
                p += len;
                LazyOwnExpr::Nat(s)
            }
            15 => {
                let len = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if len > b.len() - p {
                    return Err(());
                }
                let s = &b[p..p + len];
                if std::str::from_utf8(s).is_err() {
                    return Err(());
                }
                p += len;
                LazyOwnExpr::Str(s)
            }
            16 => {
                let ni = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                let &(name, decl_of) = fnames.get(ni).ok_or(())?;
                if decl_of == u32::MAX || decl_of >= block.decl || name.raw() == 0 {
                    return Err(());
                }
                let idx = pv(b, &mut p).ok_or(())?;
                let s = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                LazyOwnExpr::Proj(name, idx, s)
            }
            _ => return Err(()),
        };
        f(k as u32, &expr).map_err(|_| ())?;
        k += 1;
    }
    if p != b.len() {
        return Err(());
    }
    Ok(())
}

#[allow(dead_code)] // binder-name fields are consumed (validated) but unused by the loader
enum OwnExpr<'a, 'b> {
    App(Ref, Ref),
    Lam(u8, u32, Ref, Ref),
    Pi(u8, u32, Ref, Ref),
    Let(u32, Ref, Ref, Ref),
    BVar(u64),
    Sort(u32),
    Const(u32, &'b [u32]),
    Nat(&'a [u8]),
    Str(&'a [u8]),
    Proj(u32, u64, Ref),
}

#[inline(always)]
fn own_at(t: &[u32], x: u64) -> Option<u32> {
    t.get(usize::try_from(x).ok()?).copied()
}

#[inline(always)]
fn own_eref(r: u64, k: u64, fexprs: &[u32]) -> Option<Ref> {
    let d = r.wrapping_sub(1);
    if d < k {
        return Some(Ref::Block((k - r) as u32));
    }
    if r == 0 {
        return None;
    }
    let fi = r.checked_sub(k.checked_add(1)?)?;
    own_at(fexprs, fi).map(Ref::Main)
}

#[inline(always)]
fn own_placed(decl_of: &[u32], name: u32, decl: u32) -> Option<()> {
    let d = *decl_of.get(name as usize)?;
    if d == u32::MAX || d >= decl {
        return None;
    }
    Some(())
}

fn decode_block_own<'a, E>(
    bytes: &'a [u8],
    block: &BlockRef,
    own: &OwnTables,
    f: impl FnMut(u32, &OwnExpr<'a, '_>) -> std::result::Result<(), E>,
) -> std::result::Result<(), ()> {
    let start = usize::try_from(block.offset).ok().filter(|&s| s <= bytes.len()).ok_or(())?;
    let blen = usize::try_from(block.length).ok().ok_or(())?;
    let end = start.checked_add(blen).filter(|&e| e <= bytes.len()).ok_or(())?;
    decode_block_own_slice(&bytes[start..end], block, own, f)
}

fn decode_block_own_slice<'a, E>(
    b: &'a [u8],
    block: &BlockRef,
    own: &OwnTables,
    mut f: impl FnMut(u32, &OwnExpr<'a, '_>) -> std::result::Result<(), E>,
) -> std::result::Result<(), ()> {
    let fr = &own.frontier;
    let fnames = &fr[0][..(block.frontier[0] as usize).min(fr[0].len())];
    let flevels = &fr[1][..(block.frontier[1] as usize).min(fr[1].len())];
    let fexprs = &fr[2][..(block.frontier[2] as usize).min(fr[2].len())];
    let mut p = 0usize;
    let mut us_buf: Vec<u32> = Vec::new();
    let mut k: u64 = 0;
    while k < block.exprs {
        let tag = pbyte(b, &mut p).ok_or(())?;
        let expr = match tag {
            7 => OwnExpr::BVar(pv(b, &mut p).ok_or(())?),
            8 => OwnExpr::Sort(own_at(flevels, pv(b, &mut p).ok_or(())?).ok_or(())?),
            9 => {
                let n = own_at(fnames, pv(b, &mut p).ok_or(())?).ok_or(())?;
                own_placed(&own.decl_of, n, block.decl).ok_or(())?;
                let cnt = pv(b, &mut p).ok_or(())?;
                us_buf.clear();
                for _ in 0..cnt {
                    us_buf.push(own_at(flevels, pv(b, &mut p).ok_or(())?).ok_or(())?);
                }
                OwnExpr::Const(n, &us_buf)
            }
            10 => {
                let f1 = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let f2 = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                OwnExpr::App(f1, f2)
            }
            11 | 12 => {
                let bi = pbyte(b, &mut p).ok_or(())?;
                if bi > 3 {
                    return Err(());
                }
                let n = own_at(fnames, pv(b, &mut p).ok_or(())?).ok_or(())?;
                let t = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let bb = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                if tag == 11 {
                    OwnExpr::Lam(bi, n, t, bb)
                } else {
                    OwnExpr::Pi(bi, n, t, bb)
                }
            }
            13 => {
                let n = own_at(fnames, pv(b, &mut p).ok_or(())?).ok_or(())?;
                let t = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let v = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                let bb = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                OwnExpr::Let(n, t, v, bb)
            }
            14 => {
                let len = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if len > b.len() - p {
                    return Err(());
                }
                let s = &b[p..p + len];
                if len > 0 && s[len - 1] == 0 {
                    return Err(());
                }
                p += len;
                OwnExpr::Nat(s)
            }
            15 => {
                let len = usize::try_from(pv(b, &mut p).ok_or(())?).map_err(|_| ())?;
                if len > b.len() - p {
                    return Err(());
                }
                let s = &b[p..p + len];
                if std::str::from_utf8(s).is_err() {
                    return Err(());
                }
                p += len;
                OwnExpr::Str(s)
            }
            16 => {
                let n = own_at(fnames, pv(b, &mut p).ok_or(())?).ok_or(())?;
                own_placed(&own.decl_of, n, block.decl).ok_or(())?;
                let idx = pv(b, &mut p).ok_or(())?;
                let s = own_eref(pv(b, &mut p).ok_or(())?, k, fexprs).ok_or(())?;
                OwnExpr::Proj(n, idx, s)
            }
            _ => return Err(()),
        };
        f(k as u32, &expr).map_err(|_| ())?;
        k += 1;
    }
    if p != b.len() {
        return Err(());
    }
    Ok(())
}

fn parallel_phase1(
    bytes: &[u8],
    file: &File<'_>,
    kernel: &mut Kernel,
    threads: usize,
    total_in: usize,
    total_il: usize,
    main_exprs: usize,
    est_decls: usize,
    mapped_base: Option<usize>,
) -> Option<Phase1Out> {
    let timing = false;
    let tp0 = Instant::now();
    if file.counts[0] as usize != total_in || file.counts[2] as usize != main_exprs {
        return None;
    }
    let main_sec = file.section(susz::format::SEC_MAIN)?;
    if main_sec
        .offset
        .checked_add(main_sec.length)
        .is_none_or(|end| end > u32::MAX as u64)
    {
        return None;
    }
    let proofs_sec = file.section(susz::format::SEC_PROOFS);
    let flags_sec = file.section(susz::format::SEC_FLAGS).is_some();
    let norefl_sec = file.section(susz::format::SEC_NOREFL).is_some();
    let entries = parse_index_entries(bytes, file)?;
    let (mut has5, mut has7, mut has8) = (false, false, false);
    let mut block_sum: u64 = 0;
    for e in &entries {
        match e.kind {
            5 => has5 = true,
            7 => has7 = true,
            8 => has8 = true,
            6 => block_sum = block_sum.checked_add(e.block_len)?,
            _ => {}
        }
    }
    if has7 && !flags_sec {
        return None;
    }
    if has5 && flags_sec {
        return None;
    }
    if has8 && !norefl_sec {
        return None;
    }
    if (has5 || has7) && norefl_sec {
        return None;
    }
    let proofs_off = match proofs_sec {
        Some(s) => {
            if block_sum != s.length {
                return None;
            }
            s.offset
        }
        None => {
            if block_sum != 0 {
                return None;
            }
            0
        }
    };
    let proofs_total = block_sum;
    let m = &bytes[main_sec.offset as usize..(main_sec.offset + main_sec.length) as usize];
    let plans = build_chunk_plans(m, &entries, threads, file.counts)?;
    let tp_count = Instant::now();

    let raw_names = RawNameSlab::alloc(total_in)?;
    unsafe {
        raw_names.write(0, CompactRawName::ANON);
    }
    let mut needed_in = vec![0u8; total_in];
    needed_in[0] = 1;
    let needed_atomic: &[AtomicU8] = unsafe {
        std::slice::from_raw_parts(needed_in.as_ptr() as *const AtomicU8, needed_in.len())
    };

    let (arena_start, writer) = kernel.prepare_unindexed_batch(main_exprs);
    if arena_start != 0 {
        return None;
    }
    let nch = plans.len();
    let workers = threads.min(24).max(1);
    let mut outs: Vec<Option<ChunkDecodeOut>> = (0..nch).map(|_| None).collect();
    let outs_ptr = outs.as_mut_ptr() as usize;
    let next_chunk = AtomicUsize::new(0);
    let aborted = AtomicU8::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(nch.max(1)) {
            let plans = &plans;
            let entries = &entries;
            let next_chunk = &next_chunk;
            let aborted = &aborted;
            let raw_names = &raw_names;
            let writer = &writer;
            scope.spawn(crate::sampler::worker(move || loop {
                if aborted.load(Ordering::Relaxed) != 0 {
                    break;
                }
                let i = next_chunk.fetch_add(1, Ordering::Relaxed);
                if i >= nch {
                    break;
                }
                let plan = &plans[i];
                let scanner = ChunkScanner {
                    b: &m[plan.start..plan.end],
                    p: 0,
                    abs_base: main_sec.offset + plan.start as u64,
                    name_next: plan.name_start,
                    level_next: plan.level_start,
                    expr_next: plan.expr_start,
                    decl_idx: plan.decl_start,
                    decl_start: plan.decl_start,
                    proofs_used: plan.proofs_start,
                    proofs_off,
                    proofs_total,
                    frontier_base: plan.frontier_start,
                    frontier_counts: [0; 3],
                    raw_names,
                    needed: needed_atomic,
                    entries: &entries[plan.decl_start as usize..],
                    cursor: writer.seq_cursor(plan.expr_start as usize, plan.expr_end as usize),
                    patches: Vec::new(),
                    multi: Vec::new(),
                    us_pool: Vec::new(),
                    lp_pool: Vec::new(),
                    decls: Vec::new(),
                    proof_blocks: Vec::new(),
                    total_proof_exprs: 0,
                    levels_out: Vec::new(),
                    frontier_out: [Vec::new(), Vec::new(), Vec::new()],
                    str_patches: Vec::new(),
                    big_patches: Vec::new(),
                };
                let out = match scanner.run(plan) {
                    Some(mut o) => {
                        o.ok = true;
                        o
                    }
                    None => {
                        aborted.store(1, Ordering::Relaxed);
                        ChunkDecodeOut::failed()
                    }
                };
                // This chunk's MAIN pages are never read again by this
                // phase; drop them from RSS (name resolution re-faults
                // only the pages holding name strings).
                if let Some(base) = mapped_base {
                    let abs = (main_sec.offset + plan.start as u64) as usize;
                    crate::reader::loader::madvise_dontneed(
                        unsafe { (base as *const u8).add(abs) },
                        plan.end - plan.start,
                    );
                }
                // Evict freshly written MAIN expression pages from this chunk
                // (when backed by `O_TMPFILE`) so loading a 200M+ node file
                // never peaks at full `Arena::nodes` RSS before checking starts.
                writer.evict_range(plan.expr_start as usize, plan.expr_end as usize);
                unsafe {
                    *(outs_ptr as *mut Option<ChunkDecodeOut>).add(i) = Some(out);
                }
            }));
        }
    });
    let tp_decode = Instant::now();
    let mut any_fail = aborted.load(Ordering::Relaxed) != 0;
    if !any_fail {
        for o in outs.iter() {
            match o {
                Some(x) if x.ok => {}
                _ => {
                    any_fail = true;
                    break;
                }
            }
        }
    }
    if any_fail {
        return None;
    }
    unsafe {
        kernel.commit_unindexed_batch(main_exprs);
    }

    // Merge per-chunk outputs in file order, in parallel: every chunk copies
    // (and offset-adjusts) its own ranges into preallocated global vectors at
    // prefix-sum bases, and claims its declarations' names in the shared
    // `decl_of` table via CAS. Duplicate declarations set the failure flag.
    let _ = est_decls;
    let mut outs_v: Vec<ChunkDecodeOut> = Vec::with_capacity(nch);
    for slot in outs.iter_mut() {
        outs_v.push(slot.take()?);
    }
    struct ChunkBases {
        patch: usize,
        multi: usize,
        us: u32,
        lp: u32,
        proof: usize,
        frontier: [usize; 3],
        strp: usize,
        bigp: usize,
    }
    let mut bases: Vec<ChunkBases> = Vec::with_capacity(nch);
    let (mut t_patch, mut t_multi, mut t_us, mut t_lp, mut t_proof) = (0usize, 0usize, 0u32, 0u32, 0usize);
    let (mut t_levels, mut t_str, mut t_big, mut t_decls) = (1usize, 0usize, 0usize, 0usize);
    let mut t_frontier = [0usize; 3];
    let mut total_proof_exprs: u64 = 0;
    for out in &outs_v {
        bases.push(ChunkBases {
            patch: t_patch,
            multi: t_multi,
            us: t_us,
            lp: t_lp,
            proof: t_proof,
            frontier: t_frontier,
            strp: t_str,
            bigp: t_big,
        });
        t_patch += out.patches.len();
        t_multi += out.multi.len();
        t_us += out.us_pool.len() as u32;
        t_lp += out.lp_pool.len() as u32;
        t_proof += out.proof_blocks.len();
        t_levels += out.levels.len();
        t_str += out.str_patches.len();
        t_big += out.big_patches.len();
        t_decls += out.decls.len();
        for k in 0..3 {
            t_frontier[k] += out.frontier[k].len();
        }
        total_proof_exprs += out.total_proof_exprs;
    }
    if t_decls != file.counts[3] as usize || t_levels != file.counts[1] as usize {
        return None;
    }
    let _ = total_il;
    let mut raw_levels: Vec<RawLevel> = Vec::with_capacity(t_levels);
    let mut main_patches: Vec<MainPatch> = Vec::with_capacity(t_patch);
    let mut main_multi: Vec<(u32, u32, u32, u16)> = Vec::with_capacity(t_multi);
    let mut us_pool: Vec<u32> = Vec::with_capacity(t_us as usize);
    let mut lp_pool: Vec<u32> = Vec::with_capacity(t_lp as usize);
    let mut decls: Vec<SuszDecl> = Vec::with_capacity(t_decls);
    let mut proof_blocks: Vec<(usize, BlockRef)> = Vec::with_capacity(t_proof);
    let mut frontier: [Vec<u32>; 3] = [
        Vec::with_capacity(t_frontier[0]),
        Vec::with_capacity(t_frontier[1]),
        Vec::with_capacity(t_frontier[2]),
    ];
    let mut main_str_patches: Vec<(u32, u32, u32)> = Vec::with_capacity(t_str);
    let mut main_big_patches: Vec<(u32, u32, u32)> = Vec::with_capacity(t_big);
    let decl_of: Vec<u32> = vec![u32::MAX; total_in];
    let decl_of_atomic: &[std::sync::atomic::AtomicU32] = unsafe {
        std::slice::from_raw_parts(
            decl_of.as_ptr() as *const std::sync::atomic::AtomicU32,
            decl_of.len(),
        )
    };
    let merge_fail = AtomicU8::new(0);
    let levels_ptr = raw_levels.as_mut_ptr() as usize;
    unsafe {
        (levels_ptr as *mut RawLevel).write(RawLevel::Zero);
    }
    let patches_ptr = main_patches.as_mut_ptr() as usize;
    let multi_ptr = main_multi.as_mut_ptr() as usize;
    let us_ptr = us_pool.as_mut_ptr() as usize;
    let lp_ptr = lp_pool.as_mut_ptr() as usize;
    let decls_ptr = decls.as_mut_ptr() as usize;
    let proofs_ptr = proof_blocks.as_mut_ptr() as usize;
    let frontier_ptrs = [
        frontier[0].as_mut_ptr() as usize,
        frontier[1].as_mut_ptr() as usize,
        frontier[2].as_mut_ptr() as usize,
    ];
    let strp_ptr = main_str_patches.as_mut_ptr() as usize;
    let bigp_ptr = main_big_patches.as_mut_ptr() as usize;
    let outs_ptr = outs_v.as_mut_ptr() as usize;
    let next_merge = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers.min(nch.max(1)) {
            let plans = &plans;
            let bases = &bases;
            let next_merge = &next_merge;
            let merge_fail = &merge_fail;
            let decl_of_atomic = decl_of_atomic;
            scope.spawn(crate::sampler::worker(move || loop {
                let i = next_merge.fetch_add(1, Ordering::Relaxed);
                if i >= nch {
                    break;
                }
                let plan = &plans[i];
                let base = &bases[i];
                let out = unsafe { &mut *(outs_ptr as *mut ChunkDecodeOut).add(i) };
                // Claim declared names (RuleP table) before moving decls out.
                for d in &out.decls {
                    let claim = |idx: u32, name: u32, fail: &AtomicU8| {
                        if name == 0 || name as usize >= decl_of_atomic.len() {
                            fail.store(1, Ordering::Relaxed);
                            return;
                        }
                        let slot = &decl_of_atomic[name as usize];
                        loop {
                            let cur = slot.load(Ordering::Relaxed);
                            if cur == u32::MAX {
                                if slot
                                    .compare_exchange_weak(
                                        u32::MAX,
                                        idx,
                                        Ordering::Relaxed,
                                        Ordering::Relaxed,
                                    )
                                    .is_ok()
                                {
                                    break;
                                }
                            } else {
                                fail.store(1, Ordering::Relaxed);
                                break;
                            }
                        }
                    };
                    match d {
                        SuszDecl::Fast { index, name, .. } => {
                            claim(*index, *name, merge_fail)
                        }
                        SuszDecl::SimpleInd { index, raw } => {
                            claim(*index, raw.name, merge_fail);
                            for (cn, _, _) in &raw.constructors {
                                claim(*index, *cn, merge_fail);
                            }
                            claim(*index, raw.rec_name, merge_fail);
                        }
                        SuszDecl::FallbackInd { index, raw } => {
                            for ty in &raw.types {
                                claim(*index, ty.head.name, merge_fail);
                            }
                            for c in &raw.ctors {
                                claim(*index, c.head.name, merge_fail);
                            }
                            for r in &raw.recs {
                                claim(*index, r.head.name, merge_fail);
                            }
                        }
                    }
                }
                for (k, (_, rl)) in out.levels.iter().enumerate() {
                    unsafe {
                        (levels_ptr as *mut RawLevel)
                            .add(plan.level_start as usize + k)
                            .write(*rl);
                    }
                }
                for (k, p) in out.patches.iter().enumerate() {
                    let mut np = *p;
                    if let MainPatch::Const { us_off, .. } = &mut np {
                        *us_off += base.us;
                    }
                    unsafe {
                        (patches_ptr as *mut MainPatch).add(base.patch + k).write(np);
                    }
                }
                for (k, m) in out.multi.iter().enumerate() {
                    unsafe {
                        (multi_ptr as *mut (u32, u32, u32, u16))
                            .add(base.multi + k)
                            .write((m.0, m.1, m.2 + base.us, m.3));
                    }
                }
                if !out.us_pool.is_empty() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            out.us_pool.as_ptr(),
                            (us_ptr as *mut u32).add(base.us as usize),
                            out.us_pool.len(),
                        );
                    }
                }
                if !out.lp_pool.is_empty() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            out.lp_pool.as_ptr(),
                            (lp_ptr as *mut u32).add(base.lp as usize),
                            out.lp_pool.len(),
                        );
                    }
                }
                for (k, d) in out.decls.iter_mut().enumerate() {
                    if let SuszDecl::Fast { lp_off, .. } = d {
                        *lp_off += base.lp;
                    }
                    let v = unsafe { std::ptr::read(d) };
                    unsafe {
                        (decls_ptr as *mut SuszDecl)
                            .add(plan.decl_start as usize + k)
                            .write(v);
                    }
                }
                unsafe {
                    out.decls.set_len(0);
                }
                for (k, (local, blk)) in out.proof_blocks.iter().enumerate() {
                    unsafe {
                        (proofs_ptr as *mut (usize, BlockRef))
                            .add(base.proof + k)
                            .write((plan.decl_start as usize + local, *blk));
                    }
                }
                for kind in 0..3 {
                    if !out.frontier[kind].is_empty() {
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                out.frontier[kind].as_ptr(),
                                (frontier_ptrs[kind] as *mut u32).add(base.frontier[kind]),
                                out.frontier[kind].len(),
                            );
                        }
                    }
                }
                if !out.str_patches.is_empty() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            out.str_patches.as_ptr(),
                            (strp_ptr as *mut (u32, u32, u32)).add(base.strp),
                            out.str_patches.len(),
                        );
                    }
                }
                if !out.big_patches.is_empty() {
                    unsafe {
                        std::ptr::copy_nonoverlapping(
                            out.big_patches.as_ptr(),
                            (bigp_ptr as *mut (u32, u32, u32)).add(base.bigp),
                            out.big_patches.len(),
                        );
                    }
                }
                // Release this chunk's temporary buffers immediately on the
                // worker thread to avoid holding both per-chunk and merged
                // vectors simultaneously at peak load RSS.
                out.patches = Vec::new();
                out.multi = Vec::new();
                out.us_pool = Vec::new();
                out.lp_pool = Vec::new();
                out.decls = Vec::new();
                out.proof_blocks = Vec::new();
                out.levels = Vec::new();
                out.frontier = [Vec::new(), Vec::new(), Vec::new()];
                out.str_patches = Vec::new();
                out.big_patches = Vec::new();
            }));
        }
    });
    if merge_fail.load(Ordering::Relaxed) != 0 {
        return None;
    }
    unsafe {
        raw_levels.set_len(t_levels);
        main_patches.set_len(t_patch);
        main_multi.set_len(t_multi);
        us_pool.set_len(t_us as usize);
        lp_pool.set_len(t_lp as usize);
        decls.set_len(t_decls);
        proof_blocks.set_len(t_proof);
        for k in 0..3 {
            frontier[k].set_len(t_frontier[k]);
        }
        main_str_patches.set_len(t_str);
        main_big_patches.set_len(t_big);
    }
    let tp_merge = Instant::now();
    if timing {
        eprintln!(
            "[aitp susz_par_timing] count={:.3}s decode={:.3}s merge={:.3}s chunks={} decl_of={}",
            (tp_count - tp0).as_secs_f64(),
            (tp_decode - tp_count).as_secs_f64(),
            (tp_merge - tp_decode).as_secs_f64(),
            plans.len(),
            decl_of.len(),
        );
    }
    Some(Phase1Out {
        raw_names,
        overflow_name_bytes: Vec::new(),
        needed_in,
        raw_levels,
        main_patches,
        main_multi_patches: main_multi,
        us_pool,
        lp_pool,
        decls,
        proof_blocks,
        total_proof_exprs,
        main_str_patches,
        main_big_patches,
        own_tables: Some(OwnTables { frontier, decl_of }),
        serial_state: None,
    })
}

fn check_susz_fast(
    bytes: Arc<FileBytes>,
    backing_file: Option<Arc<std::fs::File>>,
    file: File<'_>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    check_susz_fast_inner(bytes, backing_file, file, kernel, threads, skip_checks, false)
}

fn check_susz_fast_inner(
    bytes: Arc<FileBytes>,
    backing_file: Option<Arc<std::fs::File>>,
    file: File<'_>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
    force_serial: bool,
) -> Result<usize> {
    let timing = false;
    let t0 = Instant::now();
    let load_span = crate::profiler::enter_span("load_susz");

    let format_v32 = file.section(susz::format::SEC_FLAGS).is_some();
    kernel.set_format_v32(format_v32);
    kernel.disable_arena_index();
    kernel.defer_checks();

    let max_cap = bytes.len();
    let total_in = (file.counts[0] as usize).min(max_cap).max(1);
    let total_il = (file.counts[1] as usize).min(max_cap).max(1);
    let main_exprs = (file.counts[2] as usize).min(max_cap);
    let est_decls = (file.counts[3] as usize).min(max_cap);

    let bytes_slice: &[u8] = &bytes[..];
    let parallel_attempt = !force_serial
        && threads > 1
        && est_decls >= 4096
        && (file.counts[2] as usize) < u32::MAX as usize - 1;
    let mut loaded: Option<Phase1Out> = None;
    if parallel_attempt {
        #[cfg(unix)]
        let mapped_base = bytes.mapped_ptr().map(|p| p as usize);
        #[cfg(not(unix))]
        let mapped_base = None::<usize>;
        loaded = parallel_phase1(
            bytes_slice,
            &file,
            kernel,
            threads,
            total_in,
            total_il,
            main_exprs,
            est_decls,
            mapped_base,
        );
        if loaded.is_none() {
            // Parallel attempt may have written part of the arena; the kernel
            // was a fresh default at entry, so reset and redo serially.
            *kernel = Kernel::default();
            kernel.set_format_v32(format_v32);
            kernel.disable_arena_index();
            kernel.defer_checks();
        }
    }
    let loaded = match loaded {
        Some(x) => x,
        None => serial_phase1(
            bytes_slice,
            &file,
            kernel,
            total_in,
            total_il,
            main_exprs,
            est_decls,
        )?,
    };
    #[cfg(unix)]
    let main_range =
        file.section(susz::format::SEC_MAIN).map(|s| (s.offset as usize, s.length as usize));
    drop(file);
    let t1 = Instant::now();

    let Phase1Out {
        raw_names,
        mut overflow_name_bytes,
        mut needed_in,
        raw_levels,
        main_patches,
        main_multi_patches,
        us_pool,
        lp_pool,
        mut decls,
        proof_blocks,
        total_proof_exprs,
        main_str_patches,
        main_big_patches,
        own_tables,
        mut serial_state,
    } = loaded;

    // Decide lazy vs eager proof mode up front so large files can drop
    // `raw_names` / `needed_in` immediately after Phase 2a.
    let total_proof_usize = usize::try_from(total_proof_exprs)
        .map_err(|_| invalid("proof expression count overflow"))?;
    let lazy_proofs = !skip_checks && total_proof_usize >= 500_000;

    // Phase 2a: Parallel 32-shard `Name` interning (only referenced names!).
    let needed_atomic: &[AtomicU8] = unsafe {
        std::slice::from_raw_parts(needed_in.as_ptr() as *const AtomicU8, needed_in.len())
    };
    let slab_slices: [&[u8]; 2] = [&bytes[..], overflow_name_bytes.as_slice()];
    let (resolved_names, nat_names, mut max_name_bound) =
        resolve_names_parallel(raw_names.as_slice(), &slab_slices, needed_atomic, threads);
    let mut raw_names = Some(raw_names);
    if lazy_proofs {
        // Lazy proof blocks only reference declared constants/structures (already
        // resolved in `resolved_names`), so drop the 16 B/name raw table now!
        raw_names = None;
        needed_in = Vec::new();
        overflow_name_bytes = Vec::new();
    }
    let t2 = Instant::now();
    // Name bytes were the last readers of MAIN; drop its resident pages
    // (later phases work from in-memory tables, and lazy proof decoding
    // uses the separate PROOFS range / backing file).
    #[cfg(unix)]
    if let Some((off, len)) = main_range {
        bytes.release_range(off, len);
    }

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

    // Phase 3: Parallel `MAIN` patching + (for small files or explicit eager
    // mode) parallel `PROOFS` block decoding directly into `Arena::nodes`.
    if !lazy_proofs
        && main_exprs
            .checked_add(total_proof_usize)
            .is_none_or(|sum| sum >= u32::MAX as usize)
    {
        return Err(invalid("expression arena index overflow"));
    }

    let mut block_root_for_decl: Vec<u32> = Vec::new();
    let block_jobs: Vec<(usize, BlockRef, usize)> = if lazy_proofs {
        drop(proof_blocks);
        Vec::new()
    } else {
        let mut large_jobs: Vec<(usize, BlockRef, usize)> = Vec::new();
        let mut small_jobs: Vec<(usize, BlockRef, usize)> = Vec::with_capacity(proof_blocks.len());
        block_root_for_decl = vec![0; decls.len()];
        let mut rel_cursor = 0usize;
        for (decl_vec_idx, block) in proof_blocks {
            let count = block.exprs as usize;
            if count >= 512 {
                large_jobs.push((decl_vec_idx, block, rel_cursor));
            } else {
                small_jobs.push((decl_vec_idx, block, rel_cursor));
            }
            rel_cursor += count;
            block_root_for_decl[decl_vec_idx] = (main_exprs + rel_cursor) as u32;
        }
        debug_assert_eq!(rel_cursor, total_proof_usize);
        let mut jobs = Vec::with_capacity(large_jobs.len() + small_jobs.len());
        jobs.extend_from_slice(&large_jobs);
        jobs.extend_from_slice(&small_jobs);
        jobs
    };

    let (proof_base, writer) = if lazy_proofs {
        (main_exprs, kernel.patch_unindexed_writer())
    } else {
        let (base, w) = kernel.prepare_unindexed_batch(total_proof_usize);
        debug_assert_eq!(base, main_exprs);
        (base, w)
    };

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
    let state_ref: Option<&State> = serial_state.as_ref();
    let proof_anomaly = AtomicU8::new(0);
    // Track which constants/structures are referenced by `MAIN` expressions
    // (types and unfoldable definition bodies) so `compact_arena` can pack hot
    // persistent definitions into dense THP RAM and isolate unreferenced leaf
    // theorem types into the evictable file-backed slab.
    let ref_bits: Vec<AtomicU64> = (0..max_name_bound.div_ceil(64))
        .map(|_| AtomicU64::new(0))
        .collect();
    #[inline(always)]
    fn mark_ref(bits: &[AtomicU64], nm: Name) {
        let raw = nm.raw() as usize;
        if let Some(word) = bits.get(raw >> 6) {
            let bit = 1u64 << (raw & 63);
            if (word.load(Ordering::Relaxed) & bit) == 0 {
                word.fetch_or(bit, Ordering::Relaxed);
            }
        }
    }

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
        let own_tables_ref = own_tables.as_ref();
        let proof_anomaly_ref = &proof_anomaly;
        let ref_bits_ref = &ref_bits;

        for slot in worker_outs.iter_mut() {
            scope.spawn(crate::sampler::worker(move || {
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
                                let nm = resolved_names[name as usize];
                                mark_ref(ref_bits_ref, nm);
                                (slot, Node::Const(nm, levels))
                            }
                            MainPatch::Sort { slot, lvl } => {
                                (slot, Node::Sort(resolved_levels[lvl as usize]))
                            }
                            MainPatch::Proj {
                                slot,
                                name,
                                idx,
                                st,
                            } => {
                                let nm = resolved_names[name as usize];
                                mark_ref(ref_bits_ref, nm);
                                (
                                    slot,
                                    Node::Proj(nm, idx, unsafe {
                                        ExprId::from_raw_unchecked(st + 1)
                                    }),
                                )
                            }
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
                    if proof_anomaly_ref.load(Ordering::Relaxed) != 0 {
                        break;
                    }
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

                        let res = if let Some(own) = own_tables_ref {
                            decode_block_own(bytes_ref, &block, own, |k, expr| {
                                let cur_slot = (abs_start + k as usize) as u32;
                                #[inline(always)]
                                fn resolve_r_own(abs_start: usize, r: Ref) -> ExprId {
                                    match r {
                                        Ref::Main(id) => unsafe {
                                            ExprId::from_raw_unchecked(id + 1)
                                        },
                                        Ref::Block(b) => unsafe {
                                            ExprId::from_raw_unchecked(
                                                (abs_start + b as usize) as u32 + 1,
                                            )
                                        },
                                    }
                                }
                                let node = match expr {
                                    OwnExpr::App(f, a) => Node::App(
                                        resolve_r_own(abs_start, *f),
                                        resolve_r_own(abs_start, *a),
                                    ),
                                    OwnExpr::Lam(bi, _, t, b) => {
                                        if *bi > 3 {
                                            return Err(invalid(
                                                "invalid binder info in Susz record",
                                            ));
                                        }
                                        Node::Lam(
                                            resolve_r_own(abs_start, *t),
                                            resolve_r_own(abs_start, *b),
                                        )
                                    }
                                    OwnExpr::Pi(bi, _, t, b) => {
                                        if *bi > 3 {
                                            return Err(invalid(
                                                "invalid binder info in Susz record",
                                            ));
                                        }
                                        Node::Pi(
                                            resolve_r_own(abs_start, *t),
                                            resolve_r_own(abs_start, *b),
                                        )
                                    }
                                    OwnExpr::BVar(n) => Node::Bvar(to_usize(*n)?),
                                    OwnExpr::Sort(l) => {
                                        Node::Sort(resolved_levels[*l as usize])
                                    }
                                    OwnExpr::Const(n, us) => {
                                        let n_idx = *n as usize;
                                        let ulen = us.len();
                                        if needed_in.get(n_idx).copied().unwrap_or(0) != 0
                                            && ulen <= 1
                                        {
                                            let levels = if ulen == 0 {
                                                empty_levels
                                            } else {
                                                single_levels[us[0] as usize]
                                            };
                                            Node::Const(resolved_names[n_idx], levels)
                                        } else {
                                            let us_off = w_us_pool.len() as u32;
                                            let us_len = u16::try_from(us.len()).map_err(
                                                |_| invalid("universe level list too long"),
                                            )?;
                                            w_us_pool.extend_from_slice(us);
                                            patches.push(ProofPatch::ConstMulti {
                                                slot: cur_slot,
                                                name: *n,
                                                us_off,
                                                us_len,
                                            });
                                            Node::Bvar(0)
                                        }
                                    }
                                    OwnExpr::Let(_, t, v, b) => Node::Let(
                                        resolve_r_own(abs_start, *t),
                                        resolve_r_own(abs_start, *v),
                                        resolve_r_own(abs_start, *b),
                                    ),
                                    OwnExpr::Nat(nb) => match try_inline_nat_le(nb) {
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
                                    OwnExpr::Str(s) => {
                                        let off = s.as_ptr() as usize - bytes_base;
                                        patches.push(ProofPatch::Str {
                                            slot: cur_slot,
                                            off,
                                            len: s.len(),
                                        });
                                        Node::Bvar(0)
                                    }
                                    OwnExpr::Proj(n, idx, s) => {
                                        let idx_u32 = u32::try_from(*idx).map_err(|_| {
                                            invalid("projection index out of range")
                                        })?;
                                        let rs = resolve_r_own(abs_start, *s);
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
                            })
                            .map_err(|()| Stop::Visitor(invalid("susz proof block anomaly")))
                        } else {
                            decode_block(bytes_ref, state_ref.unwrap(), block, |k, expr| {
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
                            })
                        };

                        if let Err(stop) = res {
                            // Zero-fill any uninitialized tail slots in this block so `Arena`
                            // stays completely initialized even on error paths.
                            while cursor.index() < cursor.end() {
                                unsafe {
                                    cursor.push(Node::Bvar(0));
                                }
                            }
                            if own_tables_ref.is_some() {
                                proof_anomaly_ref.store(1, Ordering::Relaxed);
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
            }));
        }
    });

    if !lazy_proofs {
        unsafe {
            kernel.commit_unindexed_batch(total_proof_usize);
        }
    }
    if proof_anomaly.load(Ordering::Relaxed) != 0 && !force_serial {
        drop(load_span);
        *kernel = Kernel::default();
        let file = File::open(&bytes[..]).map_err(susz_failure)?;
        kernel.set_format_v32(file.section(susz::format::SEC_FLAGS).is_some());
        let file: File<'static> = unsafe { std::mem::transmute(file) };
        return check_susz_fast_inner(bytes, backing_file, file, kernel, threads, skip_checks, true);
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
    // and any unreferenced names in hostile blocks. Pair (`len == 2`) results
    // go through a direct-mapped cache; node write-back for MAIN multi
    // patches then runs in parallel.
    let mut pair_table: Vec<(u64, Levels)> = vec![(u64::MAX, Levels::EMPTY); 1 << 17];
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
                let key = ((u0 as u64) << 32) | (u1 as u64);
                let mut h = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 47) as usize & 0x1_ffff;
                loop {
                    let (k, v) = pair_table[h];
                    if k == key {
                        return v;
                    }
                    if k == u64::MAX {
                        let lv = Levels::from_univs(&[
                            resolved_levels[u0 as usize],
                            resolved_levels[u1 as usize],
                        ]);
                        pair_table[h] = (key, lv);
                        return lv;
                    }
                    h = (h + 1) & 0x1_ffff;
                }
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

    let (dbg_main_multi_len, dbg_multi_len2, dbg_multi_lenbig) = if timing {
        let (mut a, mut b) = (0u64, 0u64);
        for &(_, _, _, l) in &main_multi_patches {
            if l == 2 {
                a += 1;
            } else if l > 2 {
                b += 1;
            }
        }
        (main_multi_patches.len(), a, b)
    } else {
        (main_multi_patches.len(), 0, 0)
    };
    let mut multi_levels: Vec<Levels> = Vec::with_capacity(dbg_main_multi_len);
    for &(_, _, us_off, us_len) in &main_multi_patches {
        multi_levels.push(resolve_levels_slice(&us_pool, us_off, us_len));
    }
    let t_multi_resolved = Instant::now();
    {
        let total = multi_levels.len();
        let next = AtomicUsize::new(0);
        let chunk = 8192usize;
        std::thread::scope(|scope| {
            for _ in 0..threads.min(24).max(1) {
                let next = &next;
                let patches_ref = &main_multi_patches;
                let levels_ref = &multi_levels;
                let names_ref = &resolved_names;
                let writer_ref = &writer;
                let ref_bits_ref = &ref_bits;
                scope.spawn(crate::sampler::worker(move || loop {
                    let s = next.fetch_add(chunk, Ordering::Relaxed);
                    if s >= total {
                        break;
                    }
                    let e = (s + chunk).min(total);
                    for i in s..e {
                        let (slot, name, _, _) = patches_ref[i];
                        let nm = names_ref[name as usize];
                        mark_ref(ref_bits_ref, nm);
                        unsafe {
                            writer_ref.write_one(
                                slot as usize,
                                Node::Const(nm, levels_ref[i]),
                            );
                        }
                    }
                }));
            }
        });
    }
    let t_multi_written = Instant::now();
    drop(main_multi_patches);
    drop(multi_levels);

    // MAIN `Str` / non-inline `Nat` literals deferred by the parallel scanner
    // (per-thread interning is unsafe from workers; resolve on this thread).
    for &(slot, off, len) in &main_str_patches {
        let s = unsafe { std::str::from_utf8_unchecked(&bytes[off as usize..off as usize + len as usize]) };
        unsafe {
            writer.write_one(slot as usize, Node::String(StrLit::new(s)));
        }
    }
    let dbg_main_str_len = main_str_patches.len();
    drop(main_str_patches);
    for &(slot, off, len) in &main_big_patches {
        let lit = Kernel::nat_lit_from_le_bytes(&bytes[off as usize..off as usize + len as usize])?;
        unsafe {
            writer.write_one(slot as usize, Node::Nat(lit));
        }
    }
    let dbg_main_big_len = main_big_patches.len();
    drop(main_big_patches);
    let t_mainpatch_end = Instant::now();
    if lazy_proofs {
        writer.evict_range(524_288, main_exprs);
    }

    let slab_slices_main: [&[u8]; 2] = [&bytes[..], overflow_name_bytes.as_slice()];
    let mut resolve_maybe_unseen_name = |n: u32| -> Name {
        let idx = n as usize;
        if needed_in.get(idx).copied().unwrap_or(0) != 0 {
            return resolved_names[idx];
        }
        let Some(ref rn) = raw_names else {
            return resolved_names.get(idx).copied().unwrap_or(Name::from_raw(0));
        };
        format_raw_name(
            n,
            rn.as_slice(),
            &slab_slices_main,
            &mut name_stack,
            &mut name_buf,
            &mut (u32::MAX, 0),
        );
        let s = unsafe { std::str::from_utf8_unchecked(&name_buf) };
        let interned = Name::new(s);
        max_name_bound = max_name_bound.max(interned.raw() as usize + 1);
        interned
    };

    if timing {
        let (mut n_cm, mut n_pn, mut n_str, mut n_big) = (0u64, 0u64, 0u64, 0u64);
        for out in worker_outs.iter().flatten() {
            for p in &out.patches {
                match p {
                    ProofPatch::ConstMulti { .. } => n_cm += 1,
                    ProofPatch::ProjName { .. } => n_pn += 1,
                    ProofPatch::Str { .. } => n_str += 1,
                    ProofPatch::BigNat { .. } => n_big += 1,
                }
            }
        }
        eprintln!(
            "[aitp susz_patch_counts] main_multi={} main_str={} main_big={} proof_constmulti={} proof_projname={} proof_str={} proof_big={}",
            dbg_main_multi_len, dbg_main_str_len, dbg_main_big_len, n_cm, n_pn, n_str, n_big,
        );
        eprintln!(
            "[aitp susz_patch_counts2] main_multi_len2={} main_multi_lenbig={}",
            dbg_multi_len2, dbg_multi_lenbig,
        );
    }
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

    let t_patch_end = Instant::now();
    // Free temporary load tables BEFORE checking.
    #[cfg(feature = "attribution")]
    {
        use crate::attribution::{memory, vector};
        memory(serde_json::json!({
            "event":"reader", "format":"susz", "names":vector(&resolved_names),
            "levels":vector(&resolved_levels), "single_levels":vector(&single_levels),
            "decls":vector(&decls), "params":vector(&lp_pool), "patches":vector(&main_patches),
            "us_pool":vector(&us_pool), "arena":kernel.arena().profile_memory(),
        }));
    }
    drop(worker_outs);
    drop(main_patches);
    drop(us_pool);
    drop(block_jobs);
    enum PostLoadCtx {
        None,
        LazyFast {
            backing: SuszBacking,
            own: Option<LazyOwnTables>,
            state: Option<State>,
            levels: Vec<Univ>,
            single_levels: Vec<Levels>,
        },
        DeferredErrs {
            bytes: Arc<FileBytes>,
            state: State,
            levels: Vec<Univ>,
        },
    }
    drop(raw_names);
    drop(needed_in);
    drop(overflow_name_bytes);
    let post_load_ctx = if lazy_proofs {
        let own = own_tables.map(|o| {
            let [fn_ids, mut flevels, mut fexprs] = o.frontier;
            let mut fnames: Vec<(Name, u32)> = Vec::with_capacity(fn_ids.len());
            for n in fn_ids {
                let idx = n as usize;
                fnames.push((
                    resolved_names.get(idx).copied().unwrap_or(Name::from_raw(0)),
                    o.decl_of.get(idx).copied().unwrap_or(u32::MAX),
                ));
            }
            drop(o.decl_of);
            flevels.shrink_to_fit();
            fexprs.shrink_to_fit();
            LazyOwnTables {
                fnames,
                flevels,
                fexprs,
            }
        });
        let mut resolved_levels = resolved_levels;
        resolved_levels.shrink_to_fit();
        let mut single_levels = single_levels;
        single_levels.shrink_to_fit();
        let backing = {
            #[cfg(unix)]
            if own.is_some()
                && let Some(f) = backing_file
            {
                // Unmap the entire Susz file immediately! Proof blocks are
                // served from the OS page cache via `pread` with ~0 MB RssFile.
                drop(bytes);
                SuszBacking::File(f)
            } else {
                SuszBacking::Bytes(bytes)
            }
            #[cfg(not(unix))]
            {
                let _ = backing_file;
                SuszBacking::Bytes(bytes)
            }
        };
        PostLoadCtx::LazyFast {
            backing,
            own,
            state: serial_state.take(),
            levels: resolved_levels,
            single_levels,
        }
    } else {
        drop(backing_file);
        drop(single_levels);
        drop(own_tables);
        if deferred_block_errs.is_empty() {
            drop(bytes);
            drop(resolved_levels);
            PostLoadCtx::None
        } else if let Some(st) = serial_state.take() {
            PostLoadCtx::DeferredErrs {
                bytes,
                state: st,
                levels: resolved_levels,
            }
        } else {
            drop(bytes);
            drop(resolved_levels);
            PostLoadCtx::None
        }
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
                scope.spawn(crate::sampler::worker(move || {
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
                }));
            }
        });
    }
    let t5 = Instant::now();
    if timing {
        eprintln!(
            "[aitp susz_patch_timing] patch3c={:.3}s (main_multi={:.3}s [resolve={:.3}s write={:.3}s str/big={:.3}s] proof={:.3}s) drops+precheck={:.3}s",
            (t_patch_end - t4).as_secs_f64(),
            (t_mainpatch_end - t4).as_secs_f64(),
            (t_multi_resolved - t4).as_secs_f64(),
            (t_multi_written - t_multi_resolved).as_secs_f64(),
            (t_mainpatch_end - t_multi_written).as_secs_f64(),
            (t_patch_end - t_mainpatch_end).as_secs_f64(),
            (t5 - t_patch_end).as_secs_f64(),
        );
    }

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
                        if lazy_proofs || deferred_block_errs.contains_key(&decl_vec_idx) {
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
                match post_load_ctx {
                    PostLoadCtx::LazyFast {
                        backing,
                        own,
                        state,
                        levels: fb_levels,
                        single_levels,
                    } if !err_blocks_map.is_empty() => {
                        let ctx_names = if own.is_some() {
                            drop(resolved_names);
                            Vec::new()
                        } else {
                            let mut n = resolved_names;
                            n.shrink_to_fit();
                            n
                        };
                        let ctx = Arc::new(SuszProofContext {
                            source: SuszBlockSource::Fast {
                                backing,
                                own,
                                state,
                                main_exprs: main_exprs as u32,
                                single_levels,
                            },
                            names: ctx_names,
                            levels: fb_levels,
                            blocks: SuszProofContext::sorted_blocks(err_blocks_map),
                            total_proof_exprs: total_proof_usize,
                        });
                        kernel.set_susz_context(ctx);
                    }
                    PostLoadCtx::DeferredErrs {
                        bytes: fb_bytes,
                        state: fb_state,
                        levels: fb_levels,
                    } if !err_blocks_map.is_empty() => {
                        let main_expr_ids: Vec<ExprId> = (0..main_exprs as u32)
                            .map(|i| ExprId::from_raw(i + 1).unwrap())
                            .collect();
                        let ctx = Arc::new(SuszProofContext {
                            source: SuszBlockSource::Serial {
                                bytes: fb_bytes,
                                state: fb_state,
                                exprs: main_expr_ids,
                            },
                            names: resolved_names,
                            levels: fb_levels,
                            blocks: SuszProofContext::sorted_blocks(err_blocks_map),
                            total_proof_exprs: total_proof_usize,
                        });
                        kernel.set_susz_context(ctx);
                    }
                    _ => {}
                }
                kernel.set_referenced_names(ref_bits.into_iter().map(|a| a.into_inner()).collect());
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
        match post_load_ctx {
            PostLoadCtx::LazyFast {
                backing,
                own,
                state,
                levels: fb_levels,
                single_levels,
            } if !err_blocks_map.is_empty() => {
                let ctx_names = if own.is_some() {
                    drop(resolved_names);
                    Vec::new()
                } else {
                    let mut n = resolved_names;
                    n.shrink_to_fit();
                    n
                };
                let ctx = Arc::new(SuszProofContext {
                    source: SuszBlockSource::Fast {
                        backing,
                        own,
                        state,
                        main_exprs: main_exprs as u32,
                        single_levels,
                    },
                    names: ctx_names,
                    levels: fb_levels,
                    blocks: SuszProofContext::sorted_blocks(err_blocks_map),
                    total_proof_exprs: total_proof_usize,
                });
                kernel.set_susz_context(ctx);
            }
            PostLoadCtx::DeferredErrs {
                bytes: fb_bytes,
                state: fb_state,
                levels: fb_levels,
            } if !err_blocks_map.is_empty() => {
                let main_expr_ids: Vec<ExprId> = (0..main_exprs as u32)
                    .map(|i| ExprId::from_raw(i + 1).unwrap())
                    .collect();
                let ctx = Arc::new(SuszProofContext {
                    source: SuszBlockSource::Serial {
                        bytes: fb_bytes,
                        state: fb_state,
                        exprs: main_expr_ids,
                    },
                    names: resolved_names,
                    levels: fb_levels,
                    blocks: SuszProofContext::sorted_blocks(err_blocks_map),
                    total_proof_exprs: total_proof_usize,
                });
                kernel.set_susz_context(ctx);
            }
            _ => {
                drop(resolved_names);
            }
        }
        drop(decls);
        drop(lp_pool);
        drop(block_root_for_decl);
        kernel.set_referenced_names(ref_bits.into_iter().map(|a| a.into_inner()).collect());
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
        if self.resolve_names(ty.all) != [type_name] {
            return Err(invalid("invalid enumeration metadata"));
        }
        let mut constructors = Vec::with_capacity(ind.ctors.len());
        for (i, ctor) in ind.ctors.iter().enumerate() {
            let (ctor_name, ctor_params, ctor_ty) = self.head(&ctor.head);
            if ctor.is_unsafe != ty.is_unsafe
                || to_usize(ctor.num_params)? != num_params
                || to_usize(ctor.cidx)? != i
                || self.names[ctor.induct as usize] != type_name
                || ctor_params != type_params
            {
                return Err(invalid("invalid enumeration constructor metadata"));
            }
            let fields = to_usize(ctor.num_fields)?;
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
            if rec.is_unsafe != ty.is_unsafe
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
                num_minors: None,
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
            flags: map_susz_flags(ty.flags),
            is_unsafe: ty.is_unsafe,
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
        let block_unsafe = ind.types.first().is_some_and(|ty| ty.is_unsafe);
        let mut block = Vec::with_capacity(ind.types.len());
        let mut total = 0usize;
        for ty in &ind.types {
            let (type_name, type_params, type_expr) = self.head(&ty.head);
            if ty.is_unsafe != block_unsafe || self.resolve_names(ty.all) != members {
                return Err(invalid("invalid inductive block membership"));
            }
            let num_params = to_usize(ty.num_params)?;
            let mut constructors = Vec::new();
            for ctor in &ind.ctors {
                if self.names[ctor.induct as usize] != type_name {
                    continue;
                }
                let (ctor_name, ctor_params, ctor_ty) = self.head(&ctor.head);
                if ctor.is_unsafe != block_unsafe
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
                    flags: map_susz_flags(ty.flags),
                    is_unsafe: block_unsafe,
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
            if rec.is_unsafe != block_unsafe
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
                num_minors: None,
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
    backing_file: Option<Arc<std::fs::File>>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    let file = File::open(&bytes[..]).map_err(susz_failure)?;
    kernel.set_format_v32(file.section(susz::format::SEC_FLAGS).is_some());

    let main_exprs = file.counts[2] as usize;
    let use_unindexed = main_exprs >= 250_000
        || crate::scheduler::unindexed_by_default(threads, main_exprs >= 250_000, skip_checks);
    let defer = threads > 1 || use_unindexed || skip_checks;

    if use_unindexed && defer {
        // SAFETY: `File<'a>` borrows `&bytes[..]` only inside `check_susz_fast`,
        // which drops `file` before `bytes` is moved or dropped.
        let file_detached: File<'static> = unsafe { std::mem::transmute(file) };
        return check_susz_fast(bytes, backing_file, file_detached, kernel, threads, skip_checks);
    }

    if use_unindexed {
        kernel.disable_arena_index();
    } else if main_exprs >= 64 {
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
    // The serial decode has passed over the whole file; drop its resident
    // mapped pages. Lazy proof-block decoding re-faults block pages on
    // demand (transparent for private file mappings).
    #[cfg(unix)]
    bytes.release_range(0, bytes.len());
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
                        source: SuszBlockSource::Serial {
                            bytes,
                            state: decoded.state,
                            exprs,
                        },
                        names,
                        levels,
                        blocks: SuszProofContext::sorted_blocks(blocks),
                        total_proof_exprs: 0,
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
                            source: SuszBlockSource::Serial { bytes, state, exprs },
                            names,
                            levels,
                            blocks: SuszProofContext::sorted_blocks(blocks),
                            total_proof_exprs: 0,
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
        let count = check_susz_fast(bytes, None, file_detached, &mut kernel, 2, false)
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
        let err = check_susz_fast(bytes, None, file_detached, &mut kernel, 2, false)
            .expect_err("type mismatch must be rejected");
        assert!(err.to_string().contains("type mismatch"));
    }

    #[test]
    fn field0_eta_thm_accepted() {
        // `forall x y : CompletionItemTag, x = y := fun x y => Eq.refl x`
        // where the inductive has a single fieldless constructor: every two
        // inhabitants are definitionally equal by structure eta.
        let ndjson = include_str!("../../tests/fixtures/lsp_eta.ndjson");
        let count = crate::scheduler::check(std::io::Cursor::new(ndjson))
            .expect("field-0 eta theorem must accept");
        assert_eq!(count, 3);
    }

    #[test]
    fn distinct_bvars_eq_rejected() {
        // Same shape over a plain axiom type (no eta): `forall x y : P, x = y
        // := fun x y => Eq.refl x` must be rejected.
        let ndjson = include_str!("../../tests/fixtures/eq_bad.ndjson");
        assert!(crate::scheduler::check(std::io::Cursor::new(ndjson)).is_err());
    }
}

#[cfg(feature = "attribution")]
impl SuszProofContext {
    pub(crate) fn profile_memory(&self) -> serde_json::Value {
        use crate::attribution::vector as info;
        serde_json::json!({
            "names":info(&self.names),
            "levels":info(&self.levels),
            "blocks":info(&self.blocks),
        })
    }
}
