//! Susz 1 binary input: direct zero-JSON decoding into `Kernel` with lazy
//! parallel proof-block decoding on worker threads.

use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Levels, Univ},
        lit::StrLit,
        name::Name,
    },
    error::{Error, Result},
    hash::HashMap,
    kernel::{
        Kernel,
        inductive::{SimpleInductive, SimpleRecursor},
    },
};
use std::{cell::RefCell, fmt::Write as _, sync::Arc};
use susz::read::{
    BlockRef, Component, Decl, Expr, Failure, File, Head, Hints, Ids, Inductive, Level, Ref,
    State, Stop, Visit, decode, decode_block,
};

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

/// Shared read-only Susz MAIN state and tables for parallel proof-block
/// decoding on worker threads.
pub(crate) struct SuszProofContext {
    bytes: Arc<Vec<u8>>,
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

        // Keep scratch buffers bounded so a single huge block does not pin RAM.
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
pub fn check_susz(
    bytes: Arc<Vec<u8>>,
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    let file = File::open(&bytes).map_err(susz_failure)?;

    let main_exprs = file.counts[2] as usize;
    let unindexed_override = std::env::var("AITP_UNINDEXED_ARENA").ok();
    let use_unindexed = match unindexed_override.as_deref() {
        Some("1") => true,
        Some("0") => false,
        _ => crate::scheduler::unindexed_by_default(threads, main_exprs >= 250_000, skip_checks),
    };
    if use_unindexed {
        kernel.disable_arena_index();
    } else if main_exprs >= 64
        && std::env::var("AITP_PRESIZE").map_or(true, |value| value != "0")
    {
        kernel.reserve_nodes(main_exprs);
    }
    let defer = (threads > 1 || use_unindexed) && !skip_checks;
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
                if let Some(failure) =
                    crate::scheduler::check_parallel(kernel, tasks, threads)
                {
                    return Err(failure);
                }
            }
            Ok(count)
        }
        Err(Stop::File(failure)) => Err(susz_failure(failure)),
        Err(Stop::Visitor(err)) => {
            // Cold error path: a declaration failed mid-MAIN while earlier
            // declarations were deferred. Check queued tasks first so we
            // report the earliest failure in file order.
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
                        // Advance a fresh Main iterator up to the failed decl
                        // to recover `State` for decoding earlier proof blocks.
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
                    if let Some(failure) =
                        crate::scheduler::check_parallel(kernel, tasks, threads)
                    {
                        return Err(failure);
                    }
                }
            }
            Err(err)
        }
    }
}
