mod defeq;
mod diagnostics;
mod eval;
mod fast_eval;
mod hc;
pub(crate) mod inductive;
mod infer;
mod literal;
pub(crate) mod natural;
pub(crate) mod nested;
mod projection;
mod quotient;
mod recursor;
mod subst;
mod universe;
mod whnf;

use crate::hash::{HashMap, HashSet};
use std::sync::Arc;
use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::Arena,
        name::{Name, Params},
    },
    environment::{Constant, DenseExprMap, DenseHeightMap, Environment},
    error::{ErrKind, Error, Result},
    reader::schema::Declaration,
};

/// Clearing a hash table costs time in proportion to its capacity, so a table
/// that one large declaration has grown is dropped rather than cleared for
/// every later declaration.
const RESET_CAPACITY: usize = 1 << 14;

/// Maximum nesting of kernel calls. Unfolding `x - 57344` with `x` free
/// nests once per unit of the literal, so this must cover such numerals;
/// `main` gives the checker thread a stack sized for it.
pub const RECURSION_LIMIT: usize = 1 << 18;
/// Nesting allowed inside a speculative attempt (comparing arguments before
/// unfolding, a bounded reduction, evaluating literal operands), relative
/// to where it starts: a failed attempt only costs time, so it gives up
/// early rather than go as deep as the main computation may.
const PROBE_DEPTH: usize = 1 << 15;

fn reset<T: Default + Resettable>(table: &mut T) {
    if table.capacity() > RESET_CAPACITY {
        *table = T::default();
    } else {
        table.clear();
    }
}

trait Resettable {
    fn capacity(&self) -> usize;
    fn clear(&mut self);
}

impl<K, V> Resettable for HashMap<K, V> {
    fn capacity(&self) -> usize {
        HashMap::capacity(self)
    }
    fn clear(&mut self) {
        HashMap::clear(self);
    }
}

impl<T> Resettable for HashSet<T> {
    fn capacity(&self) -> usize {
        HashSet::capacity(self)
    }
    fn clear(&mut self) {
        HashSet::clear(self);
    }
}

pub(super) const FLAG_UNSAFE: u8 = 1 << 0;
pub(super) const FLAG_PARTIAL: u8 = 1 << 1;
pub(super) const FLAG_RECURSOR: u8 = 1 << 2;
pub(super) const FLAG_QUOTIENT: u8 = 1 << 3;
pub(super) const FLAG_NATIVE: u8 = 1 << 4;
pub(super) const FLAG_HAS_VALUE: u8 = 1 << 5;
pub(super) const FLAG_INDUCTIVE: u8 = 1 << 6;

/// Dense per-`Name` metadata shared read-only across all worker threads,
/// turning multiple `HashMap<Name, ...>` lookups into a single array load.
#[derive(Clone, Copy)]
pub(super) struct FastConst {
    pub height: u32,
    pub order: u32,
    pub ty: Option<ExprId>,
    pub value: Option<ExprId>,
    pub params: Params,
    pub flags: u8,
    pub native_op: Option<natural::NatOp>,
    /// If non-zero: `value` is a structure projection wrapper
    /// `λ p_0..p_{k-1} => Proj(S, _, #0)` with `proj_arg = k` (1-based).
    pub proj_arg: u8,
    /// If non-zero: `value` is a non-recursive >=2-branch eliminator wrapper
    /// scrutinizing argument `branch_arg - 1` (requires `argc >= branch_arity`).
    pub branch_arg: u8,
    pub branch_arity: u8,
}

const _: () = assert!(std::mem::size_of::<FastConst>() <= 32);

impl FastConst {
    const EMPTY: Self = Self {
        height: 0,
        order: u32::MAX,
        ty: None,
        value: None,
        params: Params::EMPTY,
        flags: 0,
        native_op: None,
        proj_arg: 0,
        branch_arg: 0,
        branch_arity: 0,
    };
}

/// Checks shared by all worker threads.
/// The `checked_closed` direct-mapped cache is sized to the arena (see
/// `SharedMeta::new`): a fixed maximum would fault in megabytes of
/// scattered slots even for tiny inputs, while the cap bounds its cost
/// on huge ones.
const SHARED_CHECKED_MIN_BITS: u32 = 12; // 4,096 slots × 8 B = 32 KiB
const SHARED_CHECKED_MAX_BITS: u32 = 19; // 524,288 slots × 8 B = 4 MiB shared across all workers.

pub(super) struct SharedMeta {
    /// Lock-free direct-mapped cache of closed, universe-parameter-free base
    /// `ExprId`s already verified well-typed: `(term_raw << 32) | valid_from`
    /// where `valid_from = max_const_order + 1` (0 = empty).
    pub checked_closed: Box<[std::sync::atomic::AtomicU64]>,
    /// Log2 of `checked_closed.len()`, chosen from the arena size at `Seed`.
    checked_bits: u32,
}

impl SharedMeta {
    fn new(arena_nodes: usize) -> Self {
        use std::sync::atomic::AtomicU64;
        const _: () = assert!(
            std::mem::size_of::<AtomicU64>() == std::mem::size_of::<u64>()
                && std::mem::align_of::<AtomicU64>() == std::mem::align_of::<u64>()
        );
        let checked_bits = arena_nodes
            .max(1)
            .next_power_of_two()
            .trailing_zeros()
            .clamp(SHARED_CHECKED_MIN_BITS, SHARED_CHECKED_MAX_BITS);
        // SAFETY: a zero-initialized `u64` slice has the representation and
        // alignment of an `AtomicU64` one; `vec![0; len]` uses OS `calloc`.
        let checked_closed = unsafe {
            let raw = Box::into_raw(vec![0u64; 1usize << checked_bits].into_boxed_slice())
                as *mut [AtomicU64];
            Box::from_raw(raw)
        };
        Self {
            checked_closed,
            checked_bits,
        }
    }

    #[inline]
    pub fn is_checked_closed(&self, term: ExprId, order_limit: Option<u32>) -> Option<u32> {
        let raw = term.raw();
        let idx = (u64::from(raw).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - self.checked_bits))
            as usize;
        let entry = self.checked_closed[idx].load(std::sync::atomic::Ordering::Relaxed);
        if (entry >> 32) as u32 != raw {
            return None;
        }
        let valid_from = entry as u32;
        if valid_from == 0 {
            return None;
        }
        order_limit
            .is_none_or(|limit| limit >= valid_from)
            .then_some(valid_from)
    }

    #[inline]
    pub fn mark_checked_closed(&self, term: ExprId, valid_from: u32) {
        if valid_from == 0 || valid_from == u32::MAX {
            return;
        }
        let raw = term.raw();
        let idx = (u64::from(raw).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - self.checked_bits))
            as usize;
        let prev = self.checked_closed[idx].load(std::sync::atomic::Ordering::Relaxed);
        if (prev >> 32) as u32 == raw && (prev as u32) <= valid_from {
            return;
        }
        let packed = (u64::from(raw) << 32) | u64::from(valid_from);
        self.checked_closed[idx].store(packed, std::sync::atomic::Ordering::Relaxed);
    }
}

/// What checker threads share: everything read before the deferred checks.
pub struct Seed {
    /// The hash-consed heap the workers share.
    heap: Arc<hc::SharedHeap>,
    arena: Arc<Arena>,
    tables: crate::arena::SharedTables,
    env: Arc<Environment>,
    fast_consts: Arc<[FastConst]>,
    shared_meta: Arc<SharedMeta>,
    heights: Arc<DenseHeightMap>,
    theorem_values: Arc<DenseExprMap>,
    structures: Arc<HashMap<Name, projection::Structure>>,
    ctor_structures: Arc<HashMap<Name, (Name, usize, usize)>>,
    recursors: Arc<HashMap<Name, recursor::Recursor>>,
    inductives: Arc<HashSet<Name>>,
    quotients: Arc<HashSet<Name>>,
    proof_fields: Arc<HashMap<Name, Vec<bool>>>,
    unsafe_constants: Arc<HashSet<Name>>,
    partial_constants: Arc<HashSet<Name>>,
    canonical_nat: bool,
    fuel_limit: Option<usize>,
    susz_ctx: Option<Arc<crate::reader::susz::SuszProofContext>>,
    ndjson_ctx: Option<Arc<crate::reader::ndjson_blocks::NdjsonProofContext>>,
}

impl Seed {
    /// See [`Arena::fill_base_metas`].
    pub(crate) fn fill_arena_metas(&self, slice: usize, slices: usize) {
        self.arena.fill_base_metas(slice, slices);
    }
}

/// Results about closed terms kept across the declarations of a session.
/// They hold for any declaration checked later: the environment only grows,
/// and a worker checks its declarations in increasing order.
#[derive(Default)]
struct SessionCaches {
    /// Weak head normal forms, by `delta + 2 * core` as in `normal_forms`.
    normal_forms: [HashMap<ExprId, ExprId>; 4],
    defeq: HashMap<(ExprId, ExprId, bool), bool>,
    /// Types inferred without checking.
    types: HashMap<ExprId, ExprId>,
    /// Checked types, by the universe parameters they were checked under.
    checked: HashMap<(ExprId, u32), ExprId>,
}

/// The allocations of a kernel's hash-consed checker, without contents.
pub(crate) struct HcStorage(hc::Hc);

/// A theorem proof kept out of the shared arena and decoded when checked.
#[derive(Clone, Copy)]
pub(crate) enum LazyBlock {
    Susz(susz::read::BlockRef),
    Ndjson(crate::reader::ndjson_blocks::NdjsonBlock),
}

/// Payload of a deferred declaration check.
pub(crate) enum TaskKind {
    Constant {
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        lazy: Option<LazyBlock>,
        theorem: bool,
        allow_unsafe: bool,
        allow_partial: bool,
    },
    SimpleInductive(Box<inductive::SimpleInductive>),
}

/// A deferred check of a declaration.
pub struct Task {
    pub(crate) name: Name,
    pub(crate) order: u32,
    pub line: usize,
    pub(crate) kind: TaskKind,
}

impl Task {
    /// Prefix covering up to the first two encoded namespace components
    /// (`s<len>:<part>` / `n<num>:`) for namespace-locality task grouping.
    pub(crate) fn namespace_key(&self) -> &'static str {
        let s = self.name.as_str();
        let bytes = s.as_bytes();
        let mut i = 0usize;
        let mut comps = 0usize;
        while i < bytes.len() && comps < 2 {
            match bytes[i] {
                b's' => {
                    i += 1;
                    let mut len = 0usize;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        len = len * 10 + usize::from(bytes[i] - b'0');
                        i += 1;
                    }
                    if i < bytes.len() && bytes[i] == b':' {
                        i += 1;
                    }
                    i = (i + len).min(bytes.len());
                    comps += 1;
                }
                b'n' => {
                    i += 1;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        i += 1;
                    }
                    if i < bytes.len() && bytes[i] == b':' {
                        i += 1;
                    }
                    comps += 1;
                }
                _ => break,
            }
        }
        &s[..i]
    }
}

#[derive(Default)]
pub struct Kernel {
    unsafe_constants: Arc<HashSet<Name>>,
    partial_constants: Arc<HashSet<Name>>,
    allow_unsafe: bool,
    allow_partial: bool,
    arena: Arena,
    env: Arc<Environment>,
    fast_consts: Option<Arc<[FastConst]>>,
    shared_meta: Option<Arc<SharedMeta>>,
    local_fast: Vec<FastConst>,
    params: HashSet<Name>,
    fuel: usize,
    erase_decidable: bool,
    erased_whnf_cache: HashMap<ExprId, ExprId>,
    erased_cheap_cache: HashMap<ExprId, ExprId>,
    canonical_nat: bool,
    native_cache: HashMap<ExprId, ExprId>,
    fuel_limit: Option<usize>,
    locals: Vec<(ExprId, Option<ExprId>)>,
    /// Whether every local in a term is `let`-bound to a value whose locals
    /// are too (see `locals_let_bound`).
    let_bound_cache: HashMap<ExprId, bool>,
    failed_probes: HashSet<ExprId>,
    heights: Arc<DenseHeightMap>,
    cheap_whnf_cache: HashMap<ExprId, ExprId>,
    defeq_cache: HashMap<(ExprId, ExprId, u32, bool), bool>,
    /// Pairs whose argument-wise comparison already failed (Lean's
    /// `failed_before`): congruence is only a shortcut, so it is skipped.
    congruence_failures: crate::hash::HashSet<(ExprId, ExprId, u32, bool)>,
    /// Comparisons that ran out of fuel, with the fuel they had: with no
    /// more fuel than that they would run out again, so they fail at once.
    exhausted_defeq: HashMap<(ExprId, ExprId, u32, bool), usize>,
    whnf_cache: HashMap<ExprId, ExprId>,
    instantiate_cache: HashMap<(ExprId, ExprId), ExprId>,
    lift_cache: HashMap<(ExprId, usize, usize), ExprId>,
    level_cache: HashMap<(ExprId, crate::arena::level::Levels, Vec<Name>), ExprId>,
    materialize_cache: HashMap<(ExprId, u64), ExprId>,
    scoped_infer_cache: HashMap<(ExprId, u64), ExprId>,
    /// `loose_mask` results.
    loose_mask_cache: HashMap<ExprId, u64>,
    infer_cache: HashMap<(ExprId, u32), ExprId>,
    /// Binder contexts interned for cache keys; 0 is the empty context.
    contexts: HashMap<Vec<ExprId>, u32>,
    eval_kinds: HashMap<Name, eval::Kind>,
    eval_steps: u64,
    diag_repeats: diagnostics::Repeats,
    diag_ticks: u32,
    diag_limit_reported: bool,
    /// The recursion limit inside the current speculative attempt, or 0.
    probe_depth_limit: usize,
    /// Where this session's nodes start.
    session_start: usize,
    /// Whether this kernel checks a sequence of deferred declarations in a
    /// session: results about closed terms (no bound variables or locals)
    /// are kept from one declaration to the next (`session_caches`), and
    /// temporary nodes until the session grows too large.
    session: bool,
    session_caches: SessionCaches,
    /// The current declaration's universe parameters, as an index into
    /// `param_lists` (checked types depend on them).
    params_id: u32,
    param_lists: HashMap<Vec<Name>, u32>,
    /// The attempt before that, on hash-consed values (`hc`).
    hc: hc::Hc,
    /// A heap of this worker's own for checks that name its own
    /// expressions, while `hc` is shared with other workers.
    hc_own: Option<hc::Hc>,
    /// [`Self::hc_high`] of `hc_own`.
    own_high: usize,
    /// Persistent per-worker compiled IR & reusable buffers for `fast_eval`.
    fast_eval: Option<Box<fast_eval::FastEvalState>>,
    /// The arena length while the hash-consed checker last ran: its values
    /// refer to no node at or above it, so a truncation to here or above
    /// leaves the heap valid.
    hc_high: usize,
    /// Whether types are inferred without checking (`infer_type`), with
    /// their own caches.
    infer_only: bool,
    infer_only_cache: HashMap<(ExprId, u32), ExprId>,
    scoped_infer_only_cache: HashMap<(ExprId, u64), ExprId>,
    /// Whether declarations from the input are registered and their checks
    /// deferred to `tasks`.
    defer: bool,
    tasks: Vec<Task>,
    /// Unfoldable definitions registered via `add_deferred_def` whose
    /// `proj_arg`/`branch_arg` hints are computed in declaration order in `seed()`.
    deferred_fast_defs: Vec<Name>,
    /// The input line of the record being read, for deferred tasks.
    line: usize,
    next_order: u32,
    /// While checking a deferred declaration, its order: later constants
    /// are not visible.
    order_limit: Option<u32>,
    /// A lower recursion limit, for threads with smaller stacks.
    recursion_limit: Option<usize>,
    core_whnf_cache: HashMap<ExprId, ExprId>,
    /// Proofs of theorems. The kernel does not unfold them, but the evaluator
    /// may, as computations by well-founded recursion reduce through proofs.
    theorem_values: Arc<DenseExprMap>,
    /// Lazily decoded Susz proof blocks cached for the current session / decl.
    local_theorem_values: HashMap<Name, ExprId>,
    /// Shared Susz proof-block context for parallel lazy decoding on workers.
    susz_ctx: Option<Arc<crate::reader::susz::SuszProofContext>>,
    /// Shared NDJSON proof-block context for parallel lazy decoding on workers.
    ndjson_ctx: Option<Arc<crate::reader::ndjson_blocks::NdjsonProofContext>>,
    level_param_terms: HashMap<ExprId, bool>,
    fixed_levels: HashMap<(Name, usize), bool>,
    /// The evaluator's own budget for a declaration. Evaluations are cached,
    /// so they are not cut short by the small budgets of kernel probes.
    eval_fuel: usize,
    /// Evaluated `Decidable.decide` applications in the current declaration.
    decisions: HashMap<ExprId, Option<ExprId>>,
    /// Pairs of closed terms (smaller id first) that the fast evaluator has
    /// shown to reduce to different data in the current declaration. Kept
    /// from the NbE attempt into the kernel's fallback of the same
    /// declaration, so that a refutation found by either is not computed
    /// again; cleared when the next declaration starts.
    refuted_closed: HashSet<(ExprId, ExprId)>,
    /// For each constructor, which fields are proofs (their type is a `Prop`).
    proof_fields: Arc<HashMap<Name, Vec<bool>>>,
    /// Lazily computed per-worker `proof_fields` for deferred simple inductives.
    local_proof_fields: HashMap<Name, Vec<bool>>,
    /// Reusable scratch buffers for `mentions` DAG traversals (avoids per-field allocs).
    mentions_stack: Vec<ExprId>,
    mentions_seen: HashSet<ExprId>,
    /// Set while a closed native operation evaluates its operands.
    evaluating_operands: bool,
    eval_constructors: HashMap<Name, Option<(usize, usize, bool)>>,
    eval_constructor_names: (usize, HashSet<Name>),
    quotients: Arc<HashSet<Name>>,
    /// Minimum arena watermark that must not be truncated (e.g. `k_indices`).
    pinned_nodes: usize,
    structures: Arc<HashMap<Name, projection::Structure>>,
    ctor_structures: Arc<HashMap<Name, (Name, usize, usize)>>,
    recursors: Arc<HashMap<Name, recursor::Recursor>>,
    inductives: Arc<HashSet<Name>>,
}

impl Kernel {
    pub fn add(&mut self, decl: Declaration) -> Result<()> {
        let (name, params, ty, value, unfold, theorem) = match decl {
            Declaration::Axiom { name, params, ty } => (name, params, ty, None, false, false),
            Declaration::Definition {
                name,
                params,
                ty,
                value,
            } => (name, params, ty, Some(value), true, false),
            Declaration::Opaque {
                name,
                params,
                ty,
                value,
            } => (name, params, ty, Some(value), false, false),
            Declaration::Theorem {
                name,
                params,
                ty,
                value,
            } => (name, params, ty, Some(value), false, true),
        };
        let ty = self.arena.lower(ty);
        let value = value.map(|expr| self.arena.lower(expr));
        self.add_lowered(name, params, ty, value, unfold, theorem)
    }

    fn open_local(&mut self, ty: ExprId, value: Option<ExprId>) -> ExprId {
        let id = self.locals.len();
        self.locals.push((ty, value));
        self.intern(Node::Local(id))
    }

    pub(crate) fn set_height(&mut self, name: Name, height: u64) {
        if height == 0 {
            return;
        }
        let h = height.min(u64::from(u32::MAX)) as u32;
        Arc::make_mut(&mut self.heights).insert(name, h);
        if let Some(slot) = self.local_fast.get_mut(name.raw() as usize)
            && slot.ty.is_some()
        {
            slot.height = h;
        } else {
            self.sync_fast_const(name);
        }
    }

    /// Append a node directly into the worker's overlay arena without
    /// hash-consing (used for already-deduplicated Susz proof blocks).
    #[inline]
    pub(crate) fn push_unindexed_expr(&mut self, node: Node) -> ExprId {
        self.arena.push_unindexed(node)
    }

    /// See [`Arena::push_unshared`].
    pub(crate) fn push_unshared_expr(&mut self, node: Node) -> ExprId {
        self.arena.push_unshared(node)
    }

    pub(crate) fn intern(&mut self, node: Node) -> ExprId {
        self.arena.intern(node)
    }

    pub(crate) fn prepare_unindexed_batch(
        &mut self,
        add: usize,
    ) -> (usize, crate::arena::interner::ArenaNodeWriter) {
        self.arena.prepare_unindexed_batch(add)
    }

    pub(crate) unsafe fn commit_unindexed_batch(&mut self, add: usize) {
        unsafe {
            self.arena.commit_unindexed_batch(add);
        }
    }

    pub(crate) fn patch_unindexed_writer(&mut self) -> crate::arena::interner::ArenaNodeWriter {
        self.arena.patch_unindexed_writer()
    }

    pub(crate) fn arena(&self) -> &Arena {
        &self.arena
    }

    pub(crate) fn reserve_local_fast(&mut self, max_name_id: usize) {
        if max_name_id > self.local_fast.len() {
            if self.local_fast.is_empty() {
                self.local_fast = vec![FastConst::EMPTY; max_name_id];
            } else {
                self.local_fast.resize(max_name_id, FastConst::EMPTY);
            }
        }
        Arc::make_mut(&mut self.env).ensure_len(max_name_id);
        Arc::make_mut(&mut self.theorem_values).ensure_len(max_name_id);
    }

    #[inline(always)]
    pub(crate) fn prefetch_expr(&self, id: ExprId) {
        self.arena.prefetch_id(id);
    }

    pub(crate) fn add_lowered(
        &mut self,
        name: Name,
        params: impl Into<Params>,
        ty: ExprId,
        value: Option<ExprId>,
        unfold: bool,
        theorem: bool,
    ) -> Result<()> {
        let params = params.into();
        self.check_new_name(name, &params)?;
        if skip_checks() {
            self.params = params.iter().cloned().collect();
            self.refuel();
        } else {
            #[cfg(feature = "attribution")]
            let span = crate::attribution::begin(self.line, name.as_str(),
                if theorem { "thm" } else if unfold { "def" } else if value.is_some() { "opaque" }
                else { "axiom" }, "inline", self);
            let result = self.check_constant(name, &params, ty, value, theorem);
            #[cfg(feature = "attribution")]
            if let Some(span) = span {
                span.finish(if result.is_ok() { "ok" } else { "error" }, self.checkpoint(), || self.profile_tables());
            }
            result?;
        }
        self.register(name, params, ty, value, unfold, theorem);
        Ok(())
    }

    /// Add a definition, theorem, axiom or opaque from the input: checked now,
    /// or, when checks are deferred (`defer`), registered now and checked
    /// later, possibly in parallel (`check_task`).
    /// Deferred fast-path registration of a theorem with pre-sized dense tables.
    #[inline]
    pub(crate) fn add_deferred_thm(
        &mut self,
        name: Name,
        params: Params,
        ty: ExprId,
        val: ExprId,
    ) -> Result<()> {
        debug_assert!(self.defer);
        let idx = name.raw() as usize;
        if self.env.contains_key(&name) {
            return Err(Error::kinded(
                ErrKind::DuplicateDeclaration,
                format!("duplicate declaration {}", name.as_str()),
            ));
        }
        if params.len() >= 2 {
            self.check_dup_params(&params)?;
        }
        let order = self.next_order;
        self.next_order += 1;
        Arc::make_mut(&mut self.theorem_values).insert(name, val);
        Arc::make_mut(&mut self.env).insert(
            name,
            Constant {
                params,
                ty,
                value: None,
                order,
            },
        );
        if idx >= self.local_fast.len() {
            self.local_fast.resize(idx + 1, FastConst::EMPTY);
        }
        self.local_fast[idx] = FastConst {
            height: 0,
            ty: Some(ty),
            value: None,
            order,
            params,
            flags: 0,
            native_op: None,
            proj_arg: 0,
            branch_arg: 0,
            branch_arity: 0,
        };
        self.tasks.push(Task {
            name,
            order,
            line: self.line,
            kind: TaskKind::Constant {
                params,
                ty,
                value: Some(val),
                lazy: None,
                theorem: true,
                allow_unsafe: false,
                allow_partial: false,
            },
        });
        Ok(())
    }

    fn check_dup_params(&self, params: &[Name]) -> Result<()> {
        if params.len() <= 16 {
            for i in 0..params.len() {
                if params[i + 1..].contains(&params[i]) {
                    return Err(Error::kinded(
                        ErrKind::DuplicateUniverseParameter,
                        "duplicate universe parameter",
                    ));
                }
            }
        } else if params.iter().collect::<HashSet<_>>().len() != params.len() {
            return Err(Error::kinded(
                ErrKind::DuplicateUniverseParameter,
                "duplicate universe parameter",
            ));
        }
        Ok(())
    }

    /// Deferred fast-path registration of a safe/unsafe/partial definition with
    /// known unfold `height`. Defers the `proj_arg`/`branch_arg` body scan to
    /// [`Self::seed`] so loading 200K+ defs avoids random arena DRAM reads.
    /// `check_native` is only true for names starting with `"s3:Nat"`.
    pub(crate) fn add_deferred_def(
        &mut self,
        name: Name,
        params: Params,
        ty: ExprId,
        val: ExprId,
        safety: u8,
        height: u64,
        check_native: bool,
    ) -> Result<()> {
        debug_assert!(self.defer);
        self.check_new_name(name, &params)?;
        let (unfold, allow_unsafe, allow_partial) = match safety {
            0 => (true, false, false),
            1 => (false, true, true),
            2 => (false, false, true),
            _ => return Err(Error::new("invalid declaration safety".to_string())),
        };
        if allow_unsafe {
            Arc::make_mut(&mut self.unsafe_constants).insert(name);
        } else if allow_partial {
            Arc::make_mut(&mut self.partial_constants).insert(name);
        }
        let height = height.min(u64::from(u32::MAX)) as u32;
        if height != 0 {
            Arc::make_mut(&mut self.heights).insert(name, height);
        }
        let order = self.next_order;
        self.next_order += 1;
        let const_val = unfold.then_some(val);
        Arc::make_mut(&mut self.env).insert(
            name,
            Constant {
                params,
                ty,
                value: const_val,
                order,
            },
        );
        let mut flags = 0u8;
        if allow_unsafe {
            flags |= FLAG_UNSAFE;
        }
        if allow_partial {
            flags |= FLAG_PARTIAL;
        }
        if const_val.is_some() {
            flags |= FLAG_HAS_VALUE;
        }
        let native_op = if check_native {
            self.native_operation(&name)
        } else {
            None
        };
        if native_op.is_some() {
            flags |= FLAG_NATIVE;
        }
        let idx = name.raw() as usize;
        if idx >= self.local_fast.len() {
            self.local_fast.resize(idx + 1, FastConst::EMPTY);
        }
        self.local_fast[idx] = FastConst {
            height,
            ty: Some(ty),
            value: const_val,
            order,
            params,
            flags,
            native_op,
            proj_arg: 0,
            branch_arg: 0,
            branch_arity: 0,
        };
        if unfold {
            self.deferred_fast_defs.push(name);
        }
        self.tasks.push(Task {
            name,
            order,
            line: self.line,
            kind: TaskKind::Constant {
                params,
                ty,
                value: Some(val),
                lazy: None,
                theorem: false,
                allow_unsafe,
                allow_partial,
            },
        });
        Ok(())
    }

    /// Recompute `proj_arg`/`branch_arg` hints on `local_fast` entries whose
    /// body scan was deferred during parallel loading (in declaration order so
    /// multi-hop `branch_arg`/`proj_arg` propagation stays exact).
    fn finalize_fast_const_hints(&mut self) {
        if self.deferred_fast_defs.is_empty() {
            return;
        }
        let defs = std::mem::take(&mut self.deferred_fast_defs);
        for name in defs {
            self.sync_fast_const(name);
        }
    }

    pub(crate) fn add_declaration(
        &mut self,
        name: Name,
        params: impl Into<Params>,
        ty: ExprId,
        value: Option<ExprId>,
        unfold: bool,
        theorem: bool,
    ) -> Result<()> {
        let params = params.into();
        if !self.defer {
            return self.add_lowered(name, params, ty, value, unfold, theorem);
        }
        self.check_new_name(name, &params)?;
        let order = self.register(name, params, ty, value, unfold, theorem);
        self.tasks.push(Task {
            name,
            order,
            line: self.line,
            kind: TaskKind::Constant {
                params,
                ty,
                value,
                lazy: None,
                theorem,
                allow_unsafe: false,
                allow_partial: false,
            },
        });
        Ok(())
    }

    /// Defer a Susz theorem whose proof lives in a PROOFS block (decoded
    /// lazily on worker threads into their overlay arenas).
    pub(crate) fn add_susz_thm_block(
        &mut self,
        name: Name,
        params: impl Into<Params>,
        ty: ExprId,
        block: susz::read::BlockRef,
    ) -> Result<()> {
        self.add_lazy_thm_block(name, params, ty, LazyBlock::Susz(block))
    }

    /// Defer a theorem whose proof is decoded from `block` only when checked.
    pub(crate) fn add_lazy_thm_block(
        &mut self,
        name: Name,
        params: impl Into<Params>,
        ty: ExprId,
        block: LazyBlock,
    ) -> Result<()> {
        let params = params.into();
        debug_assert!(self.defer);
        self.check_new_name(name, &params)?;
        let order = self.register(name, params, ty, None, false, true);
        self.tasks.push(Task {
            name,
            order,
            line: self.line,
            kind: TaskKind::Constant {
                params,
                ty,
                value: None,
                lazy: Some(block),
                theorem: true,
                allow_unsafe: false,
                allow_partial: false,
            },
        });
        Ok(())
    }

    pub(crate) fn set_susz_context(&mut self, ctx: Arc<crate::reader::susz::SuszProofContext>) {
        self.susz_ctx = Some(ctx);
    }

    pub(crate) fn set_ndjson_context(
        &mut self,
        ctx: Arc<crate::reader::ndjson_blocks::NdjsonProofContext>,
    ) {
        self.ndjson_ctx = Some(ctx);
    }

    /// Decode a lazily loaded proof block into this kernel's arena.
    fn decode_lazy(&mut self, block: LazyBlock) -> Result<ExprId> {
        match block {
            LazyBlock::Susz(block) => {
                let ctx = self
                    .susz_ctx
                    .clone()
                    .expect("susz context required for proof block");
                ctx.decode_block(block, self)
            }
            LazyBlock::Ndjson(block) => {
                let ctx = self
                    .ndjson_ctx
                    .clone()
                    .expect("ndjson context required for proof block");
                ctx.decode_block(block, self)
            }
        }
    }

    /// Resolve a theorem's proof term, lazily decoding its Susz proof block
    /// into the worker's overlay arena if needed.
    pub(super) fn resolve_theorem_value(&mut self, name: &Name) -> Result<Option<ExprId>> {
        if let Some(&v) = self.theorem_values.get(name) {
            return Ok(Some(v));
        }
        if let Some(&v) = self.local_theorem_values.get(name) {
            return Ok(Some(v));
        }
        if let Some(ctx) = self.susz_ctx.clone()
            && let Some(block) = ctx.block_for(name)
        {
            let v = ctx.decode_block(block, self)?;
            self.local_theorem_values.insert(*name, v);
            return Ok(Some(v));
        }
        if let Some(ctx) = self.ndjson_ctx.clone()
            && let Some(block) = ctx.block_for(name)
        {
            let v = ctx.decode_block(block, self)?;
            self.local_theorem_values.insert(*name, v);
            return Ok(Some(v));
        }
        Ok(None)
    }

    fn check_new_name(&self, name: Name, params: &[Name]) -> Result<()> {
        if self.env.contains_key(&name) {
            return Err(Error::kinded(
                ErrKind::DuplicateDeclaration,
                format!("duplicate declaration {}", name.as_str()),
            ));
        }
        if params.len() <= 16 {
            for i in 0..params.len() {
                if params[i + 1..].contains(&params[i]) {
                    return Err(Error::kinded(
                        ErrKind::DuplicateUniverseParameter,
                        "duplicate universe parameter",
                    ));
                }
            }
        } else if params.iter().collect::<HashSet<_>>().len() != params.len() {
            return Err(Error::kinded(
                ErrKind::DuplicateUniverseParameter,
                "duplicate universe parameter",
            ));
        }
        Ok(())
    }

    fn register(
        &mut self,
        name: Name,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        unfold: bool,
        theorem: bool,
    ) -> u32 {
        let _environment = crate::diag::enter(crate::diag::Phase::Environment, ty.raw(), 0);
        if theorem && let Some(value) = value {
            Arc::make_mut(&mut self.theorem_values).insert(name, value);
        }
        let order = self.next_order;
        self.next_order += 1;
        let const_val = value.filter(|_| unfold);
        Arc::make_mut(&mut self.env).insert(
            name,
            Constant {
                params,
                ty,
                value: const_val,
                order,
            },
        );
        if theorem {
            // Fresh theorems are never unfoldable, unsafe, partial, recursors,
            // inductives, quotients, or native ops.
            let idx = name.raw() as usize;
            if idx >= self.local_fast.len() {
                self.local_fast.resize(idx + 1, FastConst::EMPTY);
            }
            self.local_fast[idx] = FastConst {
                height: 0,
                ty: Some(ty),
                value: None,
                order,
                params,
                flags: 0,
                native_op: None,
                proj_arg: 0,
                branch_arg: 0,
                branch_arity: 0,
            };
        } else {
            self.sync_fast_const(name);
        }
        order
    }

    fn refuel(&mut self) {
        self.fuel = *self.fuel_limit.get_or_insert_with(|| {
            std::env::var("AITP_FUEL")
                .ok()
                .and_then(|value| value.parse().ok())
                .filter(|value| *value > 0)
                .unwrap_or(1_000_000_000)
        });
    }

    /// Check a declaration's type and value.
    fn check_constant(
        &mut self,
        name: Name,
        params: &[Name],
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> Result<()> {
        #[cfg(feature = "profile")]
        let decl_start = crate::profiler::is_enabled().then(std::time::Instant::now);
        crate::profile_span!("check_decl");
        self.params.clear();
        self.params.extend(params.iter().copied());
        self.refuel();
        reset(&mut self.refuted_closed);
        if !self.allow_unsafe && !self.allow_partial {
            // The hash-consed checker alone decides safe declarations.
            let accepted = self.hc_check(name, params, ty, value, theorem);
            #[cfg(feature = "profile")]
            if let Some(start) = decl_start {
                crate::profiler::record_decl_ns(start.elapsed().as_nanos() as u64);
            }
            return if accepted {
                Ok(())
            } else {
                Err(Error::kinded(
                    ErrKind::TypeMismatch,
                    format!("type mismatch in {}", name.as_str()),
                ))
            };
        }
        // Unsafe and partial declarations: the substitution kernel.
        #[cfg(feature = "attribution")]
        crate::attribution::update(|s| s.path = "fallback");
        if self.session {
            let mut sorted = params.to_vec();
            sorted.sort_unstable_by_key(|name| name.as_str());
            let next = u32::try_from(self.param_lists.len()).expect("parameter list limit");
            self.params_id = *self.param_lists.entry(sorted).or_insert(next);
        }
        self.clear_working_state();
        self.eval_fuel = self.fuel;
        let result = (|| {
            let sort = self.sort_of(ty, &mut Vec::new(), 0)?;
            if theorem && !self.level_eq(sort, crate::arena::level::Univ::ZERO)? {
                return Err(Error::kinded(
                    ErrKind::TheoremNotProp,
                    "theorem type must be a proposition",
                ));
            }
            if let Some(value) = value {
                let _frame = crate::diag::enter(crate::diag::Phase::Check, value.raw(), ty.raw());
                let mut ctx = Vec::new();
                let inferred = self.infer(value, &mut ctx, 0)?;
                if !self.defeq(inferred, ty, &mut ctx, 0, true)? {
                    return Err(Error::kinded(
                        ErrKind::TypeMismatch,
                        format!("type mismatch in {}", name.as_str()),
                    ));
                }
            }
            Ok(())
        })();
        #[cfg(feature = "profile")]
        if let Some(start) = decl_start {
            crate::profiler::record_decl_ns(start.elapsed().as_nanos() as u64);
        }
        result
    }

    /// A constant visible to the declaration being checked: when declarations
    /// are checked out of order, only those declared before it.
    pub(super) fn visible_constant(&self, name: &Name) -> Option<&Constant> {
        self.env
            .get(name)
            .filter(|constant| self.order_limit.is_none_or(|limit| constant.order < limit))
    }

    /// Update the dense `local_fast` entry for `name` to match current metadata.
    pub(super) fn sync_fast_const(&mut self, name: Name) {
        let idx = name.raw() as usize;
        let Some(constant) = self.env.get(&name) else {
            if let Some(slot) = self.local_fast.get_mut(idx) {
                *slot = FastConst::EMPTY;
            }
            return;
        };
        let mut flags = 0u8;
        if !self.unsafe_constants.is_empty() && self.unsafe_constants.contains(&name) {
            flags |= FLAG_UNSAFE;
        }
        if !self.partial_constants.is_empty() && self.partial_constants.contains(&name) {
            flags |= FLAG_PARTIAL;
        }
        if !self.recursors.is_empty() && self.recursors.contains_key(&name) {
            flags |= FLAG_RECURSOR;
        }
        if !self.inductives.is_empty() && self.inductives.contains(&name) {
            flags |= FLAG_INDUCTIVE;
        }
        if !self.quotients.is_empty() && self.quotients.contains(&name) {
            flags |= FLAG_QUOTIENT;
        }
        let native_op = self.native_operation(&name);
        if native_op.is_some() {
            flags |= FLAG_NATIVE;
        }
        let mut proj_arg = 0u8;
        let mut branch_arg = 0u8;
        let mut branch_arity = 0u8;
        if let Some(val) = constant.value {
            flags |= FLAG_HAS_VALUE;
            let mut body = val;
            let mut lam_count = 0usize;
            while let Node::Lam(_, inner) = self.arena.get(body) {
                body = inner;
                lam_count += 1;
            }
            if lam_count > 0 && lam_count <= 255 {
                match self.arena.get(body) {
                    Node::Proj(struct_name, _, inner)
                        if self.arena.get(inner) == Node::Bvar(0) =>
                    {
                        if self.structures.contains_key(&struct_name) {
                            proj_arg = lam_count as u8;
                        }
                    }
                    Node::App(..) => {
                        let mut cur = body;
                        let mut matched_bvar = None;
                        for hop in 0..4 {
                            let mut args_rev = [cur; 16];
                            let mut argc = 0usize;
                            let mut head = cur;
                            while let Node::App(fun, arg) = self.arena.get(head) {
                                if argc < args_rev.len() {
                                    args_rev[argc] = arg;
                                }
                                argc += 1;
                                head = fun;
                            }
                            if argc > args_rev.len() {
                                break;
                            }
                            let Node::Const(head_name, _) = self.arena.get(head) else {
                                break;
                            };
                            let scrut_idx = if let Some(rec) = self.recursors.get(&head_name)
                                && !rec.is_recursive
                                && rec.rules.len() >= 2
                            {
                                let major_at = rec.num_params
                                    + rec.num_motives
                                    + rec.num_minors
                                    + rec.num_indices;
                                (argc > major_at).then_some(major_at)
                            } else if let Some(hfc) = self.local_fast.get(head_name.raw() as usize)
                                && hfc.branch_arg != 0
                                && argc >= hfc.branch_arity as usize
                            {
                                Some((hfc.branch_arg - 1) as usize)
                            } else if hop > 0
                                && let Some(hfc) = self.local_fast.get(head_name.raw() as usize)
                                && hfc.proj_arg != 0
                                && argc >= hfc.proj_arg as usize
                            {
                                Some((hfc.proj_arg - 1) as usize)
                            } else {
                                None
                            };
                            let Some(si) = scrut_idx else {
                                break;
                            };
                            cur = args_rev[argc - 1 - si];
                            if let Node::Bvar(b) = self.arena.get(cur)
                                && b < lam_count
                            {
                                matched_bvar = Some(b);
                                break;
                            }
                        }
                        if let Some(b) = matched_bvar {
                            branch_arg = (lam_count - b) as u8;
                            branch_arity = lam_count as u8;
                        }
                    }
                    _ => {}
                }
            }
        }
        if idx >= self.local_fast.len() {
            self.local_fast.resize(idx + 1, FastConst::EMPTY);
        }
        self.local_fast[idx] = FastConst {
            height: self.heights.get(&name).unwrap_or(0),
            ty: Some(constant.ty),
            value: constant.value,
            order: constant.order,
            params: constant.params,
            flags,
            native_op,
            proj_arg,
            branch_arg,
            branch_arity,
        };
    }

    /// O(1) array lookup of constant metadata (works both single-threaded via
    /// `local_fast` and on parallel worker threads via `fast_consts`).
    #[inline]
    pub(super) fn fast_const(&self, name: Name) -> Option<&FastConst> {
        let table = self.fast_consts.as_deref().unwrap_or(&self.local_fast);
        let entry = table.get(name.raw() as usize)?;
        if entry.ty.is_some() && self.order_limit.is_none_or(|limit| entry.order < limit) {
            Some(entry)
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn is_inductive(&self, name: Name) -> bool {
        if let Some(fc) = self.fast_const(name) {
            (fc.flags & FLAG_INDUCTIVE) != 0 && (fc.flags & FLAG_HAS_VALUE) == 0
        } else {
            false
        }
    }

    pub(crate) fn add_untrusted(
        &mut self,
        name: Name,
        params: impl Into<Params>,
        ty: ExprId,
        value: Option<ExprId>,
        unsafe_definition: bool,
    ) -> Result<()> {
        let params = params.into();
        if self.defer {
            self.check_new_name(name, &params)?;
            let order = self.register(name, params, ty, None, false, false);
            if unsafe_definition {
                Arc::make_mut(&mut self.unsafe_constants).insert(name);
            } else {
                Arc::make_mut(&mut self.partial_constants).insert(name);
            }
            self.sync_fast_const(name);
            self.tasks.push(Task {
                name,
                order,
                line: self.line,
                kind: TaskKind::Constant {
                    params,
                    ty,
                    value,
                    lazy: None,
                    theorem: false,
                    allow_unsafe: unsafe_definition,
                    allow_partial: true,
                },
            });
            return Ok(());
        }
        self.allow_unsafe = unsafe_definition;
        self.allow_partial = true;
        #[cfg(feature = "attribution")]
        let span = crate::attribution::begin(self.line, name.as_str(),
            if unsafe_definition { "unsafe" } else { "partial" }, "fallback", self);
        let result = self.check_untrusted(&name, params, ty, value);
        #[cfg(feature = "attribution")]
        if let Some(span) = span {
            span.finish(if result.is_ok() { "ok" } else { "error" }, self.checkpoint(), || self.profile_tables());
        }
        self.allow_unsafe = false;
        self.allow_partial = false;
        result?;
        if unsafe_definition {
            Arc::make_mut(&mut self.unsafe_constants).insert(name);
        } else {
            Arc::make_mut(&mut self.partial_constants).insert(name);
        }
        self.sync_fast_const(name);
        Ok(())
    }

    /// Ensure `proof_fields` is available for constructor `ctor` (computing it
    /// lazily on demand when the inductive was deferred during loading).
    /// NOTE: Must NEVER touch `self.nbe`, because `fast_eval` calls this from
    /// inside an active `nbe_check` with live `VPtr` handles on the stack.
    pub(super) fn ensure_proof_fields(&mut self, ctor: Name) -> Option<&[bool]> {
        if self.proof_fields.contains_key(&ctor) {
            return self.proof_fields.get(&ctor).map(Vec::as_slice);
        }
        if !self.local_proof_fields.contains_key(&ctor) {
            let (params_n, fields_n, _) = self.constructor_info(&ctor)?;
            let constant = self.visible_constant(&ctor)?.clone();
            let (domains, _) = self.telescope(constant.ty, params_n + fields_n).ok()?;
            let parameters = &domains[..params_n];
            let fields = &domains[params_n..];
            let saved_params = std::mem::take(&mut self.params);
            let saved_session = self.session;
            self.session = false;
            self.params.extend(constant.params.iter().copied());
            let mut flags = Vec::with_capacity(fields_n);
            let mut ctx = parameters.to_vec();
            for &field in fields {
                let is_proof = self
                    .sort_of_type(field, &mut ctx, 0)
                    .ok()
                    .and_then(|s| self.level_eq(s, crate::arena::level::Univ::ZERO).ok())
                    .unwrap_or(false);
                flags.push(is_proof);
                ctx.push(field);
            }
            self.session = saved_session;
            self.params = saved_params;
            self.local_proof_fields.insert(ctor, flags);
        }
        self.local_proof_fields.get(&ctor).map(Vec::as_slice)
    }

    fn check_untrusted(
        &mut self,
        name: &Name,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
    ) -> Result<()> {
        self.add_lowered(*name, params, ty, None, false, false)?;
        if let Some(value) = value {
            let result = (|| {
                let mut ctx = Vec::new();
                let inferred = self.infer(value, &mut ctx, 0)?;
                if self.defeq(inferred, ty, &mut ctx, 0, true)? {
                    Ok(())
                } else {
                    Err(Error::kinded(
                        ErrKind::TypeMismatch,
                        format!("type mismatch in {}", name.as_str()),
                    ))
                }
            })();
            if result.is_err() {
                Arc::make_mut(&mut self.env).remove(name);
                self.sync_fast_const(*name);
            }
            result?;
        }
        Ok(())
    }

    pub(crate) fn checkpoint(&self) -> usize {
        self.arena.checkpoint()
    }

    /// Defer the checks of declarations read from now on (`add_declaration`).
    pub fn defer_checks(&mut self) {
        self.defer = true;
    }

    pub fn set_line(&mut self, line: usize) {
        self.line = line;
    }

    pub fn take_tasks(&mut self) -> Vec<Task> {
        std::mem::take(&mut self.tasks)
    }

    /// Prepare for loading about `nodes` expression nodes.
    pub fn reserve_nodes(&mut self, nodes: usize) {
        self.arena.reserve(nodes);
    }

    /// Pre-size declaration maps/vectors to avoid repeated rehashing during load.
    pub fn reserve_decls(&mut self, decls: usize) {
        Arc::make_mut(&mut self.env).reserve(decls);
        self.tasks.reserve(decls);
        Arc::make_mut(&mut self.theorem_values).reserve(decls / 2);
        Arc::make_mut(&mut self.heights).reserve(decls / 4);
    }

    /// Skip hash-consing on the base loading arena (used for large exports
    /// that are already hash-consed by `lean4export` and drop the base index
    /// before parallel checking).
    pub fn disable_arena_index(&mut self) {
        self.arena.disable_index();
    }

    /// Freeze everything read so far for checking deferred declarations on
    /// other threads: the arena and the name and level tables become shared
    /// bases (this kernel continues on layers over them).
    pub fn seed(&mut self) -> Seed {
        self.finalize_fast_const_hints();
        let mut arena = std::mem::take(&mut self.arena);
        if arena.checkpoint() > 1 << 22 {
            arena.drop_index();
        }
        let arena = Arc::new(arena);
        self.arena = Arena::overlay(arena.clone());
        let fast_consts: Arc<[FastConst]> = std::mem::take(&mut self.local_fast).into();
        let shared_meta =
            Arc::new(SharedMeta::new(arena.checkpoint()));
        self.fast_consts = Some(fast_consts.clone());
        self.shared_meta = Some(shared_meta.clone());
        if std::env::var("AITP_LOAD_TIMING").is_ok_and(|v| v == "1") {
            let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
            let vm = |k: &str| {
                status
                    .lines()
                    .find(|l| l.starts_with(k))
                    .unwrap_or("")
                    .trim()
                    .to_string()
            };
            eprintln!(
                "[aitp seed_mem] arena_nodes={} fast_consts={} env_len={} structs={} recs={} | {} | {} | {} | {}",
                arena.checkpoint(),
                fast_consts.len(),
                self.env.len(),
                self.structures.len(),
                self.recursors.len(),
                vm("VmRSS:"),
                vm("VmHWM:"),
                vm("RssAnon:"),
                vm("RssFile:"),
            );
        }
        let heap = Arc::new(hc::SharedHeap::new(hc::heap_limit() as u32));
        self.hc.join(heap.clone());
        Seed {
            heap,
            arena,
            tables: crate::arena::SharedTables::freeze(),
            env: self.env.clone(),
            fast_consts,
            shared_meta,
            heights: self.heights.clone(),
            theorem_values: self.theorem_values.clone(),
            structures: self.structures.clone(),
            ctor_structures: self.ctor_structures.clone(),
            recursors: self.recursors.clone(),
            inductives: self.inductives.clone(),
            quotients: self.quotients.clone(),
            proof_fields: self.proof_fields.clone(),
            unsafe_constants: self.unsafe_constants.clone(),
            partial_constants: self.partial_constants.clone(),
            canonical_nat: self.canonical_nat,
            fuel_limit: self.fuel_limit,
            susz_ctx: self.susz_ctx.clone(),
            ndjson_ctx: self.ndjson_ctx.clone(),
        }
    }

    /// Drop everything a session kept: its nodes and the results about them.
    fn end_session(&mut self) {
        self.clear_working_state();
        reset(&mut self.refuted_closed);
        self.session_caches = SessionCaches::default();
        reset(&mut self.local_theorem_values);
        reset(&mut self.instantiate_cache);
        reset(&mut self.lift_cache);
        reset(&mut self.level_cache);
        reset(&mut self.loose_mask_cache);
        if self.arena.checkpoint() > self.session_start {
            self.arena.truncate(self.session_start);
            self.clear_hc_above(self.session_start);
        }
    }

    /// The hash-consed checker's memory, to hand to the kernel that
    /// replaces this one on the same thread.
    pub(crate) fn take_hc_storage(&mut self) -> HcStorage {
        HcStorage(std::mem::take(&mut self.hc))
    }

    /// Check with the memory of a kernel this one replaces.
    pub(crate) fn reuse_hc_storage(&mut self, storage: HcStorage) {
        self.hc = hc::Hc::reuse(storage.0);
    }

    /// A kernel for checking deferred declarations on this thread, in a
    /// session (`session`).
    pub fn from_seed(seed: &Seed, recursion_limit: Option<usize>) -> Self {
        seed.tables.adopt();
        let session_start = seed.arena.checkpoint();
        Self {
            session: session_nodes() > 0,
            session_start,
            arena: Arena::overlay(seed.arena.clone()),
            env: seed.env.clone(),
            fast_consts: Some(seed.fast_consts.clone()),
            shared_meta: Some(seed.shared_meta.clone()),
            heights: seed.heights.clone(),
            theorem_values: seed.theorem_values.clone(),
            structures: seed.structures.clone(),
            ctor_structures: seed.ctor_structures.clone(),
            recursors: seed.recursors.clone(),
            inductives: seed.inductives.clone(),
            quotients: seed.quotients.clone(),
            proof_fields: seed.proof_fields.clone(),
            unsafe_constants: seed.unsafe_constants.clone(),
            partial_constants: seed.partial_constants.clone(),
            canonical_nat: seed.canonical_nat,
            fuel_limit: seed.fuel_limit,
            susz_ctx: seed.susz_ctx.clone(),
            ndjson_ctx: seed.ndjson_ctx.clone(),
            recursion_limit,
            hc: hc::Hc::on_shared(seed.heap.clone()),
            ..Self::default()
        }
    }

    /// Check a deferred declaration.
    pub fn check_task(&mut self, task: &Task) -> Result<()> {
        #[cfg(feature = "attribution")]
        let span = self.task_span(task);
        let result = self.check_task_inner(task);
        #[cfg(feature = "attribution")]
        if let Some(span) = span {
            let outcome = match &result {
                Ok(()) => "ok",
                Err(e) if self.recursion_limit.is_some() && e.message == "kernel recursion limit exceeded" => "retry",
                Err(_) => "error",
            };
            span.finish(outcome, self.checkpoint(), || self.profile_tables());
        }
        result
    }

    #[cfg(feature = "attribution")]
    pub(crate) fn task_span(&self, task: &Task) -> Option<crate::attribution::Span> {
        let (kind, path) = match &task.kind {
            TaskKind::SimpleInductive(_) => ("inductive", "inductive"),
            TaskKind::Constant { theorem, value, allow_partial, allow_unsafe, .. } => {
                let kind = if *theorem { "thm" } else if *allow_unsafe { "unsafe" }
                    else if *allow_partial { "partial" } else if value.is_none() { "axiom" }
                    else if self.env.get(&task.name).is_some_and(|c| c.value.is_some()) { "def" }
                    else { "opaque" };
                (kind, "decode")
            }
        };
        crate::attribution::begin(task.line, task.name.as_str(), kind, path, self)
    }

    #[inline]
    fn check_task_inner(&mut self, task: &Task) -> Result<()> {
        match &task.kind {
            TaskKind::SimpleInductive(decl) => {
                self.order_limit = Some(task.order);
                if self.session {
                    let checkpoint = self.checkpoint();
                    self.session = false;
                    let result = self.verify_simple_inductive(decl);
                    self.session = true;
                    self.drop_session_nodes(checkpoint);
                    return result;
                }
                let checkpoint = self.checkpoint();
                let result = self.verify_simple_inductive(decl);
                self.discard_temporary(checkpoint);
                return result;
            }
            TaskKind::Constant {
                params,
                ty,
                value,
                lazy,
                theorem,
                allow_unsafe,
                allow_partial,
            } => {
                if *allow_unsafe || *allow_partial {
                    let saved_session = self.session;
                    let checkpoint = self.checkpoint();
                    self.session = false;
                    self.allow_unsafe = *allow_unsafe;
                    self.allow_partial = *allow_partial;
                    // Type is checked before `name` is visible; value may reference
                    // `name` itself (for `partial` self-recursion).
                    self.order_limit = Some(task.order);
                    let mut result = self.check_constant(task.name, params, *ty, None, false);
                    if result.is_ok()
                        && let Some(val) = *value
                    {
                        self.order_limit = Some(task.order + 1);
                        self.params.clear();
                        self.params.extend(params.iter().copied());
                        self.refuel();
                        self.clear_working_state();
                        self.eval_fuel = self.fuel;
                        let mut ctx = Vec::new();
                        result = (|| {
                            let inferred = self.infer(val, &mut ctx, 0)?;
                            if self.defeq(inferred, *ty, &mut ctx, 0, true)? {
                                Ok(())
                            } else {
                                Err(Error::kinded(
                                    ErrKind::TypeMismatch,
                                    format!("type mismatch in {}", task.name.as_str()),
                                ))
                            }
                        })();
                    }
                    self.allow_unsafe = false;
                    self.allow_partial = false;
                    self.session = saved_session;
                    if saved_session {
                        self.drop_session_nodes(checkpoint);
                    } else {
                        self.discard_temporary(checkpoint);
                    }
                    return result;
                }
                self.order_limit = Some(task.order);
                if self.session {
                    let value = match *lazy {
                        Some(block) => Some(self.decode_lazy(block)?),
                        None => *value,
                    };
                    let result =
                        self.check_constant(task.name, params, *ty, value, *theorem);
                    if self.checkpoint() - self.session_start > session_nodes() {
                        self.end_session();
                    }
                    return result;
                }
                let checkpoint = self.checkpoint();
                let value = match *lazy {
                    Some(block) => {
                        match self.decode_lazy(block) {
                            Ok(v) => Some(v),
                            Err(err) => {
                                self.discard_temporary(checkpoint);
                                return Err(err);
                            }
                        }
                    }
                    None => *value,
                };
                let result = self.check_constant(task.name, params, *ty, value, *theorem);
                self.discard_temporary(checkpoint);
                result
            }
        }
    }

    pub(crate) fn discard_temporary(&mut self, checkpoint: usize) {
        self.clear_working_state();
        // Keyed by `ExprId`s, which a truncation below may reuse.
        reset(&mut self.refuted_closed);
        let floor = checkpoint.max(self.pinned_nodes);
        if self.arena.checkpoint() > floor {
            self.arena.truncate(floor);
            reset(&mut self.local_theorem_values);
            self.clear_hc_above(floor);
        }
    }

    /// Drop the nodes a substitution-kernel check added to the session
    /// (an inductive's or an unsafe declaration's), with every cache that
    /// may name them. The hash-consed heap, which did not run on them, stays.
    fn drop_session_nodes(&mut self, checkpoint: usize) {
        self.clear_working_state();
        if self.arena.checkpoint() <= checkpoint {
            return;
        }
        reset(&mut self.refuted_closed);
        self.session_caches = SessionCaches::default();
        reset(&mut self.local_theorem_values);
        reset(&mut self.instantiate_cache);
        reset(&mut self.lift_cache);
        reset(&mut self.level_cache);
        reset(&mut self.loose_mask_cache);
        self.arena.truncate(checkpoint);
        self.clear_hc_above(checkpoint);
    }

    /// Forget the hash-consed heap if its values may refer to nodes at or
    /// above `floor`, which a truncation to `floor` frees for reuse.
    fn clear_hc_above(&mut self, floor: usize) {
        if self.hc.is_shared() {
            // The shared heap's values refer to shared nodes only.
            if self.own_high > floor {
                if let Some(own) = &mut self.hc_own {
                    own.clear("truncate");
                }
                self.own_high = 0;
            }
        } else if self.hc_high > floor {
            if std::env::var_os("AITP_HC_CLEARS").is_some() {
                eprintln!("HCCLR line {} high {} floor {}", self.line, self.hc_high, floor);
            }
            self.hc.clear("truncate");
            self.hc_high = 0;
        }
    }

    fn clear_working_state(&mut self) {
        if self.locals.capacity() > RESET_CAPACITY {
            self.locals = Vec::new();
        } else {
            self.locals.clear();
        }
        reset(&mut self.native_cache);
        reset(&mut self.let_bound_cache);
        reset(&mut self.failed_probes);
        reset(&mut self.whnf_cache);
        reset(&mut self.erased_whnf_cache);
        reset(&mut self.erased_cheap_cache);
        reset(&mut self.cheap_whnf_cache);
        reset(&mut self.core_whnf_cache);
        reset(&mut self.defeq_cache);
        reset(&mut self.congruence_failures);
        reset(&mut self.exhausted_defeq);
        if !self.session {
            // Purely syntactic results, kept for the session.
            reset(&mut self.instantiate_cache);
            reset(&mut self.lift_cache);
            reset(&mut self.level_cache);
        }
        reset(&mut self.infer_cache);
        reset(&mut self.contexts);
        reset(&mut self.materialize_cache);
        reset(&mut self.scoped_infer_cache);
        reset(&mut self.infer_only_cache);
        reset(&mut self.scoped_infer_only_cache);
        self.infer_only = false;
        if !self.session {
            reset(&mut self.loose_mask_cache);
        }
        reset(&mut self.eval_kinds);
        reset(&mut self.decisions);
        reset(&mut self.level_param_terms);
        self.evaluating_operands = false;
        self.diag_reset();
        reset(&mut self.eval_constructors);
    }

    /// A small key identifying a binder context, so that caches do not copy it.
    /// The context a cached result about `id` depends on: none when `id`
    /// has no loose bound variables (locals carry their own types).
    fn term_context(&mut self, id: ExprId, ctx: &[ExprId]) -> u32 {
        if self.arena.highest_bvar(id).is_none() {
            0
        } else {
            self.context_id(ctx)
        }
    }

    pub(super) fn context_id(&mut self, ctx: &[ExprId]) -> u32 {
        if ctx.is_empty() {
            return 0;
        }
        if let Some(&id) = self.contexts.get(ctx) {
            return id;
        }
        let id = u32::try_from(self.contexts.len() + 1).expect("context limit");
        self.contexts.insert(ctx.to_vec(), id);
        id
    }

    /// Run a speculative attempt with a recursion limit relative to `depth`.
    pub(super) fn probe<T>(&mut self, depth: usize, attempt: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.probe_depth_limit;
        let limit = depth + PROBE_DEPTH;
        if saved == 0 || limit < saved {
            self.probe_depth_limit = limit;
        }
        let result = attempt(self);
        self.probe_depth_limit = saved;
        result
    }

    fn tick(&mut self, depth: usize) -> Result<()> {
        if crate::diag::poll() {
            self.diag_tick(depth);
        }
        if self.probe_depth_limit != 0 && depth >= self.probe_depth_limit {
            return Err(Error::new("kernel recursion limit exceeded".into()));
        }
        if depth >= self.recursion_limit.unwrap_or(RECURSION_LIMIT) {
            if crate::diag::detailed() {
                self.diag_limit_snapshot(depth);
            }
            return Err(Error::new("kernel recursion limit exceeded".into()));
        }
        if self.fuel == 0 {
            return Err(Error::new("kernel resource limit exceeded".into()));
        }
        self.fuel -= 1;
        Ok(())
    }
}

/// Debugging aid: `AITP_SKIP_CHECKS=1` only loads declarations, to time the
/// reader. Never use it for a verdict.
/// Nodes a checking session may create before it starts over
/// (`AITP_SESSION_NODES`; 0 disables sessions).
fn session_nodes() -> usize {
    static NODES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *NODES.get_or_init(|| {
        std::env::var("AITP_SESSION_NODES")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(32_768)
    })
}

/// Whether a term has neither loose bound variables nor locals, so that
/// facts about it do not depend on a context.
impl Kernel {
    #[inline]
    pub(super) fn closed(&self, id: ExprId) -> bool {
        self.arena.highest_bvar(id).is_none() && self.arena.highest_local(id).is_none()
    }
}

#[cfg(feature = "unsafe-skip-checks")]
fn skip_checks() -> bool {
    static SKIP: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *SKIP.get_or_init(|| std::env::var("AITP_SKIP_CHECKS").is_ok_and(|v| v == "1"))
}

#[cfg(not(feature = "unsafe-skip-checks"))]
#[inline(always)]
const fn skip_checks() -> bool {
    false
}

/// The hash-consed checker's counts, for the diagnostics.
pub(crate) fn hc_statistics() -> String {
    use std::sync::atomic::Ordering::Relaxed;
    format!(
        "hc accepted {}, rejected {}, steps {}, heap clears {} (evaluation cache {}, size {}), restarts on a fresh heap {}, checks on a worker's own heap {}, shared checks {}, field sorts left to the kernel {}, numbers computed {} of {}",
        hc::ACCEPTED.load(Relaxed),
        hc::STOPPED.load(Relaxed),
        hc::STEPS.load(Relaxed),
        hc::CLEARS.load(Relaxed),
        hc::CLEAR_ORDER.load(Relaxed),
        hc::CLEAR_SIZE.load(Relaxed),
        hc::RESTARTS.load(Relaxed),
        hc::OWN_HEAP.load(Relaxed),
        hc::SHARED_HITS.load(Relaxed),
        hc::FIELD_SORTS_SKIPPED.load(Relaxed),
        hc::NAT_COMPUTED.load(Relaxed),
        hc::NAT_COMPUTATIONS.load(Relaxed)
    )
}
