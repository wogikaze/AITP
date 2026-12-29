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
pub(super) const FLAG_NEVER_PROP: u8 = 1 << 7;

/// `FastConst::proof_class` sentinel values:
/// - `0`: unknown (fall back to `h_known_type` + `h_prop`)
/// - `1..=253`: never a proof when applied to `len < proof_class` arguments
/// - `254`: never a proof at any arity (type/Prop former or inductive return)
/// - `255`: unconditionally a proof (`Prop`) at any arity
pub(super) const PROOF_CLASS_NON_PROOF_ALWAYS: u8 = 254;
pub(super) const PROOF_CLASS_PROOF_ALWAYS: u8 = 255;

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
    /// If non-zero (`k + 1`):
    /// - when `FLAG_NEVER_PROP == 0`: `ty` is `∀ x1..xk, Prop` (`h_prop == true` at arity `k`)
    /// - when `FLAG_NEVER_PROP != 0`: `ty` is `∀ x1..xk, Sort u` with `u >= 1`
    pub prop_arity: u8,
    /// Fast proof-irrelevance classification (see `PROOF_CLASS_*`).
    pub proof_class: u8,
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
        prop_arity: 0,
        proof_class: 0,
    };
}

/// What checker threads share: everything read before the deferred checks.
pub struct Seed {
    /// Per-worker soft value limit for the hash-consed heap.
    heap_limit: u32,
    open_limit: u32,
    arena: Arc<Arena>,
    tables: crate::arena::SharedTables,
    env_len: usize,
    fast_consts: Arc<[FastConst]>,
    theorem_values: Arc<DenseExprMap>,
    structures: Arc<HashMap<Name, projection::Structure>>,
    ctor_structures: Arc<HashMap<Name, (Name, usize, usize)>>,
    recursors: Arc<HashMap<Name, recursor::Recursor>>,
    inductives: Arc<HashSet<Name>>,
    inductive_infos: Arc<HashMap<Name, inductive::InductiveInfo>>,
    quotients: Arc<HashSet<Name>>,
    proof_fields: Arc<HashMap<Name, Vec<bool>>>,
    unsafe_constants: Arc<HashSet<Name>>,
    partial_constants: Arc<HashSet<Name>>,
    canonical_nat: bool,
    verified_nat_ops: u32,
    format_v32: bool,
    fuel_limit: Option<usize>,
    susz_ctx: Option<Arc<crate::reader::susz::SuszProofContext>>,
    ndjson_ctx: Option<Arc<crate::reader::ndjson_blocks::NdjsonProofContext>>,
}

/// The constants for all workers, who look them up at random: in huge pages
/// where they fill them.
fn shared_fast_consts(consts: Vec<FastConst>) -> Arc<[FastConst]> {
    let mut shared: Arc<[std::mem::MaybeUninit<FastConst>]> = Arc::new_uninit_slice(consts.len());
    let slots = Arc::get_mut(&mut shared).expect("not shared yet");
    crate::arena::interner::advise_huge(slots);
    for (slot, constant) in slots.iter_mut().zip(consts) {
        slot.write(constant);
    }
    // SAFETY: as many constants as slots were written.
    unsafe { shared.assume_init() }
}

impl Seed {
    /// See [`Arena::fill_base_metas`].
    pub(crate) fn fill_arena_metas(&self, slice: usize, slices: usize) {
        self.arena.fill_base_metas(slice, slices);
    }

    /// See [`Arena::fill_base_metas_range`].
    pub(crate) fn fill_arena_metas_range(&self, start: usize, end: usize) {
        self.arena.fill_proof_metas(start, end);
    }

    pub(crate) fn arena_nodes(&self) -> usize {
        self.arena.checkpoint()
    }

    pub(crate) fn evict_start_ie(&self) -> usize {
        self.arena.evict_start_ie()
    }

    pub(crate) fn arena_is_file_backed(&self) -> bool {
        self.arena.is_file_backed()
    }

    /// Move the text of names, which checking rarely reads, out of memory.
    pub(crate) fn name_text_to_file(&self) {
        self.tables.names.text_to_file();
    }

    /// Drop the text of names that was read lately.
    pub(crate) fn evict_name_text(&self) {
        self.tables.names.evict_text();
    }

    /// Evict completed expression nodes (when file-backed) and lazily-
    /// recomputable metadata pages in `[start_ie..end_ie)`.
    pub(crate) fn evict_arena_range(&self, start_ie: usize, end_ie: usize) {
        self.arena.evict_checked_range(start_ie, end_ie);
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

pub(crate) const TASK_THEOREM: u8 = 1 << 0;
pub(crate) const TASK_UNSAFE: u8 = 1 << 1;
pub(crate) const TASK_PARTIAL: u8 = 1 << 2;

/// Payload of a deferred declaration check.
pub(crate) enum TaskKind {
    Constant {
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        flags: u8,
    },
    LazyTheorem(Box<(Params, ExprId, LazyBlock)>),
    SimpleInductive(Box<inductive::SimpleInductive>),
}

/// A deferred check of a declaration.
pub struct Task {
    pub(crate) name: Name,
    pub(crate) order: u32,
    pub line: usize,
    pub(crate) kind: TaskKind,
}

const _: () = assert!(std::mem::size_of::<Task>() == 32);

impl Task {
    /// Highest expression index directly referenced by this declaration.
    #[inline]
    pub(crate) fn max_expr_index(&self) -> usize {
        let idx = |e: ExprId| (e.raw() as usize).saturating_sub(1);
        match &self.kind {
            TaskKind::Constant { ty, value, .. } => {
                idx(*ty).max(value.map_or(0, idx))
            }
            TaskKind::LazyTheorem(b) => idx(b.1),
            TaskKind::SimpleInductive(s) => idx(s.ty),
        }
    }
}

/// The universe parameters in scope: a few names, looked through one by one,
/// or many, kept in order.
#[derive(Default)]
struct ParamSet(Vec<Name>);

impl ParamSet {
    const FEW: usize = 16;

    fn set(&mut self, params: &[Name]) {
        self.0.clear();
        self.0.extend_from_slice(params);
        if params.len() > Self::FEW {
            self.0.sort_unstable_by_key(|name| name.raw());
        }
    }

    fn contains(&self, name: Name) -> bool {
        if self.0.len() > Self::FEW {
            self.0.binary_search_by_key(&name.raw(), |name| name.raw()).is_ok()
        } else {
            self.0.contains(&name)
        }
    }
}

#[derive(Default)]
pub struct Kernel {
    unsafe_constants: Arc<HashSet<Name>>,
    partial_constants: Arc<HashSet<Name>>,
    allow_unsafe: bool,
    allow_partial: bool,
    /// Reads `arena`, so it is dropped (and joined) first.
    closure: Option<crate::arena::interner::Closure>,
    arena: Arena,
    env: Arc<Environment>,
    env_len: usize,
    fast_consts: Option<Arc<[FastConst]>>,
    local_fast: Vec<FastConst>,
    params: ParamSet,
    fuel: usize,
    erase_decidable: bool,
    erased_whnf_cache: HashMap<ExprId, ExprId>,
    erased_cheap_cache: HashMap<ExprId, ExprId>,
    canonical_nat: bool,
    /// Bitmask of `NatOp` variants (bits 0..14) and `ByteArray`/`UInt8`
    /// built-ins (bits 16..18) whose definitions have been verified against
    /// Lean's defining equations before enabling native reduction.
    verified_nat_ops: u32,
    native_cache: HashMap<ExprId, ExprId>,
    fuel_limit: Option<usize>,
    locals: Vec<(ExprId, Option<ExprId>)>,
    /// The limit the hash-consed checker ran into in this declaration: if it
    /// stops, the declaration is not decided.
    limit_hit: Option<Error>,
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
    /// The current declaration's universe parameter set identifier
    /// (checked types in session caches depend on it).
    params_id: u32,
    /// The attempt before that, on hash-consed values (`hc`).
    hc: hc::Hc,
    /// Persistent per-worker compiled IR & reusable buffers for `fast_eval`.
    fast_eval: Option<Box<fast_eval::FastEvalState>>,
    /// Separate per-worker `fast_eval` state (with `keep_proof_fields = true`)
    /// for bounded open-term neutral disproof.
    fast_eval_open: Option<Box<fast_eval::FastEvalState>>,
    /// Guard preventing re-entrant `fast_eval` invocation (e.g. when
    /// `resolve_def` calls `ensure_proof_fields` → `evaluate_decision`).
    in_fast_eval: bool,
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
    /// shown to reduce to different data in the current declaration; cleared
    /// when the next declaration starts.
    refuted_closed: HashSet<(ExprId, ExprId)>,
    /// For each constructor, which fields are proofs (their type is a `Prop`).
    proof_fields: Arc<HashMap<Name, Vec<bool>>>,
    /// Lazily computed per-worker `proof_fields` for deferred simple inductives.
    local_proof_fields: HashMap<Name, Vec<bool>>,
    /// Reusable scratch buffers for `mentions` DAG traversals (avoids per-field allocs).
    mentions_stack: Vec<ExprId>,
    mentions_seen: HashSet<ExprId>,
    /// Empty between rewrites; kept for its memory.
    rewrite_cache: HashMap<(ExprId, usize), ExprId>,
    /// Set while a closed native operation evaluates its operands.
    evaluating_operands: bool,
    eval_constructors: HashMap<Name, Option<(usize, usize, bool)>>,
    eval_constructor_names: (usize, HashSet<Name>),
    /// Bitset indexed by `Name::raw()` of constants referenced by at least one
    /// `Node::Const` or `Node::Proj` in the loaded export (used by
    /// `compact_arena` to leave unreferenced leaf theorems/defs evictable).
    referenced_names: Option<Vec<u64>>,
    long_edge_bits: Option<Vec<u64>>,
    /// Length of the compacted persistent range whose base metadata fill is
    /// deferred to `seed` and overlapped with hint finalization.
    pending_meta_fill: Option<usize>,
    /// Background teardown of the pre-compaction slabs, joined before checking.
    pending_drop: Option<std::thread::JoinHandle<()>>,
    quotients: Arc<HashSet<Name>>,
    /// Minimum arena watermark that must not be truncated (e.g. `k_indices`).
    pinned_nodes: usize,
    structures: Arc<HashMap<Name, projection::Structure>>,
    ctor_structures: Arc<HashMap<Name, (Name, usize, usize)>>,
    recursors: Arc<HashMap<Name, recursor::Recursor>>,
    inductives: Arc<HashSet<Name>>,
    inductive_infos: Arc<HashMap<Name, inductive::InductiveInfo>>,
    /// Export format 3.2.0 (Lean 4.38+ kernel logic renovation).
    format_v32: bool,
}

impl Kernel {
    pub(crate) fn set_format_v32(&mut self, v32: bool) {
        self.format_v32 = v32;
    }

    pub(crate) fn is_format_v32(&self) -> bool {
        self.format_v32
    }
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
                self.local_fast.reserve_exact(max_name_id);
                crate::arena::interner::advise_huge(self.local_fast.spare_capacity_mut());
            }
            self.local_fast.resize(max_name_id, FastConst::EMPTY);
        }
        Arc::make_mut(&mut self.env).ensure_len(max_name_id);
        Arc::make_mut(&mut self.theorem_values).ensure_len(max_name_id);
    }

    /// Bring what registering a declaration of this name writes into the caches.
    #[inline(always)]
    pub(crate) fn prefetch_name(&self, name: Name) {
        self.env.prefetch(name);
        self.theorem_values.prefetch(name);
        crate::arena::interner::prefetch_slot(&self.local_fast, name.raw() as usize);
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
            self.params.set(&params);
            self.refuel();
        } else {
            #[cfg(feature = "attribution")]
            let span = crate::attribution::begin(self.line, name.as_str(),
                if theorem { "thm" } else if unfold { "def" } else if value.is_some() { "opaque" }
                else { "axiom" }, "inline", self);
            let result = self.check_constant(name, params, ty, value, theorem);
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
            prop_arity: 0,
            proof_class: 0,
        };
        self.tasks.push(Task {
            name,
            order,
            line: self.line,
            kind: TaskKind::Constant {
                params,
                ty,
                value: Some(val),
                flags: TASK_THEOREM,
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
            prop_arity: 0,
            proof_class: 0,
        };
        if check_native
            && native_op.is_none()
            && let Some(op) = self.native_signature_ok(&name)
            && self.hc_verify_nat_op(name, op)
        {
            self.verified_nat_ops |= 1u32 << (op as u8);
            self.local_fast[idx].native_op = Some(op);
            self.local_fast[idx].flags |= FLAG_NATIVE;
        } else if check_native {
            self.maybe_verify_builtin(name);
        }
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
                flags: (if allow_unsafe { TASK_UNSAFE } else { 0 })
                    | (if allow_partial { TASK_PARTIAL } else { 0 }),
            },
        });
        Ok(())
    }

    /// Recompute `proj_arg`/`branch_arg` hints on `local_fast` entries whose
    /// body scan was deferred during parallel loading (in declaration order so
    /// multi-hop `branch_arg`/`proj_arg` propagation stays exact). Runs after
    /// `compact_arena`, so every unfoldable body is already in hot RAM.
    fn finalize_fast_const_hints(
        deferred_fast_defs: &mut Vec<Name>,
        local_fast: &mut [FastConst],
        arena: &Arena,
        structures: &HashMap<Name, projection::Structure>,
        recursors: &HashMap<Name, recursor::Recursor>,
    ) {
        if deferred_fast_defs.is_empty() {
            return;
        }
        let evict_start = arena.evict_start_ie();
        let defs = std::mem::take(deferred_fast_defs);
        for (n, &name) in defs.iter().enumerate() {
            if n % 64 == 0 {
                arena.trim_nodes();
            }
            if let Some(later) = defs.get(n + 16) {
                crate::arena::interner::prefetch_slot(local_fast, later.raw() as usize);
            }
            if let Some(later) = defs.get(n + 8)
                && let Some(val) = local_fast.get(later.raw() as usize).and_then(|fc| fc.value)
            {
                arena.prefetch_id(val);
            }
            let idx = name.raw() as usize;
            let Some(val) = local_fast.get(idx).and_then(|fc| fc.value) else {
                continue;
            };
            if evict_start != 0 && (val.raw() as usize) > evict_start {
                continue;
            }
            let mut body = val;
            let mut lam_count = 0usize;
            while let Node::Lam(_, inner) = arena.get(body) {
                body = inner;
                lam_count += 1;
            }
            if lam_count == 0 || lam_count > 255 {
                continue;
            }
            let mut proj_arg = 0u8;
            let mut branch_arg = 0u8;
            let mut branch_arity = 0u8;
            match arena.get(body) {
                Node::Proj(struct_name, _, inner) if arena.get(inner) == Node::Bvar(0) => {
                    if structures.contains_key(&struct_name) {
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
                        while let Node::App(fun, arg) = arena.get(head) {
                            if argc < args_rev.len() {
                                args_rev[argc] = arg;
                            }
                            argc += 1;
                            head = fun;
                        }
                        if argc > args_rev.len() {
                            break;
                        }
                        let Node::Const(head_name, _) = arena.get(head) else {
                            break;
                        };
                        let scrut_idx = if let Some(rec) = recursors.get(&head_name)
                            && !rec.is_recursive
                            && rec.rules.len() >= 2
                        {
                            let major_at = rec.num_params
                                + rec.num_motives
                                + rec.num_minors
                                + rec.num_indices;
                            (argc > major_at).then_some(major_at)
                        } else if let Some(hfc) = local_fast.get(head_name.raw() as usize)
                            && hfc.branch_arg != 0
                            && argc >= hfc.branch_arity as usize
                        {
                            Some((hfc.branch_arg - 1) as usize)
                        } else if hop > 0
                            && let Some(hfc) = local_fast.get(head_name.raw() as usize)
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
                        if let Node::Bvar(b) = arena.get(cur)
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
            if proj_arg != 0 || branch_arg != 0 {
                let fc = &mut local_fast[idx];
                fc.proj_arg = proj_arg;
                fc.branch_arg = branch_arg;
                fc.branch_arity = branch_arity;
            }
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
                flags: if theorem { TASK_THEOREM } else { 0 },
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
            kind: TaskKind::LazyTheorem(Box::new((params, ty, block))),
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
                prop_arity: 0,
                proof_class: 0,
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
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> Result<()> {
        #[cfg(feature = "profile")]
        let decl_start = crate::profiler::is_enabled().then(std::time::Instant::now);
        crate::profile_span!("check_decl");
        self.params.set(&params);
        self.refuel();
        reset(&mut self.refuted_closed);
        self.limit_hit = None;
        // A declaration without universe parameters can name none.
        if params.is_empty()
            && (self.arena.has_univ_param(ty)
                || value.is_some_and(|value| self.arena.has_univ_param(value)))
        {
            return Err(Error::kinded(
                ErrKind::UndeclaredUniverseParameter,
                format!("undeclared universe parameter in {}", name.as_str()),
            ));
        }
        // The fast path accepts what it can; the hash-consed checker decides
        // everything else (safe, unsafe, and partial) without fallback.
        let fp_mode = if self.allow_unsafe || self.allow_partial { 0 } else { hc::fp::mode() };
        let mut fp_run = None;
        if fp_mode != 0 {
            let start = hc::fp::clock();
            let fast = self.fp_declaration(params, ty, value, theorem);
            let cycles = hc::fp::clock().wrapping_sub(start);
            if fp_mode == 1 {
                self.fp_record(name, fast, cycles, None);
                if fast {
                    #[cfg(feature = "profile")]
                    if let Some(start) = decl_start {
                        crate::profiler::record_decl_ns(start.elapsed().as_nanos() as u64);
                    }
                    return Ok(());
                }
            } else {
                fp_run = Some((fast, cycles, hc::fp::clock()));
            }
        }
        let accepted = self.hc_check(name, params, ty, value, theorem);
        if let Some((fast, cycles, start)) = fp_run {
            let hc_cycles = hc::fp::clock().wrapping_sub(start);
            self.fp_record(name, fast, cycles, Some((hc_cycles, accepted)));
        }
        #[cfg(feature = "profile")]
        if let Some(start) = decl_start {
            crate::profiler::record_decl_ns(start.elapsed().as_nanos() as u64);
        }
        if accepted {
            Ok(())
        } else if let Some(limit) = self.limit_hit.take() {
            Err(limit)
        } else {
            Err(Error::kinded(
                ErrKind::TypeMismatch,
                format!("type mismatch in {}", name.as_str()),
            ))
        }
    }

    /// Total number of registered declarations in the environment.
    #[inline(always)]
    pub(super) fn env_count(&self) -> usize {
        if self.fast_consts.is_some() {
            self.env_len
        } else {
            self.env.len()
        }
    }

    /// Look up a constant ignoring `order_limit` (reads `fast_consts` on worker threads).
    #[inline(always)]
    pub(super) fn raw_constant(&self, name: &Name) -> Option<Constant> {
        if let Some(table) = self.fast_consts.as_deref() {
            let fc = table.get(name.raw() as usize)?;
            let ty = fc.ty?;
            Some(Constant {
                params: fc.params,
                ty,
                value: fc.value,
                order: fc.order,
            })
        } else {
            self.env.get(name).copied()
        }
    }

    /// A constant visible to the declaration being checked: when declarations
    /// are checked out of order, only those declared before it.
    #[inline(always)]
    pub(super) fn visible_constant(&self, name: &Name) -> Option<Constant> {
        if let Some(table) = self.fast_consts.as_deref() {
            let fc = table.get(name.raw() as usize)?;
            let ty = fc.ty?;
            self.order_limit
                .is_none_or(|limit| fc.order < limit)
                .then_some(Constant {
                    params: fc.params,
                    ty,
                    value: fc.value,
                    order: fc.order,
                })
        } else {
            self.env
                .get(name)
                .copied()
                .filter(|constant| self.order_limit.is_none_or(|limit| constant.order < limit))
        }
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
        let mut prop_arity = 0u8;
        let mut proof_class = 0u8;
        if flags & (FLAG_UNSAFE | FLAG_PARTIAL) == 0 {
            let (pa, np, pc) =
                Self::classify_const_ty(&self.arena, &self.local_fast, constant.ty, constant.order);
            prop_arity = pa;
            if np {
                flags |= FLAG_NEVER_PROP;
            }
            proof_class = pc;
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
            prop_arity,
            proof_class,
        };
        if native_op.is_none()
            && let Some(op) = self.native_signature_ok(&name)
            && self.hc_verify_nat_op(name, op)
        {
            self.verified_nat_ops |= 1u32 << (op as u8);
            self.local_fast[idx].native_op = Some(op);
            self.local_fast[idx].flags |= FLAG_NATIVE;
        } else {
            self.maybe_verify_builtin(name);
        }
    }

    /// Verify non-`NatOp` built-in shortcuts (`ByteArray.size`,
    /// `ByteArray.getAsNat!`, `UInt8.ofNat`) against Lean's defining equations
    /// before enabling fast reduction on them.
    fn maybe_verify_builtin(&mut self, name: Name) {
        match name.as_str() {
            literal::BYTE_ARRAY_SIZE => {
                if !self.has_verified_byte_array_size()
                    && self.byte_array_size_signature_ok(&name)
                    && self.hc_verify_byte_array_size(name)
                {
                    self.verified_nat_ops |= literal::VERIFIED_BYTE_ARRAY_SIZE;
                }
            }
            literal::BYTE_ARRAY_GET_AS_NAT => {
                if (self.verified_nat_ops & literal::VERIFIED_BYTE_ARRAY_GET_AS_NAT) == 0
                    && self.byte_array_get_as_nat_signature_ok(&name)
                    && self.hc_verify_byte_array_get_as_nat(name)
                {
                    self.verified_nat_ops |= literal::VERIFIED_BYTE_ARRAY_GET_AS_NAT;
                }
            }
            literal::UINT8_OF_NAT => {
                if (self.verified_nat_ops & literal::VERIFIED_UINT8_OF_NAT) == 0
                    && self.uint8_of_nat_signature_ok(&name)
                    && self.hc_verify_uint8_of_nat(name)
                {
                    self.verified_nat_ops |= literal::VERIFIED_UINT8_OF_NAT;
                }
            }
            _ => {}
        }
    }

    /// Classify a safe constant's return sort and proof-irrelevance class from
    /// its type expression using earlier entries in `table`.
    /// Returns `(prop_arity, never_prop, proof_class)`.
    fn classify_const_ty(
        arena: &Arena,
        table: &[FastConst],
        ty: ExprId,
        order: u32,
    ) -> (u8, bool, u8) {
        let mut cur = ty;
        let mut arity = 0usize;
        let mut domains = [ty; 32];
        while let Some((d, b)) = arena.pi(cur) {
            if arity < 32 {
                domains[arity] = d;
            }
            cur = b;
            arity += 1;
        }
        if let Node::Sort(u) = arena.get(cur) {
            let pa = if arity < 255 { (arity + 1) as u8 } else { 0 };
            if u.is_zero() {
                return (pa, false, PROOF_CLASS_NON_PROOF_ALWAYS);
            }
            if hc::univ_nonzero(u) {
                return (pa, true, PROOF_CLASS_NON_PROOF_ALWAYS);
            }
            return (0, false, PROOF_CLASS_NON_PROOF_ALWAYS);
        }
        let proof_class = Self::classify_return_expr(arena, table, cur, arity, &domains, order);
        (0, false, proof_class)
    }

    fn classify_return_expr(
        arena: &Arena,
        table: &[FastConst],
        cur: ExprId,
        arity: usize,
        domains: &[ExprId; 32],
        order: u32,
    ) -> u8 {
        match Self::classify_return_split(arena, table, cur, arity, domains, order) {
            Ok(class) => class,
            Err((u, class)) => {
                if hc::univ_nonzero(u) {
                    class
                } else {
                    0
                }
            }
        }
    }

    /// [`Self::classify_return_expr`] without reading the level table (which
    /// is thread-local): `Err((u, class))` means `class` if `u` is nonzero,
    /// else 0.
    fn classify_return_split(
        arena: &Arena,
        table: &[FastConst],
        cur: ExprId,
        arity: usize,
        domains: &[ExprId; 32],
        order: u32,
    ) -> std::result::Result<u8, (crate::arena::level::Univ, u8)> {
        if let Node::Bvar(j) = arena.get(cur) {
            if j < arity {
                let bind_idx = arity - 1 - j;
                if bind_idx < 32
                    && let Node::Sort(u) = arena.get(domains[bind_idx])
                {
                    if u.is_zero() {
                        return Ok(PROOF_CLASS_PROOF_ALWAYS);
                    }
                    if arity <= 252 {
                        return Err((u, (arity + 1) as u8));
                    }
                }
            }
            return Ok(0);
        }
        let (head_e, m) = arena.application_shape(cur);
        if let Node::Const(head_name, _) = arena.get(head_e)
            && let Some(hfc) = table.get(head_name.raw() as usize)
            && hfc.ty.is_some()
            && (hfc.order < order
                || (hfc.order == order && (hfc.flags & FLAG_INDUCTIVE) != 0))
            && (hfc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) == 0
            && hfc.prop_arity != 0
            && m + 1 == usize::from(hfc.prop_arity)
        {
            if (hfc.flags & FLAG_NEVER_PROP) == 0 {
                return Ok(PROOF_CLASS_PROOF_ALWAYS);
            }
            if (hfc.flags & FLAG_INDUCTIVE) != 0 {
                return Ok(PROOF_CLASS_NON_PROOF_ALWAYS);
            }
            if arity <= 252 {
                return Ok((arity + 1) as u8);
            }
        }
        Ok(0)
    }

    /// Populate `prop_arity`, `FLAG_NEVER_PROP`, and `proof_class` across all
    /// safe persistent constants (including theorems, axioms, and opaques) in
    /// two fast RAM-only passes before freezing the worker seed.
    fn classify_fast_consts(&mut self) {
        let evict_start = self.arena.evict_start_ie();
        let len = self.local_fast.len();
        let threads = if len >= 1 << 16 {
            std::thread::available_parallelism().map_or(1, |p| p.get()).min(8)
        } else {
            1
        };
        let per = len.div_ceil(threads).max(1);
        let arena = &self.arena;
        let skip = |fc: &FastConst| -> Option<ExprId> {
            let ty = fc.ty?;
            if (fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL)) != 0
                || (evict_start != 0 && (ty.raw() as usize) > evict_start)
            {
                return None;
            }
            Some(ty)
        };
        // Pass 1: classify all type & Prop formers (`... -> Sort u`). Each
        // entry is read and written only by itself.
        let pass1 = |base: usize, chunk: &mut [FastConst]| -> Vec<(usize, crate::arena::level::Univ, u8)> {
            let mut pending = Vec::new();
            for (off, entry) in chunk.iter_mut().enumerate() {
                if off % 64 == 0 {
                    arena.trim_nodes();
                }
                let Some(ty) = skip(entry) else { continue };
                let mut cur = ty;
                let mut arity = 0usize;
                while let Some((_, b)) = arena.pi(cur) {
                    cur = b;
                    arity += 1;
                }
                if let Node::Sort(u) = arena.get(cur) {
                    let pa = if arity < 255 { (arity + 1) as u8 } else { 0 };
                    if u.is_zero() {
                        entry.prop_arity = pa;
                    } else {
                        pending.push((base + off, u, pa));
                    }
                    entry.proof_class = PROOF_CLASS_NON_PROOF_ALWAYS;
                }
            }
            pending
        };
        let pending: Vec<Vec<(usize, crate::arena::level::Univ, u8)>> = if threads <= 1 {
            vec![pass1(0, &mut self.local_fast)]
        } else {
            std::thread::scope(|scope| {
                let handles: Vec<_> = self
                    .local_fast
                    .chunks_mut(per)
                    .enumerate()
                    .map(|(k, chunk)| scope.spawn(move || pass1(k * per, chunk)))
                    .collect();
                handles.into_iter().map(|h| h.join().expect("classify worker")).collect()
            })
        };
        for (idx, u, pa) in pending.into_iter().flatten() {
            if hc::univ_nonzero(u) {
                let entry = &mut self.local_fast[idx];
                entry.flags |= FLAG_NEVER_PROP;
                entry.prop_arity = pa;
            }
        }
        // Pass 2: classify value & proof constants from their return type
        // head. It reads only what pass 1 wrote, so entries are independent.
        let table = &self.local_fast;
        let pass2 = |range: std::ops::Range<usize>| -> Vec<std::result::Result<u8, (crate::arena::level::Univ, u8)>> {
            let mut out = vec![Ok(0u8); range.len()];
            for (n, (slot, fc)) in out.iter_mut().zip(&table[range]).enumerate() {
                if n % 64 == 0 {
                    arena.trim_nodes();
                }
                if fc.proof_class != 0 {
                    continue;
                }
                let Some(ty) = skip(fc) else { continue };
                let mut cur = ty;
                let mut arity = 0usize;
                let mut domains = [ty; 32];
                while let Some((d, b)) = arena.pi(cur) {
                    if arity < 32 {
                        domains[arity] = d;
                    }
                    cur = b;
                    arity += 1;
                }
                *slot = Self::classify_return_split(arena, table, cur, arity, &domains, fc.order);
            }
            out
        };
        let classes: Vec<Vec<std::result::Result<u8, (crate::arena::level::Univ, u8)>>> = if threads <= 1 {
            vec![pass2(0..len)]
        } else {
            std::thread::scope(|scope| {
                let handles: Vec<_> = (0..len)
                    .step_by(per)
                    .map(|lo| scope.spawn(move || pass2(lo..(lo + per).min(len))))
                    .collect();
                handles.into_iter().map(|h| h.join().expect("classify worker")).collect()
            })
        };
        for (entry, class) in self.local_fast.iter_mut().zip(classes.into_iter().flatten()) {
            let pc = match class {
                Ok(pc) => pc,
                Err((u, pc)) if hc::univ_nonzero(u) => pc,
                Err(_) => 0,
            };
            if pc != 0 {
                entry.proof_class = pc;
            }
        }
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

    /// Mark the names of an unsafe inductive (its type, constructors and
    /// recursors) so that safe declarations may not refer to them.
    pub(super) fn mark_unsafe_names(&mut self, names: impl IntoIterator<Item = Name>) {
        let names: Vec<Name> = names.into_iter().collect();
        {
            let set = Arc::make_mut(&mut self.unsafe_constants);
            for &name in &names {
                set.insert(name);
            }
        }
        for name in names {
            self.sync_fast_const(name);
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
                    flags: (if unsafe_definition { TASK_UNSAFE } else { 0 }) | TASK_PARTIAL,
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

    /// Fast, sound, zero-reduction proof-field bitmask for a constructor.
    /// Bit `i` (`i < 64`) is set only when field `i` is guaranteed to live in
    /// `Prop` (`Sort 0`): from precomputed `proof_fields` / `local_proof_fields`
    /// when available, otherwise syntactically from the constructor's telescope
    /// without unfolding definitions.
    pub(super) fn fast_proof_mask(&self, ctor: Name, params_n: usize, fields_n: usize) -> u64 {
        if let Some(fields) = self
            .proof_fields
            .get(&ctor)
            .or_else(|| self.local_proof_fields.get(&ctor))
        {
            let mut mask = 0u64;
            for (i, &is_proof) in fields.iter().enumerate() {
                if is_proof && i < 64 {
                    mask |= 1u64 << i;
                }
            }
            return mask;
        }
        let Some(constant) = self.visible_constant(&ctor) else {
            return 0;
        };
        let total = params_n + fields_n;
        let mut ctx = Vec::with_capacity(total);
        let mut cur = constant.ty;
        for _ in 0..total {
            match self.arena.get(cur) {
                Node::Pi(dom, body) => {
                    ctx.push(dom);
                    cur = body;
                }
                _ => return 0,
            }
        }
        let mut mask = 0u64;
        for i in 0..fields_n.min(64) {
            if self.syntactic_is_prop(ctx[params_n + i], &ctx[..params_n + i]) {
                mask |= 1u64 << i;
            }
        }
        mask
    }

    /// Sound, reduction-free check that `expr` has type `Prop` (`Sort 0`) in
    /// local binder context `ctx` (where `BVar(0)` refers to `ctx.last()`).
    fn syntactic_is_prop(&self, mut expr: ExprId, ctx: &[ExprId]) -> bool {
        use crate::arena::level::Univ;
        // `Π (_ : A), B` lives in `Prop` iff `B` lives in `Prop` (`imax u 0 = 0`).
        let mut extra_ctx: Vec<ExprId> = Vec::new();
        while let Node::Pi(dom, body) = self.arena.get(expr) {
            if extra_ctx.len() >= 32 {
                return false;
            }
            extra_ctx.push(dom);
            expr = body;
        }
        let mut n_args = 0usize;
        let mut head = expr;
        while let Node::App(f, _) = self.arena.get(head) {
            n_args += 1;
            head = f;
        }
        match self.arena.get(head) {
            Node::Const(name, ls) => {
                let Some(constant) = self.visible_constant(&name) else {
                    return false;
                };
                if constant.params.len() != ls.len() {
                    return false;
                }
                let mut ty = constant.ty;
                for _ in 0..n_args {
                    match self.arena.get(ty) {
                        Node::Pi(_, body) => ty = body,
                        _ => return false,
                    }
                }
                let Node::Sort(u) = self.arena.get(ty) else {
                    return false;
                };
                let u = if !constant.params.is_empty() && u.has_param() {
                    let params = &constant.params;
                    let vals = ls.as_slice();
                    u.substitute(&|p| {
                        params
                            .iter()
                            .position(|&q| q == p)
                            .map_or(Univ::param(p), |i| vals[i])
                    })
                } else {
                    u
                };
                u.is_zero()
            }
            Node::Bvar(idx) => {
                let idx = idx as usize;
                let total_ctx = ctx.len() + extra_ctx.len();
                if idx >= total_ctx {
                    return false;
                }
                let pos = total_ctx - 1 - idx;
                let mut ty = if pos < ctx.len() {
                    ctx[pos]
                } else {
                    extra_ctx[pos - ctx.len()]
                };
                for _ in 0..n_args {
                    match self.arena.get(ty) {
                        Node::Pi(_, body) => ty = body,
                        _ => return false,
                    }
                }
                matches!(self.arena.get(ty), Node::Sort(u) if u.is_zero())
            }
            _ => false,
        }
    }

    /// Ensure `proof_fields` is available for constructor `ctor` (computing it
    /// lazily on demand when the inductive was deferred during loading).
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
            self.params.set(&constant.params);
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
            let result = self.check_constant(*name, params, ty, Some(value), false);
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
        let mut tasks = std::mem::take(&mut self.tasks);
        tasks.shrink_to_fit();
        tasks
    }

    /// Prepare for loading about `nodes` expression nodes.
    pub fn reserve_nodes(&mut self, nodes: usize) {
        self.arena.reserve(nodes);
    }

    /// Pre-size declaration maps/vectors to avoid repeated rehashing during load.
    pub fn reserve_decls(&mut self, decls: usize) {
        Arc::make_mut(&mut self.env).reserve(decls);
        self.tasks.reserve(decls);
        crate::arena::interner::advise_huge(self.tasks.spare_capacity_mut());
        Arc::make_mut(&mut self.theorem_values).reserve(decls / 2);
        Arc::make_mut(&mut self.heights).reserve(decls / 4);
    }

    /// Skip hash-consing on the base loading arena (used for large exports
    /// that are already hash-consed by `lean4export` and drop the base index
    /// before parallel checking).
    pub fn disable_arena_index(&mut self) {
        self.arena.disable_index();
    }

    pub(crate) fn set_referenced_names(&mut self, bits: Vec<u64>) {
        self.referenced_names = Some(bits);
    }

    /// Start marking the nodes below `roots` for [`Self::compact_arena`],
    /// while declarations are still being registered: `root` tells for each
    /// name whether some node refers to it.
    pub(crate) fn start_closure(
        &mut self,
        roots: impl FnOnce(&dyn Fn(Name) -> bool, &mut dyn FnMut(ExprId)),
    ) {
        let nodes = self.arena.checkpoint();
        if !self.arena.is_unindexed_base()
            || nodes < crate::arena::interner::compact_min_nodes()
            || self.ndjson_ctx.is_some()
        {
            return;
        }
        let (Some(refs), Some(mut bits)) = (&self.referenced_names, self.long_edge_bits.take()) else {
            return;
        };
        bits.resize(nodes.div_ceil(64), 0);
        roots(
            &|name| {
                let raw = name.raw() as usize;
                refs.get(raw >> 6).is_some_and(|w| w & (1 << (raw & 63)) != 0)
            },
            &mut |e| {
                let index = e.raw() as usize - 1;
                if index < nodes {
                    bits[index >> 6] |= 1 << (index & 63);
                }
            },
        );
        // SAFETY: `closure` is joined before `arena` goes away or is split,
        // and until then nodes are only added after the ones it reads.
        self.closure = Some(unsafe { self.arena.start_closure(bits) });
    }

    pub(crate) fn can_defer_nodes(&self) -> bool {
        self.arena.can_defer()
    }

    pub(crate) fn set_pending_nodes(&mut self, words: Vec<Vec<u64>>) {
        self.arena.set_pending(words);
    }

    pub(crate) fn set_long_edge_bits(&mut self, bits: Vec<u64>) {
        self.long_edge_bits = Some(bits);
    }

    /// Separate persistent expressions (types, unfoldable definitions,
    /// inductives, recursors) into a compact RAM region `[0..p_aligned)` and
    /// proof-only expressions into a file-backed evictable region `[p_aligned..)`
    /// before freezing the seed for parallel checking.
    pub(crate) fn compact_arena(&mut self, tasks: &mut [Task]) {
        let min_nodes = crate::arena::interner::compact_min_nodes();
        let total_exprs = self.arena.checkpoint()
            + self.susz_ctx.as_ref().map_or(0, |c| c.total_proof_exprs());
        // For huge lazy `.susz` inputs (>=80M MAIN nodes, e.g. flt / rh-alpoge),
        // keeping the entire MAIN slab file-backed avoids pinning >1 GB of
        // persistent nodes into non-evictable anonymous RAM and avoids extra
        // re-faults on proof-only lemmas.
        let susz_skip_compact = self.susz_ctx.as_ref().is_some_and(|c| {
            !c.can_remap() || self.arena.checkpoint() >= 80_000_000
        });
        if !self.arena.is_unindexed_base()
            || total_exprs < min_nodes
            || self.arena.checkpoint() < min_nodes
            || susz_skip_compact
            || self.ndjson_ctx.is_some()
        {
            self.referenced_names = None;
            self.long_edge_bits = None;
            self.arena.settle();
            return;
        }
        // Drop redundant loader maps before allocating the remap table to keep
        // peak RSS during compaction below the check budget.
        self.env_len = self.env.len();
        let old_env = std::mem::take(&mut self.env);
        let old_heights = std::mem::take(&mut self.heights);
        let ref_bits = self.referenced_names.take();
        let is_ref = |raw: usize| -> bool {
            match &ref_bits {
                Some(bits) => (bits.get(raw >> 6).copied().unwrap_or(0) & (1u64 << (raw & 63))) != 0,
                None => true,
            }
        };
        let closed = self.closure.take().map(crate::arena::interner::Closure::join);
        let mut roots: Vec<ExprId> = Vec::new();
        if closed.is_none() {
            roots.reserve(self.local_fast.len());
            for (idx, fc) in self.local_fast.iter().enumerate() {
                if fc.ty.is_none() {
                    continue;
                }
                let always = (fc.flags
                    & (FLAG_INDUCTIVE | FLAG_RECURSOR | FLAG_QUOTIENT | FLAG_NATIVE))
                    != 0;
                if always || is_ref(idx) {
                    if let Some(ty) = fc.ty {
                        roots.push(ty);
                    }
                    if let Some(val) = fc.value {
                        roots.push(val);
                    }
                }
            }
            // Keep structure / constructor types and special kernel-recognized
            // constants persistent unconditionally.
            for &name in self
                .structures
                .keys()
                .chain(self.ctor_structures.keys())
            {
                if let Some(fc) = self.local_fast.get(name.raw() as usize) {
                    if let Some(ty) = fc.ty {
                        roots.push(ty);
                    }
                    if let Some(val) = fc.value {
                        roots.push(val);
                    }
                }
            }
            for spec in [
                literal::NAT,
                literal::NAT_ZERO,
                literal::NAT_SUCC,
                literal::STRING,
                "s4:Bools4:true",
                "s4:Bools5:false",
                "s4:Quots2:mk",
                "s4:Quots4:lift",
                "s4:Quots3:ind",
            ] {
                let n = Name::new(spec);
                if let Some(fc) = self.local_fast.get(n.raw() as usize) {
                    if let Some(ty) = fc.ty {
                        roots.push(ty);
                    }
                    if let Some(val) = fc.value {
                        roots.push(val);
                    }
                }
            }
            for rec in self.recursors.values() {
                for &(_, rhs, _) in &rec.rules {
                    roots.push(rhs);
                }
                if let Some(ks) = &rec.k_indices {
                    roots.extend(ks.iter().copied());
                }
            }
            for task in tasks.iter() {
                match &task.kind {
                    TaskKind::Constant { ty, .. } => {
                        if is_ref(task.name.raw() as usize) {
                            roots.push(*ty);
                        }
                    }
                    TaskKind::LazyTheorem(b) => {
                        if is_ref(task.name.raw() as usize) {
                            roots.push(b.1);
                        }
                    }
                    TaskKind::SimpleInductive(s) => {
                        roots.push(s.ty);
                        for &(_, cty, _) in &s.constructors {
                            roots.push(cty);
                        }
                        for r in &s.recursors {
                            roots.push(r.ty);
                            for &(_, rhs, _) in &r.rules {
                                roots.push(rhs);
                            }
                        }
                    }
                }
            }
        }
        drop(ref_bits);
        let pre_long_edges = self.long_edge_bits.take();
        let compact_res = std::thread::scope(|scope| {
            scope.spawn(move || {
                drop(old_env);
                drop(old_heights);
            });
            self.arena.compact_persistent(&roots, pre_long_edges, closed)
        });
        let Some((remap, p, _p_aligned, old_garbage)) = compact_res else {
            self.arena.settle();
            return;
        };
        drop(roots);
        // `old_garbage` has already been evicted via `MADV_DONTNEED`, so
        // unmapping and closing its temporary files adds ~0 RSS and can run on
        // a helper thread while tables are remapped and metadata is filled.
        if let Ok(handle) = std::thread::Builder::new()
            .name("drop-old-arena".into())
            .spawn(move || drop(old_garbage))
        {
            self.pending_drop = Some(handle);
        }
        {
            let map = |e: ExprId| -> ExprId { remap.map_id(e) };
            let map_const = |fc: &mut FastConst| {
                if let Some(ty) = fc.ty.as_mut() {
                    *ty = map(*ty);
                }
                if let Some(val) = fc.value.as_mut() {
                    *val = map(*val);
                }
            };
            let map_task = |task: &mut Task| match &mut task.kind {
                TaskKind::Constant { ty, value, .. } => {
                    *ty = map(*ty);
                    if let Some(v) = value.as_mut() {
                        *v = map(*v);
                    }
                }
                TaskKind::LazyTheorem(b) => {
                    b.1 = map(b.1);
                }
                TaskKind::SimpleInductive(s) => {
                    s.ty = map(s.ty);
                    for (_, cty, _) in &mut s.constructors {
                        *cty = map(*cty);
                    }
                    for r in &mut s.recursors {
                        r.ty = map(r.ty);
                        for (_, rhs, _) in &mut r.rules {
                            *rhs = map(*rhs);
                        }
                    }
                }
            };
            let (map_const, map_task) = (&map_const, &map_task);
            let theorem_values = Arc::make_mut(&mut self.theorem_values);
            std::thread::scope(|scope| {
                const PART: usize = 1 << 18;
                for part in self.local_fast.chunks_mut(PART * 2) {
                    scope.spawn(move || part.iter_mut().for_each(map_const));
                }
                for part in tasks.chunks_mut(PART) {
                    scope.spawn(move || part.iter_mut().for_each(map_task));
                }
                theorem_values.remap_all(map);
            });
            for rec in Arc::make_mut(&mut self.recursors).values_mut() {
                for (_, rhs, _) in &mut rec.rules {
                    *rhs = map(*rhs);
                }
                if let Some(ks) = &mut rec.k_indices {
                    for k in ks.iter_mut() {
                        *k = map(*k);
                    }
                }
            }
            if let Some(ctx) = self.susz_ctx.as_mut() {
                Arc::get_mut(ctx)
                    .expect("unique susz_ctx before seed")
                    .remap_main_exprs(&remap, self.arena.checkpoint() as u32);
            }
            drop(remap);
            self.pending_meta_fill = Some(p);
        }
    }

    /// Freeze everything read so far for checking deferred declarations on
    /// other threads: the arena and the name and level tables become shared
    /// bases (this kernel continues on layers over them).
    pub fn seed(&mut self, threads: usize) -> Seed {
        self.arena.read_flat();
        let pending_fill = self.pending_meta_fill.take();
        {
            let Self { arena, local_fast, deferred_fast_defs, structures, recursors, .. } = self;
            let arena_ref: &Arena = arena;
            std::thread::scope(|scope| {
                if let Some(p) = pending_fill {
                    scope.spawn(move || arena_ref.fill_base_metas_parallel(0, p));
                }
                Self::finalize_fast_const_hints(
                    deferred_fast_defs,
                    local_fast,
                    arena_ref,
                    structures,
                    recursors,
                );
            });
        }
        self.classify_fast_consts();
        if let Some(handle) = self.pending_drop.take() {
            let _ = handle.join();
        }
        let mut arena = std::mem::take(&mut self.arena);
        if arena.checkpoint() > 1 << 22 {
            arena.drop_index();
        }
        if arena.evict_start_ie() == 0 {
            arena.evict_checked_range(524_288, arena.checkpoint());
        }
        let arena = Arc::new(arena);
        self.arena = Arena::overlay(arena.clone());
        let fast_consts = shared_fast_consts(std::mem::take(&mut self.local_fast));
        let env_len = if self.env_len != 0 {
            self.env_len
        } else {
            self.env.len()
        };
        self.env_len = env_len;
        // `fast_consts` is a complete superset of `env` and `heights` for
        // read-only worker checks; drop the redundant tables before spawning
        // workers to cut peak RSS.
        self.env = Arc::default();
        self.heights = Arc::default();
        self.fast_consts = Some(fast_consts.clone());
        let total_exprs = arena.checkpoint()
            + self.susz_ctx.as_ref().map_or(0, |c| c.total_proof_exprs());
        let heap_limit = hc::heap_limit_for(total_exprs, threads) as u32;
        if self.susz_ctx.as_ref().is_none_or(|c| !c.needs_name_interner())
            && self.ndjson_ctx.is_none()
            && arena.checkpoint() >= 1_000_000
        {
            let mut keep_names: Vec<Name> = Vec::with_capacity(
                self.recursors.len() + self.inductives.len() + self.structures.len() + 64,
            );
            keep_names.extend(self.recursors.keys().copied());
            keep_names.extend(self.inductives.iter().copied());
            keep_names.extend(self.structures.keys().copied());
            keep_names.extend(self.ctor_structures.keys().copied());
            for spec in [
                literal::NAT,
                literal::NAT_ZERO,
                literal::NAT_SUCC,
                literal::NAT_REC,
                literal::STRING,
                literal::BYTE_ARRAY,
                literal::BYTE_ARRAY_SIZE,
                literal::BYTE_ARRAY_GET_AS_NAT,
                "s6:Strings6:ofList",
                "s5:Arrays2:mk",
                "s5:UInt8",
                "s5:UInt8s5:ofNat",
                "s4:Char",
                "s4:Chars5:ofNat",
                "s4:Lists3:nil",
                "s4:Lists4:cons",
                "s4:Bools4:true",
                "s4:Bools5:false",
                "s4:Bools3:rec",
                "s4:Quots2:mk",
                "s4:Quots4:lift",
                "s4:Quots3:ind",
                "s2:Eq",
                "s2:Eqs3:rec",
                "s9:Decidables6:decide",
                "s4:True",
                "s5:False",
                "s3:Nats3:add",
                "s3:Nats3:sub",
                "s3:Nats3:mul",
                "s3:Nats3:div",
                "s3:Nats3:mod",
                "s3:Nats3:pow",
                "s3:Nats3:beq",
                "s3:Nats3:ble",
                "s3:Nats3:gcd",
                "s3:Nats4:land",
                "s3:Nats3:lor",
                "s3:Nats3:xor",
                "s3:Nats9:shiftLeft",
                "s3:Nats10:shiftRight",
                "s3:Nats4:pred",
            ] {
                keep_names.push(Name::new(spec));
            }
            crate::arena::name::prune_name_index(&keep_names);
        }
        Seed {
            heap_limit,
            open_limit: hc::open_limit_for(heap_limit, threads),
            arena,
            tables: crate::arena::SharedTables::freeze(),
            env_len,
            fast_consts,
            theorem_values: self.theorem_values.clone(),
            structures: self.structures.clone(),
            ctor_structures: self.ctor_structures.clone(),
            recursors: self.recursors.clone(),
            inductives: self.inductives.clone(),
            inductive_infos: self.inductive_infos.clone(),
            quotients: self.quotients.clone(),
            proof_fields: self.proof_fields.clone(),
            unsafe_constants: self.unsafe_constants.clone(),
            partial_constants: self.partial_constants.clone(),
            canonical_nat: self.canonical_nat,
            verified_nat_ops: self.verified_nat_ops,
            format_v32: self.format_v32,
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
        // The replacement kernel starts with a fresh overlay at `session_start`,
        // so invalidate any cached values/masks referencing overlay `ExprId`s.
        self.clear_hc_above(self.session_start);
        HcStorage(std::mem::take(&mut self.hc))
    }

    /// Check with the memory of a kernel this one replaces.
    pub(crate) fn reuse_hc_storage(&mut self, storage: HcStorage) {
        self.hc = hc::Hc::reuse(storage.0);
        self.hc.set_overlay_floor(self.session_start);
    }

    /// A kernel for checking deferred declarations on this thread, in a
    /// session (`session`).
    pub fn from_seed(seed: &Seed, recursion_limit: Option<usize>) -> Self {
        seed.tables.adopt();
        let session_start = seed.arena.checkpoint();
        let mut hc = hc::Hc::with_limits(seed.heap_limit, seed.open_limit);
        hc.set_overlay_floor(session_start);
        Self {
            session: session_nodes() > 0,
            session_start,
            arena: Arena::overlay(seed.arena.clone()),
            env_len: seed.env_len,
            fast_consts: Some(seed.fast_consts.clone()),
            theorem_values: seed.theorem_values.clone(),
            structures: seed.structures.clone(),
            ctor_structures: seed.ctor_structures.clone(),
            recursors: seed.recursors.clone(),
            inductives: seed.inductives.clone(),
            inductive_infos: seed.inductive_infos.clone(),
            quotients: seed.quotients.clone(),
            proof_fields: seed.proof_fields.clone(),
            unsafe_constants: seed.unsafe_constants.clone(),
            partial_constants: seed.partial_constants.clone(),
            canonical_nat: seed.canonical_nat,
            verified_nat_ops: seed.verified_nat_ops,
            format_v32: seed.format_v32,
            fuel_limit: seed.fuel_limit,
            susz_ctx: seed.susz_ctx.clone(),
            ndjson_ctx: seed.ndjson_ctx.clone(),
            recursion_limit,
            hc,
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
            TaskKind::LazyTheorem(_) => ("thm", "decode"),
            TaskKind::Constant { value, flags, .. } => {
                let theorem = (flags & TASK_THEOREM) != 0;
                let allow_unsafe = (flags & TASK_UNSAFE) != 0;
                let allow_partial = (flags & TASK_PARTIAL) != 0;
                let kind = if theorem { "thm" } else if allow_unsafe { "unsafe" }
                    else if allow_partial { "partial" } else if value.is_none() { "axiom" }
                    else if self.raw_constant(&task.name).is_some_and(|c| c.value.is_some()) { "def" }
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
            TaskKind::LazyTheorem(boxed) => {
                let (params, ty, block) = &**boxed;
                self.order_limit = Some(task.order);
                if self.session {
                    let value = Some(self.decode_lazy(*block)?);
                    let result = self.check_constant(task.name, *params, *ty, value, true);
                    if self.checkpoint() - self.session_start > session_nodes() {
                        self.end_session();
                    }
                    return result;
                }
                let checkpoint = self.checkpoint();
                let value = match self.decode_lazy(*block) {
                    Ok(v) => Some(v),
                    Err(err) => {
                        self.discard_temporary(checkpoint);
                        return Err(err);
                    }
                };
                let result = self.check_constant(task.name, *params, *ty, value, true);
                self.discard_temporary(checkpoint);
                result
            }
            TaskKind::Constant {
                params,
                ty,
                value,
                flags,
            } => {
                let theorem = (flags & TASK_THEOREM) != 0;
                let allow_unsafe = (flags & TASK_UNSAFE) != 0;
                let allow_partial = (flags & TASK_PARTIAL) != 0;
                if allow_unsafe || allow_partial {
                    let saved_session = self.session;
                    let checkpoint = self.checkpoint();
                    self.session = false;
                    self.allow_unsafe = allow_unsafe;
                    self.allow_partial = allow_partial;
                    // Type is checked before `name` is visible; value may reference
                    // `name` itself (for `partial` self-recursion).
                    self.order_limit = Some(task.order);
                    let mut result = self.check_constant(task.name, *params, *ty, None, false);
                    if result.is_ok()
                        && let Some(val) = *value
                    {
                        self.order_limit = Some(task.order + 1);
                        result = self.check_constant(task.name, *params, *ty, Some(val), false);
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
                    let result =
                        self.check_constant(task.name, *params, *ty, *value, theorem);
                    if self.checkpoint() - self.session_start > session_nodes() {
                        self.end_session();
                    }
                    return result;
                }
                let checkpoint = self.checkpoint();
                let result = self.check_constant(task.name, *params, *ty, *value, theorem);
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
        let now = self.arena.checkpoint();
        if now > floor {
            // On small sequential inputs, an inductive/quot declaration often
            // adds only a handful of temporary nodes during registration. Keep
            // those few nodes rather than truncating and wiping the entire
            // hash-consed heap after every inductive.
            if self.hc_high > floor && now - floor < 4096 && now < 262_144 {
                return;
            }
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
        let now = self.arena.checkpoint();
        if now <= checkpoint {
            return;
        }
        // `SimpleInductive` checks add only ~200-500 safe nodes to the worker
        // overlay and invoke `hc` on them; keep small overlay additions rather
        // than truncating and wiping the entire hash-consed heap on every
        // inductive declaration.
        if self.hc_high > checkpoint
            && now - checkpoint < 4096
            && now.saturating_sub(self.session_start) < 65_536
        {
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

    /// Drop the main-thread hash-consed heap before spawning parallel workers.
    pub(crate) fn release_hc(&mut self) {
        self.hc = hc::Hc::with_limit(4096);
        self.hc_high = 0;
        self.fast_eval = None;
        self.fast_eval_open = None;
    }

    /// Forget the hash-consed heap if its values may refer to nodes at or
    /// above `floor`, which a truncation to `floor` frees for reuse.
    fn clear_hc_above(&mut self, floor: usize) {
        self.hc.clear_free_above(floor);
        if self.hc_high > floor {
            if floor >= self.hc.overlay_floor() {
                self.hc.clear_tier1_above(floor);
                self.hc_high = floor;
            } else {
                self.hc.clear("truncate");
                self.hc_high = 0;
            }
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

/// Nodes a checking session may create before it starts over.
#[inline(always)]
const fn session_nodes() -> usize {
    32_768
}

/// Whether a term has neither loose bound variables nor locals, so that
/// facts about it do not depend on a context.
impl Kernel {
    #[inline]
    pub(super) fn closed(&self, id: ExprId) -> bool {
        self.arena.highest_bvar(id).is_none() && self.arena.highest_local(id).is_none()
    }
}

#[inline(always)]
const fn skip_checks() -> bool {
    false
}

/// The fast path's counts, if asked for.
pub(crate) fn fp_statistics() -> Option<String> {
    hc::fp::report()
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
