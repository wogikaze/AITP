//! Fast iterative closed-Boolean evaluator with optimizing flat IR compiler,
//! unboxed small-`Nat`/`Bool`/`Erased` handles, exact 2-space copying nursery
//! GC, sound proof/parameter erasure, and pure small-data function memoization.
//!
//! Invoked for closed `Bool` reflection goals (`decide ... = true/false`) and
//! closed `Nat` computations from both `hc` and the substitution kernel. It applies only Lean 4's
//! kernel reduction rules (β, δ on definitions, ι on constructors/literals, ζ,
//! structure projections, quotient reduction, and native `Nat` operations),
//! never unfolds theorems, and bails (`None`) on any stuck term, erased value
//! force, or budget limit so callers fall back safely.

use super::{
    Kernel,
    natural::{NatId, NatOp, NatOutcome, NatStore, NatValue, arithmetic},
};
use crate::{
    arena::{
        expr::{ExprId, Node},
        name::Name,
    },
    hash::HashMap,
};
use std::rc::Rc;

const BOOL_TRUE: &str = "s4:Bools4:true";
const BOOL_FALSE: &str = "s4:Bools5:false";
const BOOL_REC: &str = "s4:Bools3:rec";
const NAT_ZERO: &str = super::literal::NAT_ZERO;
const NAT_SUCC: &str = super::literal::NAT_SUCC;
const NAT_REC: &str = super::literal::NAT_REC;
const LIST_NIL: &str = "s4:Lists3:nil";
const LIST_CONS: &str = "s4:Lists4:cons";
const LIST_REC: &str = "s4:Lists3:rec";
const QUOT_MK: &str = "s4:Quots2:mk";
const QUOT_LIFT: &str = "s4:Quots4:lift";
const QUOT_IND: &str = "s4:Quots3:ind";

/// Nursery GC trigger thresholds (~1.6 MiB nodes + ~0.8 MiB args per half-space).
/// Every worker has one: on reachability, twice as much saves 2 % of the
/// instructions for 11 MiB.
const GC_NODE_LIMIT: usize = 100_000;

fn fast_eval_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("AITP_FAST_EVAL").map_or(true, |v| v != "0"))
}

#[inline(always)]
const fn gc_node_limit() -> usize {
    GC_NODE_LIMIT
}

/// Step limit for a single closed-Boolean evaluation.
const FAST_STEP_LIMIT: u64 = 100_000_000;
const MAX_FRAME_DEPTH: usize = 1 << 22;

/// Compile-time inlining & IR size budgets (prevents exponential blowup).
const MAX_INLINE_SIZE: usize = 48;
const MAX_INLINE_DEPTH: u8 = 16;
const MAX_IR_NODES: usize = 200_000;
/// IR nodes an open disproof may add to the compiler (see `fast_eval_disprove_open`).
const OPEN_IR_BUDGET: usize = 16_384;

// ---------------------------------------------------------------------------
// Tagged 32-bit value handles (unboxed small Nat / Bool / Erased + heap ptrs)

/// Bit 31 == 0: index into `Heap::nodes`.
/// Bit 31 == 1, Bit 30 == 0: unboxed `Nat` in `0..SMALL_NAT_LIMIT` (`2^30`).
/// Bit 31 == 1, Bit 30 == 1: special immediate (`ERASED`, `BOOL_TRUE`,
/// `BOOL_FALSE`, `STUCK`, neutral head tags, or `Local(id)`).
const H_IMM_BIT: u32 = 0x8000_0000;
const H_SPECIAL_MASK: u32 = 0xC000_0000;
const SMALL_NAT_LIMIT: u32 = 1 << 30;
const H_LOCAL_BASE: u32 = 0xC000_0000;
const H_LOCAL_MAX: u32 = 0x2000_0000;
/// `0xE000_0000 | id` (`id < 0x1000_0000`): `Nat.rec` directly blocked on `Local(id)`.
const H_NAT_REC_LOCAL_BASE: u32 = 0xE000_0000;
const H_NAT_REC_LOCAL_MAX: u32 = 0x1000_0000;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct H(u32);

impl H {
    const ERASED: H = H(0xFFFF_FFFF);
    const BOOL_TRUE: H = H(0xFFFF_FFFE);
    const BOOL_FALSE: H = H(0xFFFF_FFFD);
    const STUCK: H = H(0xFFFF_FFFC);
    /// Irreducible neutral `Bool.rec` blocked on a local/opaque-neutral major.
    const NEUTRAL_BOOL_REC: H = H(0xFFFF_FFFB);
    /// Irreducible neutral `Nat.rec` blocked on a local/opaque-neutral major.
    const NEUTRAL_NAT_REC: H = H(0xFFFF_FFFA);
    /// Irreducible neutral `List.rec` blocked on a local/opaque-neutral major.
    const NEUTRAL_LIST_REC: H = H(0xFFFF_FFF9);
    /// Irreducible neutral `Proj` of a stuck recursor/local (applied to 0+ args).
    const NEUTRAL_PROJ: H = H(0xFFFF_FFF8);
    /// Irreducible neutral `Decidable.rec` blocked on a non-`Prop` neutral major.
    const NEUTRAL_DECIDABLE_REC: H = H(0xFFFF_FFF7);
    /// Opaque theorem/axiom value (never unfolded by Lean's kernel; excluded
    /// from `is_local_neutral()` so a `Prop` proof cannot trigger non-Prop
    /// neutral elimination).
    const NEUTRAL_OPAQUE: H = H(0xFFFF_FFF6);

    #[inline(always)]
    const fn is_imm(self) -> bool {
        (self.0 & H_IMM_BIT) != 0
    }

    #[inline(always)]
    const fn local(id: u32) -> Self {
        debug_assert!(id < H_LOCAL_MAX);
        H(H_LOCAL_BASE | id)
    }

    #[inline(always)]
    const fn as_local(self) -> Option<u32> {
        if self.0 >= H_LOCAL_BASE && self.0 < H_LOCAL_BASE + H_LOCAL_MAX {
            Some(self.0 - H_LOCAL_BASE)
        } else {
            None
        }
    }

    #[inline(always)]
    const fn neutral_nat_rec_for(major: H) -> Self {
        if let Some(id) = major.as_local()
            && id < H_NAT_REC_LOCAL_MAX
        {
            H(H_NAT_REC_LOCAL_BASE | id)
        } else {
            Self::NEUTRAL_NAT_REC
        }
    }

    #[inline(always)]
    const fn as_nat_rec_local(self) -> Option<u32> {
        if self.0 >= H_NAT_REC_LOCAL_BASE && self.0 < H_NAT_REC_LOCAL_BASE + H_NAT_REC_LOCAL_MAX {
            Some(self.0 - H_NAT_REC_LOCAL_BASE)
        } else {
            None
        }
    }

    /// True iff `self` is a provably irreducible non-`Prop` neutral term (free
    /// `Local`, stuck `Proj`, or stuck `Bool.rec` / `Nat.rec` / `List.rec`),
    /// so it can never reduce to a canonical constructor. Excludes
    /// `NEUTRAL_OPAQUE` so opaque `Prop` theorems cannot masquerade as
    /// non-reducible values under proof irrelevance.
    #[inline(always)]
    const fn is_local_neutral(self) -> bool {
        (self.0 >= H_LOCAL_BASE && self.0 < H_NAT_REC_LOCAL_BASE + H_NAT_REC_LOCAL_MAX)
            || (self.0 >= Self::NEUTRAL_DECIDABLE_REC.0 && self.0 <= Self::NEUTRAL_BOOL_REC.0)
    }

    #[inline(always)]
    const fn small_nat(n: u32) -> Self {
        debug_assert!(n < SMALL_NAT_LIMIT);
        H(H_IMM_BIT | n)
    }

    #[inline(always)]
    const fn as_small_nat(self) -> Option<u32> {
        if (self.0 & H_SPECIAL_MASK) == H_IMM_BIT {
            Some(self.0 & !H_IMM_BIT)
        } else {
            None
        }
    }

    #[inline(always)]
    const fn from_bool(b: bool) -> Self {
        if b { Self::BOOL_TRUE } else { Self::BOOL_FALSE }
    }

    #[inline(always)]
    const fn as_bool(self) -> Option<bool> {
        if self.0 == Self::BOOL_TRUE.0 {
            Some(true)
        } else if self.0 == Self::BOOL_FALSE.0 {
            Some(false)
        } else {
            None
        }
    }
}

/// Index into `Compiler::ir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct IrId(u32);

// ---------------------------------------------------------------------------
// Compiled & optimized flat IR (built lazily per ExprId & Name)

#[derive(Clone, Copy)]
enum Ir {
    Erased,
    Bvar(u16),
    SmallNat(u32),
    Nat(NatId),
    Bool(bool),
    Const(u32),
    App {
        head: IrId,
        args_start: u32,
        args_len: u16,
    },
    Lam {
        arity: u16,
        body: IrId,
        /// Number of free de Bruijn variables needed from the enclosing env.
        capture: u16,
    },
    Let {
        val: IrId,
        body: IrId,
    },
    Proj {
        ctor_def: u32,
        num_params: u16,
        num_fields: u16,
        field_idx: u16,
        target: IrId,
    },
    /// Specialized `Bool.rec` branch evaluated directly in the current env.
    IfBool {
        cond: IrId,
        on_false: IrId,
        on_true: IrId,
    },
    /// Specialized non-recursive `Nat.casesOn`: if `target == 0` evaluates
    /// `on_zero`, else pushes `pred` onto `cur_env` (`Bvar(0)`) and evaluates
    /// `on_succ`.
    CaseNat {
        target: IrId,
        on_zero: IrId,
        on_succ: IrId,
    },
    /// Specialized non-recursive `List.casesOn` / `List.rec`: if `target` is
    /// `List.nil` evaluates `on_nil`, else pushes `hd` (`Bvar(1)`) and `tl`
    /// (`Bvar(0)`) onto `cur_env` and evaluates `on_cons`.
    CaseList {
        target: IrId,
        on_nil: IrId,
        on_cons: IrId,
    },
    /// Specialized saturated binary native `Nat` operation.
    Native2 {
        op: NatOp,
        a: IrId,
        b: IrId,
    },
    /// `λ x_0 ... x_{arity-1} => Bvar(outer_var + arity) a_0 ... a_{arity-1}`
    /// where each `a_j` is either `x_j` or `Stuck`/`Erased` (bit `j` set in
    /// `drop_mask`). Collapses to the target `Clo` at runtime when the target
    /// does not reference any parameter in `drop_mask`, eliminating O(n^2)
    /// proof-wrapper chains (e.g. `Nat.decidableBallLT`).
    EtaWrap {
        arity: u16,
        outer_var: u16,
        drop_mask: u64,
        fallback_lam: IrId,
    },
    /// Free local variable preserved for open-term neutral disproof.
    Local(u32),
    Stuck,
}

enum DefKind {
    Unresolved(Name),
    /// Cycle guard while resolving/optimizing a recursive definition.
    Resolving,
    Def {
        arity: u16,
        body: IrId,
        /// Bit `i` (0..64) set iff parameter `i` (0 = outermost) is referenced
        /// by some `Bvar` in `body`.
        used_mask: u64,
        /// Safe to memoize on small pure data arguments (level-free `def` with
        /// `1 <= arity <= 4`).
        pure_memo: bool,
        /// Remaining consecutive non-small-argument calls before `pure_memo`
        /// backs off for this definition (`0` = disabled).
        memo_budget: u8,
        /// Small non-recursive definition eligible for compile-time inlining.
        inline_ok: bool,
    },
    Ctor {
        num_params: u16,
        num_fields: u16,
        proof_mask: u64,
    },
    Rec {
        before: u16,
        major_at: u16,
        ctor_params: u16,
        is_nat_rec: bool,
        is_bool_rec: bool,
        is_list_rec: bool,
        is_decidable_rec: bool,
        /// For a K-like recursor (`Eq.rec`): its constructor's indices,
        /// compiled over the parameters (`Bvar(0)` is the last parameter).
        k_indices: Option<Rc<[IrId]>>,
        /// For a non-`Prop` 1-constructor structure recursor (`PSigma.rec`,
        /// `Prod.rec`, `Subtype.rec`, etc.) where structure-eta applies
        /// unconditionally: pre-compiled `Proj(ctor, i, Bvar(0))` IRs so a
        /// non-constructor major (e.g. an opaque theorem returning `PSigma`)
        /// still reduces lazily without forcing unused fields.
        struct_eta_projs: Option<Rc<[IrId]>>,
        /// Bit `i` (0..64) set iff argument `i` (0..=major_at) is referenced by
        /// any rule or is the major premise.
        used_mask: u64,
        rules: Vec<(u32, u16, IrId)>,
    },
    Native(NatOp),
    Quot {
        arity: u16,
        fn_idx: u16,
    },
    QuotMk,
    /// Visible constant with no definition body (theorem, axiom, opaque, or
    /// inductive type): never unfolded by Lean's kernel.
    Opaque,
    Stuck,
}

/// Per-node analysis results. The constructor flag fits in the mask's padding.
#[derive(Default, Clone, Copy)]
struct IrAnalysis {
    arity: u16,
    used_mask: u64,
    cheap_ctor: bool,
    /// Whether the node leaves out what tells its term from others: it holds
    /// a `Stuck` part (every type is one), or a constant with universe
    /// levels.
    lossy: bool,
}

struct Compiler {
    defs: Vec<DefKind>,
    def_names: Vec<Name>,
    def_ids: HashMap<Name, u32>,
    ir: Vec<Ir>,
    ir_args: Vec<IrId>,
    expr_cache: HashMap<ExprId, IrId>,
    /// Compiled string literals by content. Unlike `expr_cache`, kept until
    /// the compiler is reset: a literal compiles to a node per character,
    /// and compiling it again on every evaluation would soon fill the IR.
    strings: HashMap<Box<str>, IrId>,
    opt_cache: HashMap<IrId, IrId>,
    /// Capture depth (`highest_bvar + 1`) for each IR node. Exact: a
    /// variable too deep for it is compiled to `Stuck` (`push_ir`).
    ir_capture: Vec<u16>,
    analysis: Vec<IrAnalysis>,
    /// Cached `(depth_plus_1, free_bvar_mask)` per `IrId` for `extract_closed_key`.
    ir_free: Vec<(u16, u64)>,
    /// Active recursive resolutions (prevents caching incomplete optimizations).
    resolving_depth: u32,
    /// When true (only in `fast_eval_disprove_open`), preserve constructor proof
    /// fields so opaque theorem proofs (e.g. `WellFounded`) propagate as
    /// `NEUTRAL_OPAQUE` rather than `ERASED`.
    keep_proof_fields: bool,
    bool_true_def: u32,
    bool_false_def: u32,
    bool_rec_def: u32,
    nat_zero_def: u32,
    nat_succ_def: u32,
    list_nil_def: u32,
    list_cons_def: u32,
    quot_mk_def: u32,
    erased_ir: IrId,
    bool_true_ir: IrId,
    bool_false_ir: IrId,
    stuck_ir: IrId,
    /// Lazily compiled real Lean bodies for `NatOp` constants, used only when
    /// open-term neutral disproof passes a neutral/local argument to a native op.
    native_fallbacks: [Option<Option<(u16, IrId)>>; 16],
    /// Compilation stops (compiling to `Stuck`) once `ir` reaches this
    /// length: `MAX_IR_NODES`, or less for a budgeted open disproof.
    ir_limit: usize,
    /// A budgeted compilation ran out: compiled definitions may contain
    /// `Stuck` parts, so the next evaluation starts from a fresh compiler.
    ir_exhausted: bool,
}

impl Compiler {
    fn new() -> Self {
        let mut c = Self {
            defs: Vec::new(),
            def_names: Vec::new(),
            def_ids: HashMap::default(),
            ir: Vec::with_capacity(1024),
            ir_args: Vec::with_capacity(2048),
            expr_cache: HashMap::default(),
            strings: HashMap::default(),
            opt_cache: HashMap::default(),
            ir_capture: Vec::with_capacity(1024),
            analysis: Vec::with_capacity(1024),
            ir_free: Vec::with_capacity(1024),
            resolving_depth: 0,
            keep_proof_fields: false,
            bool_true_def: 0,
            bool_false_def: 0,
            bool_rec_def: 0,
            nat_zero_def: 0,
            nat_succ_def: 0,
            list_nil_def: 0,
            list_cons_def: 0,
            quot_mk_def: 0,
            erased_ir: IrId(0),
            bool_true_ir: IrId(0),
            bool_false_ir: IrId(0),
            stuck_ir: IrId(0),
            native_fallbacks: [None; 16],
            ir_limit: MAX_IR_NODES,
            ir_exhausted: false,
        };
        c.bool_true_def = c.intern_def(Name::new(BOOL_TRUE));
        c.bool_false_def = c.intern_def(Name::new(BOOL_FALSE));
        c.bool_rec_def = c.intern_def(Name::new(BOOL_REC));
        c.nat_zero_def = c.intern_def(Name::new(NAT_ZERO));
        c.nat_succ_def = c.intern_def(Name::new(NAT_SUCC));
        c.list_nil_def = c.intern_def(Name::new(LIST_NIL));
        c.list_cons_def = c.intern_def(Name::new(LIST_CONS));
        c.quot_mk_def = c.intern_def(Name::new(QUOT_MK));
        c.erased_ir = c.push_ir_raw(Ir::Erased, 0);
        c.bool_true_ir = c.push_ir_raw(Ir::Bool(true), 0);
        c.bool_false_ir = c.push_ir_raw(Ir::Bool(false), 0);
        c.stuck_ir = c.push_ir_raw(Ir::Stuck, 0);
        c.analysis[c.stuck_ir.0 as usize].lossy = true;
        c
    }

    fn intern_def(&mut self, name: Name) -> u32 {
        if let Some(&id) = self.def_ids.get(&name) {
            return id;
        }
        let id = self.defs.len() as u32;
        self.defs.push(DefKind::Unresolved(name));
        self.def_names.push(name);
        self.def_ids.insert(name, id);
        id
    }

    #[inline]
    fn push_ir_raw(&mut self, node: Ir, capture: u16) -> IrId {
        let id = IrId(self.ir.len() as u32);
        self.ir.push(node);
        self.ir_capture.push(capture);
        self.analysis.push(IrAnalysis::default());
        self.ir_free.push((0, 0));
        id
    }

    /// Bitmask of outer `Bvar` indices (`0..63`, bit 63 = overflow) referenced
    /// by `id` when evaluated under `depth` extra local binders.
    fn free_bvars(&mut self, id: IrId, depth: u16) -> u64 {
        const OVERFLOW: u64 = 1u64 << 63;
        fn walk(c: &Compiler, id: IrId, depth: u32, mask: &mut u64) {
            match c.ir[id.0 as usize] {
                Ir::Bvar(idx) => {
                    let idx = u32::from(idx);
                    if idx >= depth {
                        let outer = idx - depth;
                        if outer < 63 {
                            *mask |= 1u64 << outer;
                        } else {
                            *mask |= OVERFLOW;
                        }
                    }
                }
                Ir::App {
                    head,
                    args_start,
                    args_len,
                } => {
                    walk(c, head, depth, mask);
                    let s = args_start as usize;
                    for i in 0..args_len as usize {
                        walk(c, c.ir_args[s + i], depth, mask);
                    }
                }
                Ir::Lam {
                    arity: lam_arity,
                    body,
                    ..
                } => walk(c, body, depth + u32::from(lam_arity), mask),
                Ir::Let { val, body } => {
                    walk(c, val, depth, mask);
                    walk(c, body, depth + 1, mask);
                }
                Ir::Proj { target, .. } => walk(c, target, depth, mask),
                Ir::IfBool {
                    cond,
                    on_false,
                    on_true,
                } => {
                    walk(c, cond, depth, mask);
                    walk(c, on_false, depth, mask);
                    walk(c, on_true, depth, mask);
                }
                Ir::CaseNat {
                    target,
                    on_zero,
                    on_succ,
                } => {
                    walk(c, target, depth, mask);
                    walk(c, on_zero, depth, mask);
                    walk(c, on_succ, depth + 1, mask);
                }
                Ir::CaseList {
                    target,
                    on_nil,
                    on_cons,
                } => {
                    walk(c, target, depth, mask);
                    walk(c, on_nil, depth, mask);
                    walk(c, on_cons, depth + 2, mask);
                }
                Ir::Native2 { a, b, .. } => {
                    walk(c, a, depth, mask);
                    walk(c, b, depth, mask);
                }
                Ir::EtaWrap { fallback_lam, .. } => walk(c, fallback_lam, depth, mask),
                Ir::Erased
                | Ir::SmallNat(_)
                | Ir::Nat(_)
                | Ir::Bool(_)
                | Ir::Const(_)
                | Ir::Local(_)
                | Ir::Stuck => {}
            }
        }
        let idx = id.0 as usize;
        // 0 marks an empty entry; the largest depth has no tag.
        let tag = depth.wrapping_add(1);
        let (cached_tag, cached_mask) = self.ir_free[idx];
        if cached_tag == tag && tag != 0 {
            return cached_mask;
        }
        let mut mask = 0u64;
        walk(self, id, u32::from(depth), &mut mask);
        if cached_tag == 0 && tag != 0 {
            self.ir_free[idx] = (tag, mask);
        }
        mask
    }

    #[inline(always)]
    fn clo_used_mask(&mut self, body: IrId, arity: u16) -> u64 {
        let idx = body.0 as usize;
        let cached = self.analysis[idx];
        if cached.arity == arity {
            return cached.used_mask;
        }
        let mask = self.used_params(body, arity);
        if cached.arity == 0 && arity != 0 {
            self.analysis[idx].arity = arity;
            self.analysis[idx].used_mask = mask;
        }
        mask
    }

    /// Push an IR node, computing its exact capture depth bottom-up from children.
    fn push_ir(&mut self, mut node: Ir) -> IrId {
        let cap = match node {
            Ir::Erased => return self.erased_ir,
            Ir::Bool(true) => return self.bool_true_ir,
            Ir::Bool(false) => return self.bool_false_ir,
            Ir::Stuck => return self.stuck_ir,
            _ if self.ir.len() >= self.ir_limit => return self.stuck_ir,
            // Its capture depth would not fit.
            Ir::Bvar(u16::MAX) | Ir::EtaWrap { outer_var: u16::MAX, .. } => return self.stuck_ir,
            Ir::SmallNat(_) | Ir::Nat(_) | Ir::Const(_) | Ir::Local(_) => 0,
            Ir::Bvar(idx) => idx + 1,
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                let mut c = self.ir_capture[head.0 as usize];
                let s = args_start as usize;
                for i in 0..args_len as usize {
                    c = c.max(self.ir_capture[self.ir_args[s + i].0 as usize]);
                }
                c
            }
            Ir::Lam {
                arity,
                body,
                ref mut capture,
            } => {
                let c = self.ir_capture[body.0 as usize].saturating_sub(arity);
                *capture = c;
                c
            }
            Ir::Let { val, body } => {
                let cv = self.ir_capture[val.0 as usize];
                let cb = self.ir_capture[body.0 as usize].saturating_sub(1);
                cv.max(cb)
            }
            Ir::Proj { target, .. } => self.ir_capture[target.0 as usize],
            Ir::IfBool {
                cond,
                on_false,
                on_true,
            } => self.ir_capture[cond.0 as usize]
                .max(self.ir_capture[on_false.0 as usize])
                .max(self.ir_capture[on_true.0 as usize]),
            Ir::CaseNat {
                target,
                on_zero,
                on_succ,
            } => self.ir_capture[target.0 as usize]
                .max(self.ir_capture[on_zero.0 as usize])
                .max(self.ir_capture[on_succ.0 as usize].saturating_sub(1)),
            Ir::CaseList {
                target,
                on_nil,
                on_cons,
            } => self.ir_capture[target.0 as usize]
                .max(self.ir_capture[on_nil.0 as usize])
                .max(self.ir_capture[on_cons.0 as usize].saturating_sub(2)),
            Ir::Native2 { a, b, .. } => {
                self.ir_capture[a.0 as usize].max(self.ir_capture[b.0 as usize])
            }
            Ir::EtaWrap { outer_var, .. } => outer_var + 1,
        };
        let lossy = self.has_lossy_child(node);
        let id = self.push_ir_raw(node, cap);
        self.analysis[id.0 as usize].lossy = lossy;
        id
    }

    #[inline]
    fn is_lossy(&self, id: IrId) -> bool {
        self.analysis[id.0 as usize].lossy
    }

    #[inline]
    fn has_lossy_child(&self, node: Ir) -> bool {
        match node {
            Ir::Erased
            | Ir::Bvar(_)
            | Ir::SmallNat(_)
            | Ir::Nat(_)
            | Ir::Bool(_)
            | Ir::Const(_)
            | Ir::Local(_) => false,
            Ir::Stuck => true,
            Ir::App { head, args_start, args_len } => {
                let s = args_start as usize;
                self.is_lossy(head)
                    || self.ir_args[s..s + args_len as usize].iter().any(|&a| self.is_lossy(a))
            }
            Ir::Lam { body: a, .. }
            | Ir::Proj { target: a, .. }
            | Ir::EtaWrap { fallback_lam: a, .. } => self.is_lossy(a),
            Ir::Let { val: a, body: b } | Ir::Native2 { a, b, .. } => {
                self.is_lossy(a) || self.is_lossy(b)
            }
            Ir::IfBool { cond: a, on_false: b, on_true: c }
            | Ir::CaseNat { target: a, on_zero: b, on_succ: c }
            | Ir::CaseList { target: a, on_nil: b, on_cons: c } => {
                self.is_lossy(a) || self.is_lossy(b) || self.is_lossy(c)
            }
        }
    }

    fn push_app(&mut self, head: IrId, args: &[IrId]) -> IrId {
        if args.is_empty() {
            return head;
        }
        if self.ir.len() >= self.ir_limit {
            return self.stuck_ir;
        }
        let Ok(len) = u16::try_from(args.len()) else {
            return self.push_ir(Ir::Stuck);
        };
        let start = self.ir_args.len() as u32;
        self.ir_args.extend_from_slice(args);
        self.push_ir(Ir::App {
            head,
            args_start: start,
            args_len: len,
        })
    }

    /// Count IR nodes up to `limit` (for inlining eligibility).
    fn ir_size(&self, id: IrId, limit: usize) -> usize {
        fn walk(c: &Compiler, id: IrId, count: &mut usize, limit: usize) {
            if *count > limit {
                return;
            }
            *count += 1;
            match c.ir[id.0 as usize] {
                Ir::App {
                    head,
                    args_start,
                    args_len,
                } => {
                    walk(c, head, count, limit);
                    let s = args_start as usize;
                    for i in 0..args_len as usize {
                        walk(c, c.ir_args[s + i], count, limit);
                    }
                }
                Ir::Lam { body, .. } => walk(c, body, count, limit),
                Ir::Let { val, body } => {
                    walk(c, val, count, limit);
                    walk(c, body, count, limit);
                }
                Ir::Proj { target, .. } => walk(c, target, count, limit),
                Ir::IfBool {
                    cond,
                    on_false,
                    on_true,
                } => {
                    walk(c, cond, count, limit);
                    walk(c, on_false, count, limit);
                    walk(c, on_true, count, limit);
                }
                Ir::CaseNat {
                    target,
                    on_zero,
                    on_succ,
                } => {
                    walk(c, target, count, limit);
                    walk(c, on_zero, count, limit);
                    walk(c, on_succ, count, limit);
                }
                Ir::CaseList {
                    target,
                    on_nil,
                    on_cons,
                } => {
                    walk(c, target, count, limit);
                    walk(c, on_nil, count, limit);
                    walk(c, on_cons, count, limit);
                }
                Ir::Native2 { a, b, .. } => {
                    walk(c, a, count, limit);
                    walk(c, b, count, limit);
                }
                Ir::EtaWrap { .. } => {
                    *count += 1;
                }
                Ir::Erased
                | Ir::Bvar(_)
                | Ir::SmallNat(_)
                | Ir::Nat(_)
                | Ir::Bool(_)
                | Ir::Const(_)
                | Ir::Local(_)
                | Ir::Stuck => {}
            }
        }
        let mut count = 0;
        walk(self, id, &mut count, limit);
        count
    }

    /// Compute a bitmask of which parameters `0..arity` (0 = outermost, i.e.
    /// de Bruijn index `arity - 1` at `depth == 0`) are referenced in `ir`.
    fn used_params(&self, ir: IrId, arity: u16) -> u64 {
        fn walk(c: &Compiler, id: IrId, arity: u32, depth: u32, mask: &mut u64) {
            // All variables below this node are bound by inner binders.
            if u32::from(c.ir_capture[id.0 as usize]) <= depth {
                return;
            }
            match c.ir[id.0 as usize] {
                Ir::Bvar(idx) => {
                    let i = u32::from(idx);
                    if i >= depth {
                        let free = i - depth;
                        if free < arity {
                            let param = arity - 1 - free;
                            if param < 64 {
                                *mask |= 1u64 << param;
                            }
                        }
                    }
                }
                Ir::App {
                    head,
                    args_start,
                    args_len,
                } => {
                    walk(c, head, arity, depth, mask);
                    let start = args_start as usize;
                    for i in 0..args_len as usize {
                        walk(c, c.ir_args[start + i], arity, depth, mask);
                    }
                }
                Ir::Lam {
                    arity: lam_arity,
                    body,
                    ..
                } => {
                    walk(c, body, arity, depth + u32::from(lam_arity), mask);
                }
                Ir::Let { val, body } => {
                    walk(c, val, arity, depth, mask);
                    walk(c, body, arity, depth + 1, mask);
                }
                Ir::Proj { target, .. } => walk(c, target, arity, depth, mask),
                Ir::IfBool {
                    cond,
                    on_false,
                    on_true,
                } => {
                    walk(c, cond, arity, depth, mask);
                    walk(c, on_false, arity, depth, mask);
                    walk(c, on_true, arity, depth, mask);
                }
                Ir::CaseNat {
                    target,
                    on_zero,
                    on_succ,
                } => {
                    walk(c, target, arity, depth, mask);
                    walk(c, on_zero, arity, depth, mask);
                    walk(c, on_succ, arity, depth + 1, mask);
                }
                Ir::CaseList {
                    target,
                    on_nil,
                    on_cons,
                } => {
                    walk(c, target, arity, depth, mask);
                    walk(c, on_nil, arity, depth, mask);
                    walk(c, on_cons, arity, depth + 2, mask);
                }
                Ir::Native2 { a, b, .. } => {
                    walk(c, a, arity, depth, mask);
                    walk(c, b, arity, depth, mask);
                }
                Ir::EtaWrap { fallback_lam, .. } => {
                    walk(c, fallback_lam, arity, depth, mask);
                }
                Ir::Erased
                | Ir::SmallNat(_)
                | Ir::Nat(_)
                | Ir::Bool(_)
                | Ir::Const(_)
                | Ir::Local(_)
                | Ir::Stuck => {}
            }
        }
        let mut mask = 0u64;
        walk(self, ir, u32::from(arity), 0, &mut mask);
        mask
    }

    /// True if `ir` is an already-evaluated / zero-work value that can safely be
    /// substituted at multiple occurrences (even inside lambdas) without
    /// duplicating computation.
    fn is_cheap_value(&mut self, id: IrId) -> bool {
        match self.ir[id.0 as usize] {
            Ir::Erased
            | Ir::Stuck
            | Ir::Local(_)
            | Ir::Bvar(_)
            | Ir::SmallNat(_)
            | Ir::Nat(_)
            | Ir::Bool(_)
            | Ir::Const(_) => true,
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                // IR is immutable. An unresolved definition may later become
                // a constructor, so only remember successful checks.
                if self.analysis[id.0 as usize].cheap_ctor {
                    return true;
                }
                if let Ir::Const(def_id) = self.ir[head.0 as usize]
                    && let DefKind::Ctor {
                        num_params,
                        num_fields,
                        ..
                    } = self.defs[def_id as usize]
                    && args_len == num_params + num_fields
                    && args_len <= 8
                {
                    let s = args_start as usize;
                    for i in 0..args_len as usize {
                        if !self.is_cheap_value(self.ir_args[s + i]) {
                            return false;
                        }
                    }
                    self.analysis[id.0 as usize].cheap_ctor = true;
                    return true;
                }
                false
            }
            _ => false,
        }
    }

    /// Shift all free de Bruijn variables (`idx >= cutoff`) in `id` by `delta`.
    fn shift_ir(&mut self, id: IrId, cutoff: u16, delta: i32) -> IrId {
        if delta == 0 || self.ir_capture[id.0 as usize] <= cutoff {
            return id;
        }
        if self.ir.len() >= self.ir_limit {
            return self.stuck_ir;
        }
        match self.ir[id.0 as usize] {
            Ir::Bvar(idx) => {
                if idx >= cutoff {
                    let Ok(shifted) = u16::try_from(idx as i32 + delta) else {
                        return self.stuck_ir;
                    };
                    self.push_ir(Ir::Bvar(shifted))
                } else {
                    id
                }
            }
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                let new_head = self.shift_ir(head, cutoff, delta);
                let s = args_start as usize;
                let len = args_len as usize;
                let mut changed = new_head != head;
                let mut buf = Vec::with_capacity(len);
                for i in 0..len {
                    let old_a = self.ir_args[s + i];
                    let new_a = self.shift_ir(old_a, cutoff, delta);
                    if new_a != old_a {
                        changed = true;
                    }
                    buf.push(new_a);
                }
                if !changed {
                    id
                } else {
                    self.push_app(new_head, &buf)
                }
            }
            Ir::Lam { arity, body, .. } => {
                let new_body = self.shift_ir(body, cutoff.saturating_add(arity), delta);
                if new_body == body {
                    id
                } else {
                    self.push_ir(Ir::Lam {
                        arity,
                        body: new_body,
                        capture: 0,
                    })
                }
            }
            Ir::Let { val, body } => {
                let new_val = self.shift_ir(val, cutoff, delta);
                let new_body = self.shift_ir(body, cutoff.saturating_add(1), delta);
                if new_val == val && new_body == body {
                    id
                } else {
                    self.push_ir(Ir::Let {
                        val: new_val,
                        body: new_body,
                    })
                }
            }
            Ir::Proj {
                ctor_def,
                num_params,
                num_fields,
                field_idx,
                target,
            } => {
                let new_target = self.shift_ir(target, cutoff, delta);
                if new_target == target {
                    id
                } else {
                    self.push_ir(Ir::Proj {
                        ctor_def,
                        num_params,
                        num_fields,
                        field_idx,
                        target: new_target,
                    })
                }
            }
            Ir::IfBool {
                cond,
                on_false,
                on_true,
            } => {
                let nc = self.shift_ir(cond, cutoff, delta);
                let nf = self.shift_ir(on_false, cutoff, delta);
                let nt = self.shift_ir(on_true, cutoff, delta);
                if nc == cond && nf == on_false && nt == on_true {
                    id
                } else {
                    self.push_ir(Ir::IfBool {
                        cond: nc,
                        on_false: nf,
                        on_true: nt,
                    })
                }
            }
            Ir::CaseNat {
                target,
                on_zero,
                on_succ,
            } => {
                let nt = self.shift_ir(target, cutoff, delta);
                let nz = self.shift_ir(on_zero, cutoff, delta);
                let ns = self.shift_ir(on_succ, cutoff.saturating_add(1), delta);
                if nt == target && nz == on_zero && ns == on_succ {
                    id
                } else {
                    self.push_ir(Ir::CaseNat {
                        target: nt,
                        on_zero: nz,
                        on_succ: ns,
                    })
                }
            }
            Ir::CaseList {
                target,
                on_nil,
                on_cons,
            } => {
                let nt = self.shift_ir(target, cutoff, delta);
                let nn = self.shift_ir(on_nil, cutoff, delta);
                let nc = self.shift_ir(on_cons, cutoff.saturating_add(2), delta);
                if nt == target && nn == on_nil && nc == on_cons {
                    id
                } else {
                    self.push_ir(Ir::CaseList {
                        target: nt,
                        on_nil: nn,
                        on_cons: nc,
                    })
                }
            }
            Ir::Native2 { op, a, b } => {
                let na = self.shift_ir(a, cutoff, delta);
                let nb = self.shift_ir(b, cutoff, delta);
                if na == a && nb == b {
                    id
                } else {
                    self.push_ir(Ir::Native2 { op, a: na, b: nb })
                }
            }
            Ir::EtaWrap {
                arity,
                outer_var,
                drop_mask,
                fallback_lam,
            } => {
                let new_outer = if outer_var >= cutoff {
                    let Ok(shifted) = u16::try_from(outer_var as i32 + delta) else {
                        return self.stuck_ir;
                    };
                    shifted
                } else {
                    outer_var
                };
                let new_fb = self.shift_ir(fallback_lam, cutoff, delta);
                if new_outer == outer_var && new_fb == fallback_lam {
                    id
                } else {
                    self.push_ir(Ir::EtaWrap {
                        arity,
                        outer_var: new_outer,
                        drop_mask,
                        fallback_lam: new_fb,
                    })
                }
            }
            Ir::Erased
            | Ir::SmallNat(_)
            | Ir::Nat(_)
            | Ir::Bool(_)
            | Ir::Const(_)
            | Ir::Local(_)
            | Ir::Stuck => id,
        }
    }

    /// Count occurrences of each parameter `0..arity` (0 = outermost) in `body`,
    /// plus whether any occurrence sits under a `Lam` (which could be called >1
    /// times, so non-cheap args must be shared via `Ir::Let`).
    fn count_param_uses(&self, body: IrId, arity: usize) -> (Vec<u32>, Vec<bool>) {
        fn walk(
            c: &Compiler,
            id: IrId,
            arity: usize,
            depth: usize,
            in_lam: bool,
            uses: &mut [u32],
            under_lam: &mut [bool],
            budget: &mut usize,
        ) {
            if *budget == 0 || (c.ir_capture[id.0 as usize] as usize) <= depth {
                return;
            }
            *budget -= 1;
            match c.ir[id.0 as usize] {
                Ir::Bvar(idx) => {
                    let i = idx as usize;
                    if i >= depth {
                        let free = i - depth;
                        if free < arity {
                            let param = arity - 1 - free;
                            uses[param] = uses[param].saturating_add(1);
                            if in_lam {
                                under_lam[param] = true;
                            }
                        }
                    }
                }
                Ir::App {
                    head,
                    args_start,
                    args_len,
                } => {
                    walk(c, head, arity, depth, in_lam, uses, under_lam, budget);
                    let s = args_start as usize;
                    for i in 0..args_len as usize {
                        walk(c, c.ir_args[s + i], arity, depth, in_lam, uses, under_lam, budget);
                    }
                }
                Ir::Lam {
                    arity: la, body, ..
                } => {
                    walk(c, body, arity, depth + la as usize, true, uses, under_lam, budget);
                }
                Ir::Let { val, body } => {
                    walk(c, val, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, body, arity, depth + 1, in_lam, uses, under_lam, budget);
                }
                Ir::Proj { target, .. } => {
                    walk(c, target, arity, depth, in_lam, uses, under_lam, budget);
                }
                Ir::IfBool {
                    cond,
                    on_false,
                    on_true,
                } => {
                    walk(c, cond, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_false, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_true, arity, depth, in_lam, uses, under_lam, budget);
                }
                Ir::CaseNat {
                    target,
                    on_zero,
                    on_succ,
                } => {
                    walk(c, target, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_zero, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_succ, arity, depth + 1, in_lam, uses, under_lam, budget);
                }
                Ir::CaseList {
                    target,
                    on_nil,
                    on_cons,
                } => {
                    walk(c, target, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_nil, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, on_cons, arity, depth + 2, in_lam, uses, under_lam, budget);
                }
                Ir::Native2 { a, b, .. } => {
                    walk(c, a, arity, depth, in_lam, uses, under_lam, budget);
                    walk(c, b, arity, depth, in_lam, uses, under_lam, budget);
                }
                Ir::EtaWrap { fallback_lam, .. } => {
                    walk(c, fallback_lam, arity, depth, in_lam, uses, under_lam, budget);
                }
                Ir::Erased
                | Ir::SmallNat(_)
                | Ir::Nat(_)
                | Ir::Bool(_)
                | Ir::Const(_)
                | Ir::Local(_)
                | Ir::Stuck => {}
            }
        }
        let mut uses = vec![0u32; arity];
        let mut under_lam = vec![false; arity];
        let mut budget = 16_384usize;
        walk(self, body, arity, 0, false, &mut uses, &mut under_lam, &mut budget);
        if budget == 0 {
            uses.fill(2);
            under_lam.fill(true);
        }
        (uses, under_lam)
    }

    /// Sound call-by-need beta substitution of `args` (length `arity`, living
    /// in the caller's environment `E`) into `body` (which has `arity` bound
    /// parameters on top of `E`).
    ///
    /// - Unused params are dropped.
    /// - Cheap values and single-use non-lambda params are substituted directly.
    /// - Multi-use or lambda-captured non-cheap args are bound via `Ir::Let` so
    ///   work is NEVER duplicated.
    fn beta_subst(&mut self, body: IrId, arity: u16, args: &[IrId]) -> IrId {
        let ar = arity as usize;
        debug_assert_eq!(ar, args.len());
        if ar == 0 {
            return body;
        }
        if self.ir.len() >= self.ir_limit {
            return self.stuck_ir;
        }
        let (uses, under_lam) = self.count_param_uses(body, ar);

        #[derive(Clone, Copy)]
        enum ParamPlan {
            Drop,
            Inline(IrId),
            LetSlot(usize),
        }
        let mut plans = Vec::with_capacity(ar);
        let mut let_vals = Vec::new();
        for i in 0..ar {
            if uses[i] == 0 {
                plans.push(ParamPlan::Drop);
            } else if self.is_cheap_value(args[i])
                || (uses[i] == 1
                    && (!under_lam[i]
                        || matches!(
                            self.ir[args[i].0 as usize],
                            Ir::Lam { .. } | Ir::EtaWrap { .. }
                        )))
            {
                plans.push(ParamPlan::Inline(args[i]));
            } else {
                let slot = let_vals.len();
                let_vals.push(args[i]);
                plans.push(ParamPlan::LetSlot(slot));
            }
        }
        let k = let_vals.len();

        fn go(
            c: &mut Compiler,
            id: IrId,
            ar: usize,
            k: usize,
            depth: usize,
            plans: &[ParamPlan],
        ) -> IrId {
            if (c.ir_capture[id.0 as usize] as usize) <= depth {
                return id;
            }
            if c.ir.len() >= c.ir_limit {
                return c.stuck_ir;
            }
            match c.ir[id.0 as usize] {
                Ir::Bvar(idx) => {
                    let i = idx as usize;
                    if i < depth {
                        id
                    } else if i < depth + ar {
                        let p = ar - 1 - (i - depth);
                        match plans[p] {
                            ParamPlan::Drop => c.erased_ir,
                            ParamPlan::Inline(arg_ir) => c.shift_ir(arg_ir, 0, (depth + k) as i32),
                            ParamPlan::LetSlot(j) => match u16::try_from(depth + k - 1 - j) {
                                Ok(idx) => c.push_ir(Ir::Bvar(idx)),
                                Err(_) => c.stuck_ir,
                            },
                        }
                    } else {
                        // Outer variable from `E`: lives above the `ar` eliminated binders
                        // and below the `k` newly-inserted lets and `depth` inner binders.
                        match u16::try_from(i - ar + k) {
                            Ok(new_idx) => c.push_ir(Ir::Bvar(new_idx)),
                            Err(_) => c.stuck_ir,
                        }
                    }
                }
                Ir::App {
                    head,
                    args_start,
                    args_len,
                } => {
                    let nh = go(c, head, ar, k, depth, plans);
                    let s = args_start as usize;
                    let len = args_len as usize;
                    let mut buf = Vec::with_capacity(len);
                    for j in 0..len {
                        let a = c.ir_args[s + j];
                        buf.push(go(c, a, ar, k, depth, plans));
                    }
                    c.push_app(nh, &buf)
                }
                Ir::Lam {
                    arity: la, body, ..
                } => {
                    let nb = go(c, body, ar, k, depth + la as usize, plans);
                    c.push_ir(Ir::Lam {
                        arity: la,
                        body: nb,
                        capture: 0,
                    })
                }
                Ir::Let { val, body } => {
                    let nv = go(c, val, ar, k, depth, plans);
                    let nb = go(c, body, ar, k, depth + 1, plans);
                    c.push_ir(Ir::Let { val: nv, body: nb })
                }
                Ir::Proj {
                    ctor_def,
                    num_params,
                    num_fields,
                    field_idx,
                    target,
                } => {
                    let nt = go(c, target, ar, k, depth, plans);
                    c.push_ir(Ir::Proj {
                        ctor_def,
                        num_params,
                        num_fields,
                        field_idx,
                        target: nt,
                    })
                }
                Ir::IfBool {
                    cond,
                    on_false,
                    on_true,
                } => {
                    let nc = go(c, cond, ar, k, depth, plans);
                    let nf = go(c, on_false, ar, k, depth, plans);
                    let nt = go(c, on_true, ar, k, depth, plans);
                    c.push_ir(Ir::IfBool {
                        cond: nc,
                        on_false: nf,
                        on_true: nt,
                    })
                }
                Ir::CaseNat {
                    target,
                    on_zero,
                    on_succ,
                } => {
                    let nt = go(c, target, ar, k, depth, plans);
                    let nz = go(c, on_zero, ar, k, depth, plans);
                    let ns = go(c, on_succ, ar, k, depth + 1, plans);
                    c.push_ir(Ir::CaseNat {
                        target: nt,
                        on_zero: nz,
                        on_succ: ns,
                    })
                }
                Ir::CaseList {
                    target,
                    on_nil,
                    on_cons,
                } => {
                    let nt = go(c, target, ar, k, depth, plans);
                    let nn = go(c, on_nil, ar, k, depth, plans);
                    let nc = go(c, on_cons, ar, k, depth + 2, plans);
                    c.push_ir(Ir::CaseList {
                        target: nt,
                        on_nil: nn,
                        on_cons: nc,
                    })
                }
                Ir::Native2 { op, a, b } => {
                    let na = go(c, a, ar, k, depth, plans);
                    let nb = go(c, b, ar, k, depth, plans);
                    c.push_ir(Ir::Native2 { op, a: na, b: nb })
                }
                Ir::EtaWrap { fallback_lam, .. } => go(c, fallback_lam, ar, k, depth, plans),
                Ir::Erased
                | Ir::SmallNat(_)
                | Ir::Nat(_)
                | Ir::Bool(_)
                | Ir::Const(_)
                | Ir::Local(_)
                | Ir::Stuck => id,
            }
        }

        let mut res = go(self, body, ar, k, 0, &plans);
        // Wrap with the `k` lets from innermost (`j = k-1`) to outermost (`j = 0`).
        for j in (0..k).rev() {
            let shifted_val = self.shift_ir(let_vals[j], 0, j as i32);
            res = self.push_ir(Ir::Let {
                val: shifted_val,
                body: res,
            });
        }
        res
    }

    /// True if evaluating `id` is guaranteed to force `Bvar(var_idx)` to WHNF
    /// before returning any value (used for sound 1-ctor structure recursor
    /// projection rewriting).
    fn is_strict_bvar(&self, id: IrId, var_idx: u16) -> bool {
        match self.ir[id.0 as usize] {
            Ir::Bvar(idx) => idx == var_idx,
            Ir::IfBool { cond, .. } => self.is_strict_bvar(cond, var_idx),
            Ir::CaseNat { target, .. } => self.is_strict_bvar(target, var_idx),
            Ir::CaseList { target, .. } => self.is_strict_bvar(target, var_idx),
            Ir::Proj { target, .. } => self.is_strict_bvar(target, var_idx),
            Ir::Native2 { a, b, .. } => {
                self.is_strict_bvar(a, var_idx) || self.is_strict_bvar(b, var_idx)
            }
            _ => false,
        }
    }

    /// Wrap any non-cheap tail arguments in `Ir::Let` so they can safely be
    /// passed to BOTH branches of an `IfBool` or `CaseNat` without duplicating
    /// computation. Returns `(let_vals, branch_tail_args)` where
    /// `branch_tail_args` live under `let_vals.len()` new lets.
    fn bind_branch_tail(&mut self, tail: &[IrId]) -> (Vec<IrId>, Vec<IrId>) {
        let mut let_vals = Vec::new();
        let mut slots: Vec<Result<IrId, usize>> = Vec::with_capacity(tail.len());
        for &arg in tail {
            if self.is_cheap_value(arg) {
                slots.push(Ok(arg));
            } else {
                let j = let_vals.len();
                let_vals.push(arg);
                slots.push(Err(j));
            }
        }
        let k = let_vals.len();
        let mut out = Vec::with_capacity(tail.len());
        for s in slots {
            match s {
                Ok(arg) => out.push(self.shift_ir(arg, 0, k as i32)),
                Err(j) => match u16::try_from(k - 1 - j) {
                    Ok(idx) => out.push(self.push_ir(Ir::Bvar(idx))),
                    Err(_) => out.push(self.stuck_ir),
                },
            }
        }
        (let_vals, out)
    }

    fn wrap_lets(&mut self, let_vals: &[IrId], mut body: IrId) -> IrId {
        for j in (0..let_vals.len()).rev() {
            let v = self.shift_ir(let_vals[j], 0, j as i32);
            body = self.push_ir(Ir::Let { val: v, body });
        }
        body
    }

    fn compile_expr(&mut self, kernel: &Kernel, nats: &mut NatStore, expr: ExprId) -> IrId {
        if self.ir.len() >= self.ir_limit {
            return self.stuck_ir;
        }
        if let Some(&id) = self.expr_cache.get(&expr) {
            return id;
        }
        let id = match kernel.arena.get(expr) {
            Node::Bvar(index) => match u16::try_from(index) {
                Ok(idx) => self.push_ir(Ir::Bvar(idx)),
                Err(_) => self.push_ir(Ir::Stuck),
            },
            Node::Nat(_) => {
                let nat_id = nats.input(expr, &kernel.arena);
                if let Some(n) = nats.as_small(nat_id)
                    && n < SMALL_NAT_LIMIT as u64
                {
                    self.push_ir(Ir::SmallNat(n as u32))
                } else {
                    self.push_ir(Ir::Nat(nat_id))
                }
            }
            Node::Const(name, levels) => {
                if kernel.unsafe_constants.contains(&name)
                    || kernel.partial_constants.contains(&name)
                {
                    self.push_ir(Ir::Stuck)
                } else if let Some(constant) = kernel.visible_constant(&name) {
                    if constant.params.len() != levels.len() {
                        self.push_ir(Ir::Stuck)
                    } else {
                        let def_id = self.intern_def(name);
                        let id = self.push_ir(Ir::Const(def_id));
                        self.analysis[id.0 as usize].lossy |= !levels.is_empty();
                        id
                    }
                } else {
                    self.push_ir(Ir::Stuck)
                }
            }
            Node::App(..) => {
                let mut rev_args = Vec::new();
                let mut head = expr;
                while let Node::App(fun, arg) = kernel.arena.get(head) {
                    rev_args.push(arg);
                    head = fun;
                }
                let head_ir = self.compile_expr(kernel, nats, head);
                let mut compiled = Vec::with_capacity(rev_args.len());
                for &arg in rev_args.iter().rev() {
                    compiled.push(self.compile_expr(kernel, nats, arg));
                }
                self.push_app(head_ir, &compiled)
            }
            Node::Lam(_, mut body) => {
                let mut arity = 1u16;
                while arity < u16::MAX
                    && let Node::Lam(_, next) = kernel.arena.get(body)
                {
                    arity += 1;
                    body = next;
                }
                let body_ir = self.compile_expr(kernel, nats, body);
                self.push_ir(Ir::Lam {
                    arity,
                    body: body_ir,
                    capture: 0,
                })
            }
            Node::Let(_, val, body) => {
                let val_ir = self.compile_expr(kernel, nats, val);
                let body_ir = self.compile_expr(kernel, nats, body);
                self.push_ir(Ir::Let {
                    val: val_ir,
                    body: body_ir,
                })
            }
            Node::Proj(name, idx, target) => {
                if kernel.visible_constant(&name).is_some()
                    && let Some(info) = kernel.structures.get(&name)
                    && (idx as usize) < info.fields
                    && let (Ok(num_params), Ok(num_fields), Ok(field_idx)) = (
                        u16::try_from(info.num_params),
                        u16::try_from(info.fields),
                        u16::try_from(idx),
                    )
                    && num_params.checked_add(num_fields).is_some()
                {
                    let ctor_def = self.intern_def(info.ctor);
                    let target_ir = self.compile_expr(kernel, nats, target);
                    self.push_ir(Ir::Proj {
                        ctor_def,
                        num_params,
                        num_fields,
                        field_idx,
                        target: target_ir,
                    })
                } else {
                    self.push_ir(Ir::Stuck)
                }
            }
            Node::String(value) => self.compile_string(kernel, value.as_str()),
            Node::ByteArray(value) => self.compile_byte_array(kernel, value.as_bytes()),
            Node::Local(id) => {
                if id < H_LOCAL_MAX as usize {
                    self.push_ir(Ir::Local(id as u32))
                } else {
                    self.push_ir(Ir::Stuck)
                }
            }
            Node::Sort(_) | Node::Pi(..) | Node::ErasedProof => self.push_ir(Ir::Stuck),
        };
        self.expr_cache.insert(expr, id);
        id
    }

    /// A string literal as the kernel expands it (`Kernel::string_constructor`):
    /// `String.ofList [Char.ofNat c₀, …]`.
    fn compile_string(&mut self, kernel: &Kernel, value: &str) -> IrId {
        if let Some(&id) = self.strings.get(value) {
            return id;
        }
        let id = self.compile_string_uncached(kernel, value);
        self.strings.insert(value.into(), id);
        id
    }

    fn compile_byte_array(&mut self, kernel: &Kernel, bytes: &[u8]) -> IrId {
        const NAMES: [&str; 6] = [
            "s9:ByteArrays2:mk",
            "s5:Arrays2:mk",
            "s5:UInt8",
            "s5:UInt8s5:ofNat",
            "s4:Lists3:nil",
            "s4:Lists4:cons",
        ];
        if NAMES
            .iter()
            .any(|name| kernel.visible_constant(&Name::new(name)).is_none())
            || kernel
                .classify_constructor(&Name::new(NAMES[0]))
                .map(|(p, f, _)| (p, f))
                != Some((0, 1))
            || kernel
                .classify_constructor(&Name::new(NAMES[1]))
                .map(|(p, f, _)| (p, f))
                != Some((1, 1))
            || kernel
                .classify_constructor(&Name::new(NAMES[4]))
                .map(|(p, f, _)| (p, f))
                != Some((1, 0))
            || kernel
                .classify_constructor(&Name::new(NAMES[5]))
                .map(|(p, f, _)| (p, f))
                != Some((1, 2))
        {
            return self.push_ir(Ir::Stuck);
        }
        let [ba_mk, arr_mk, u8_ty, of_nat, nil, cons] = NAMES.map(|name| {
            let def = self.intern_def(Name::new(name));
            self.push_ir(Ir::Const(def))
        });
        let mut list = self.push_app(nil, &[u8_ty]);
        for &b in bytes.iter().rev() {
            let code = self.push_ir(Ir::SmallNat(u32::from(b)));
            let elem = self.push_app(of_nat, &[code]);
            list = self.push_app(cons, &[u8_ty, elem, list]);
        }
        let arr = self.push_app(arr_mk, &[u8_ty, list]);
        self.push_app(ba_mk, &[arr])
    }

    fn compile_string_uncached(&mut self, kernel: &Kernel, value: &str) -> IrId {
        if kernel.format_v32 {
            let Some(info) = kernel.structures.get(&Name::new(super::literal::STRING)) else {
                return self.push_ir(Ir::Stuck);
            };
            // A deferred `String` has them per worker (`with_fast_eval`).
            let is_valid_fields = kernel
                .proof_fields
                .get(&info.ctor)
                .or_else(|| kernel.local_proof_fields.get(&info.ctor))
                .is_some_and(|pf| pf.as_slice() == [false, true]);
            if info.num_params != 0 || info.fields != 2 || !is_valid_fields {
                return self.push_ir(Ir::Stuck);
            }
            let ba = self.compile_byte_array(kernel, value.as_bytes());
            if matches!(self.ir[ba.0 as usize], Ir::Stuck) {
                return self.push_ir(Ir::Stuck);
            }
            let ctor_def = self.intern_def(info.ctor);
            let head = self.push_ir(Ir::Const(ctor_def));
            let proof = self.push_ir(Ir::Erased);
            return self.push_app(head, &[ba, proof]);
        }
        const NAMES: [&str; 5] = [
            "s6:Strings6:ofList",
            "s4:Char",
            "s4:Chars5:ofNat",
            "s4:Lists3:nil",
            "s4:Lists4:cons",
        ];
        if NAMES
            .iter()
            .any(|name| kernel.visible_constant(&Name::new(name)).is_none())
            || kernel
                .classify_constructor(&Name::new(NAMES[3]))
                .map(|(p, f, _)| (p, f))
                != Some((1, 0))
            || kernel
                .classify_constructor(&Name::new(NAMES[4]))
                .map(|(p, f, _)| (p, f))
                != Some((1, 2))
        {
            return self.push_ir(Ir::Stuck);
        }
        let [of_list, char_ty, of_nat, nil, cons] = NAMES.map(|name| {
            let def = self.intern_def(Name::new(name));
            self.push_ir(Ir::Const(def))
        });
        let mut list = self.push_app(nil, &[char_ty]);
        for ch in value.chars().rev() {
            let code = self.push_ir(Ir::SmallNat(u32::from(ch)));
            let ch = self.push_app(of_nat, &[code]);
            list = self.push_app(cons, &[char_ty, ch, list]);
        }
        self.push_app(of_list, &[list])
    }

    /// Optimize an IR tree: small-`Def` inlining, β-reduction, `Proj`-of-`Ctor`
    /// reduction, compile-time ι-reduction on known constructors, dead/proof
    /// argument erasure, `Native2`, `IfBool`, `CaseNat`, and 1-ctor structure
    /// recursor projection lowering.
    fn opt_ir(&mut self, kernel: &mut Kernel, nats: &mut NatStore, id: IrId, depth: u8) -> IrId {
        if self.ir.len() >= self.ir_limit {
            return self.stuck_ir;
        }
        if depth > 0 && self.resolving_depth == 0 && self.ir_capture[id.0 as usize] == 0 {
            return self.opt_ir(kernel, nats, id, 0);
        }
        let cacheable = depth == 0 && self.resolving_depth == 0;
        if cacheable && let Some(&cached) = self.opt_cache.get(&id) {
            return cached;
        }
        let out = self.opt_ir_inner(kernel, nats, id, depth);
        if cacheable && self.ir.len() < self.ir_limit {
            self.opt_cache.insert(id, out);
            self.opt_cache.insert(out, out);
        }
        out
    }

    fn opt_ir_inner(
        &mut self,
        kernel: &mut Kernel,
        nats: &mut NatStore,
        id: IrId,
        depth: u8,
    ) -> IrId {
        match self.ir[id.0 as usize] {
            Ir::Erased
            | Ir::Bvar(_)
            | Ir::SmallNat(_)
            | Ir::Nat(_)
            | Ir::Bool(_)
            | Ir::EtaWrap { .. }
            | Ir::Local(_)
            | Ir::Stuck => id,
            Ir::Const(def_id) => {
                self.resolve_def(kernel, nats, def_id);
                if matches!(self.defs[def_id as usize], DefKind::Stuck) {
                    return self.stuck_ir;
                }
                if def_id == self.bool_true_def {
                    return self.bool_true_ir;
                }
                if def_id == self.bool_false_def {
                    return self.bool_false_ir;
                }
                if def_id == self.nat_zero_def && kernel.has_nat() {
                    return self.push_ir(Ir::SmallNat(0));
                }
                if depth < MAX_INLINE_DEPTH
                    && let DefKind::Def {
                        arity: 0,
                        body,
                        inline_ok: true,
                        ..
                    } = self.defs[def_id as usize]
                    && (self.is_cheap_value(body)
                        || matches!(
                            self.ir[body.0 as usize],
                            Ir::Lam { .. } | Ir::EtaWrap { .. }
                        ))
                {
                    return self.opt_ir(kernel, nats, body, depth + 1);
                }
                id
            }
            Ir::Lam { arity, body, .. } => {
                let nb = self.opt_ir(kernel, nats, body, depth);
                // Merge nested `Lam`s (e.g. exposed by inlining).
                let (eff_arity, eff_body) = if let Ir::Lam {
                    arity: inner_arity,
                    body: inner_body,
                    ..
                } = self.ir[nb.0 as usize]
                    && let Some(total) = arity.checked_add(inner_arity)
                {
                    (total, inner_body)
                } else {
                    (arity, nb)
                };
                let lam_id = if eff_arity == arity && eff_body == body {
                    id
                } else {
                    self.push_ir(Ir::Lam {
                        arity: eff_arity,
                        body: eff_body,
                        capture: 0,
                    })
                };
                // Recognize `λ x_0 .. x_{m-1} => f a_0 .. a_{m-1}` where `f` is
                // an outer `Bvar` and each `a_j` is either `x_j` or `Stuck`/`Erased`.
                if eff_arity > 0
                    && eff_arity <= 64
                    && let Ir::App {
                        head,
                        args_start,
                        args_len,
                    } = self.ir[eff_body.0 as usize]
                    && args_len == eff_arity
                    && let Ir::Bvar(f_idx) = self.ir[head.0 as usize]
                    && f_idx >= eff_arity
                {
                    let mut drop_mask = 0u64;
                    let mut matches_eta = true;
                    let s = args_start as usize;
                    for j in 0..eff_arity as usize {
                        match self.ir[self.ir_args[s + j].0 as usize] {
                            Ir::Bvar(b) if b == eff_arity - 1 - j as u16 => {}
                            Ir::Stuck | Ir::Erased => {
                                drop_mask |= 1u64 << j;
                            }
                            _ => {
                                matches_eta = false;
                                break;
                            }
                        }
                    }
                    if matches_eta && drop_mask != 0 {
                        return self.push_ir(Ir::EtaWrap {
                            arity: eff_arity,
                            outer_var: f_idx - eff_arity,
                            drop_mask,
                            fallback_lam: lam_id,
                        });
                    }
                }
                lam_id
            }
            Ir::Let { val, body } => {
                let nv = self.opt_ir(kernel, nats, val, depth);
                let nb = self.opt_ir(kernel, nats, body, depth);
                // Eliminate trivial, dead, or single-use-lambda lets.
                if self.is_cheap_value(nv)
                    || (self.used_params(nb, 1) & 1) == 0
                    || (matches!(
                        self.ir[nv.0 as usize],
                        Ir::Lam { .. } | Ir::EtaWrap { .. }
                    ) && self.count_param_uses(nb, 1).0[0] == 1)
                {
                    let reduced = self.beta_subst(nb, 1, &[nv]);
                    if depth < MAX_INLINE_DEPTH {
                        return self.opt_ir(kernel, nats, reduced, depth + 1);
                    }
                    return reduced;
                }
                if nv == val && nb == body {
                    id
                } else {
                    self.push_ir(Ir::Let { val: nv, body: nb })
                }
            }
            Ir::Proj {
                ctor_def,
                num_params,
                num_fields,
                field_idx,
                target,
            } => {
                let nt = self.opt_ir(kernel, nats, target, depth);
                if matches!(self.ir[nt.0 as usize], Ir::Stuck) {
                    return self.stuck_ir;
                }
                // Compile-time projection of a known saturated constructor!
                if let Ir::App {
                    head,
                    args_start,
                    args_len,
                } = self.ir[nt.0 as usize]
                    && let Ir::Const(d) = self.ir[head.0 as usize]
                    && d == ctor_def
                    && args_len == num_params + num_fields
                {
                    let field =
                        self.ir_args[args_start as usize + num_params as usize + field_idx as usize];
                    return field;
                }
                // Push projection through `Let` to expose constructors inside.
                if let Ir::Let { val, body } = self.ir[nt.0 as usize]
                    && depth < MAX_INLINE_DEPTH
                {
                    let inner = self.push_ir(Ir::Proj {
                        ctor_def,
                        num_params,
                        num_fields,
                        field_idx,
                        target: body,
                    });
                    let opt_inner = self.opt_ir(kernel, nats, inner, depth + 1);
                    return self.push_ir(Ir::Let {
                        val,
                        body: opt_inner,
                    });
                }
                if nt == target {
                    id
                } else {
                    self.push_ir(Ir::Proj {
                        ctor_def,
                        num_params,
                        num_fields,
                        field_idx,
                        target: nt,
                    })
                }
            }
            Ir::IfBool {
                cond,
                on_false,
                on_true,
            } => {
                let nc = self.opt_ir(kernel, nats, cond, depth);
                if let Ir::Bool(b) = self.ir[nc.0 as usize] {
                    let chosen = if b { on_true } else { on_false };
                    return self.opt_ir(kernel, nats, chosen, depth);
                }
                let nf = self.opt_ir(kernel, nats, on_false, depth);
                let nt = self.opt_ir(kernel, nats, on_true, depth);
                if nc == cond && nf == on_false && nt == on_true {
                    id
                } else {
                    self.push_ir(Ir::IfBool {
                        cond: nc,
                        on_false: nf,
                        on_true: nt,
                    })
                }
            }
            Ir::CaseNat {
                target,
                on_zero,
                on_succ,
            } => {
                let nt = self.opt_ir(kernel, nats, target, depth);
                if let Ir::SmallNat(n) = self.ir[nt.0 as usize] {
                    if n == 0 {
                        return self.opt_ir(kernel, nats, on_zero, depth);
                    }
                    let pred = self.push_ir(Ir::SmallNat(n - 1));
                    let reduced = self.beta_subst(on_succ, 1, &[pred]);
                    if depth < MAX_INLINE_DEPTH {
                        return self.opt_ir(kernel, nats, reduced, depth + 1);
                    }
                    return reduced;
                }
                let nz = self.opt_ir(kernel, nats, on_zero, depth);
                let ns = self.opt_ir(kernel, nats, on_succ, depth);
                if nt == target && nz == on_zero && ns == on_succ {
                    id
                } else {
                    self.push_ir(Ir::CaseNat {
                        target: nt,
                        on_zero: nz,
                        on_succ: ns,
                    })
                }
            }
            Ir::CaseList {
                target,
                on_nil,
                on_cons,
            } => {
                let nt = self.opt_ir(kernel, nats, target, depth);
                if let Ir::App {
                    head,
                    args_start,
                    args_len,
                } = self.ir[nt.0 as usize]
                    && let Ir::Const(d) = self.ir[head.0 as usize]
                {
                    if d == self.list_nil_def && args_len == 1 {
                        return self.opt_ir(kernel, nats, on_nil, depth);
                    }
                    if d == self.list_cons_def && args_len == 3 {
                        let s = args_start as usize;
                        let hd = self.ir_args[s + 1];
                        let tl = self.ir_args[s + 2];
                        let reduced = self.beta_subst(on_cons, 2, &[hd, tl]);
                        if depth < MAX_INLINE_DEPTH {
                            return self.opt_ir(kernel, nats, reduced, depth + 1);
                        }
                        return reduced;
                    }
                }
                let nn = self.opt_ir(kernel, nats, on_nil, depth);
                let nc = self.opt_ir(kernel, nats, on_cons, depth);
                if nt == target && nn == on_nil && nc == on_cons {
                    id
                } else {
                    self.push_ir(Ir::CaseList {
                        target: nt,
                        on_nil: nn,
                        on_cons: nc,
                    })
                }
            }
            Ir::Native2 { op, a, b } => {
                let na = self.opt_ir(kernel, nats, a, depth);
                let nb = self.opt_ir(kernel, nats, b, depth);
                if let (Ir::SmallNat(x), Ir::SmallNat(y)) =
                    (self.ir[na.0 as usize], self.ir[nb.0 as usize])
                    && let Some(val) = arithmetic::compute_small(op, x as u64, y as u64)
                {
                    return match val {
                        NatValue::Small(r) if r < SMALL_NAT_LIMIT as u64 => {
                            self.push_ir(Ir::SmallNat(r as u32))
                        }
                        NatValue::Small(r) => {
                            let nid = nats.small(r);
                            self.push_ir(Ir::Nat(nid))
                        }
                        NatValue::Bool(yes) => self.push_ir(Ir::Bool(yes)),
                        NatValue::Big(_) => unreachable!(),
                    };
                }
                if na == a && nb == b {
                    id
                } else {
                    self.push_ir(Ir::Native2 { op, a: na, b: nb })
                }
            }
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                let s = args_start as usize;
                let len = args_len as usize;
                // Copy raw arg ids before mutating `self.ir`.
                let mut raw_args = Vec::with_capacity(len);
                for i in 0..len {
                    raw_args.push(self.ir_args[s + i]);
                }

                // Optimize head first (inlines 0-arg defs, proj-of-ctor, etc.).
                let mut opt_head = self.opt_ir(kernel, nats, head, depth);
                if matches!(self.ir[opt_head.0 as usize], Ir::Stuck) {
                    return self.stuck_ir;
                }
                let mut args = Vec::with_capacity(len);

                // Flatten nested `App(App(h0, a0), a1)` -> `App(h0, [a0..., a1...])`.
                while let Ir::App {
                    head: inner_head,
                    args_start: inner_s,
                    args_len: inner_l,
                } = self.ir[opt_head.0 as usize]
                {
                    let is = inner_s as usize;
                    let il = inner_l as usize;
                    let mut prefix = Vec::with_capacity(il + args.len());
                    for i in 0..il {
                        prefix.push(self.ir_args[is + i]);
                    }
                    prefix.extend_from_slice(&args);
                    args = prefix;
                    opt_head = inner_head;
                }

                // Determine erased argument mask before optimizing args so dead
                // type/proof arguments aren't even traversed!
                let mut erase_mask = 0u64;
                let mut erase_prefix = 0usize;
                let existing = args.len();
                let total_args = existing + raw_args.len();
                if let Ir::Const(def_id) = self.ir[opt_head.0 as usize] {
                    self.resolve_def(kernel, nats, def_id);
                    match self.defs[def_id as usize] {
                        DefKind::Ctor {
                            num_params,
                            num_fields,
                            proof_mask,
                        } if total_args == num_params as usize + num_fields as usize => {
                            erase_prefix = num_params as usize;
                            let np = num_params as usize;
                            if np < 64 {
                                erase_mask = proof_mask.wrapping_shl(np as u32);
                            }
                        }
                        DefKind::Def {
                            arity, used_mask, ..
                        } if total_args >= arity as usize => {
                            let ar = (arity as usize).min(64);
                            let low_ones = if ar == 64 { u64::MAX } else { (1u64 << ar) - 1 };
                            erase_mask = (!used_mask) & low_ones;
                        }
                        DefKind::Rec {
                            major_at,
                            used_mask,
                            ..
                        } if total_args > major_at as usize => {
                            let lim = (major_at as usize + 1).min(64);
                            let low_ones = if lim == 64 { u64::MAX } else { (1u64 << lim) - 1 };
                            erase_mask = (!used_mask) & low_ones;
                        }
                        _ => {}
                    }
                }
                // Apply erasure to any flattened prefix args too.
                for (i, slot) in args.iter_mut().enumerate() {
                    if i < erase_prefix || (i < 64 && ((erase_mask >> i) & 1) != 0) {
                        *slot = self.erased_ir;
                    }
                }
                for (j, &a) in raw_args.iter().enumerate() {
                    let i = existing + j;
                    if i < erase_prefix || (i < 64 && ((erase_mask >> i) & 1) != 0) {
                        args.push(self.erased_ir);
                    } else {
                        args.push(self.opt_ir(kernel, nats, a, depth));
                    }
                }

                // 1. Direct β-reduction when head is `Ir::Lam`.
                if let Ir::Lam { arity, body, .. } = self.ir[opt_head.0 as usize]
                    && args.len() >= arity as usize
                    && depth < MAX_INLINE_DEPTH
                {
                    let ar = arity as usize;
                    let reduced = self.beta_subst(body, arity, &args[..ar]);
                    let next = if args.len() > ar {
                        self.push_app(reduced, &args[ar..])
                    } else {
                        reduced
                    };
                    return self.opt_ir(kernel, nats, next, depth + 1);
                }

                // 1b. Push application through `Let`, `IfBool`, and `CaseNat`!
                if depth < MAX_INLINE_DEPTH {
                    match self.ir[opt_head.0 as usize] {
                        Ir::Let { val, body } => {
                            let mut shifted = Vec::with_capacity(args.len());
                            for &a in &args {
                                shifted.push(self.shift_ir(a, 0, 1));
                            }
                            let inner = self.push_app(body, &shifted);
                            let opt_inner = self.opt_ir(kernel, nats, inner, depth + 1);
                            let let_ir = self.push_ir(Ir::Let {
                                val,
                                body: opt_inner,
                            });
                            return self.opt_ir(kernel, nats, let_ir, depth + 1);
                        }
                        Ir::IfBool {
                            cond,
                            on_false,
                            on_true,
                        } => {
                            let (let_vals, btail) = self.bind_branch_tail(&args);
                            let k = let_vals.len() as i32;
                            let cond_s = self.shift_ir(cond, 0, k);
                            let f_s = self.shift_ir(on_false, 0, k);
                            let t_s = self.shift_ir(on_true, 0, k);
                            let f_app = self.push_app(f_s, &btail);
                            let t_app = self.push_app(t_s, &btail);
                            let nf = self.opt_ir(kernel, nats, f_app, depth + 1);
                            let nt = self.opt_ir(kernel, nats, t_app, depth + 1);
                            let br = self.push_ir(Ir::IfBool {
                                cond: cond_s,
                                on_false: nf,
                                on_true: nt,
                            });
                            return self.wrap_lets(&let_vals, br);
                        }
                        Ir::CaseNat {
                            target,
                            on_zero,
                            on_succ,
                        } => {
                            let (let_vals, btail) = self.bind_branch_tail(&args);
                            let k = let_vals.len() as i32;
                            let target_s = self.shift_ir(target, 0, k);
                            let z_s = self.shift_ir(on_zero, 0, k);
                            let s_s = self.shift_ir(on_succ, 1, k);
                            let z_app = self.push_app(z_s, &btail);
                            let mut s_tail = Vec::with_capacity(btail.len());
                            for &ta in &btail {
                                s_tail.push(self.shift_ir(ta, 0, 1));
                            }
                            let s_app = self.push_app(s_s, &s_tail);
                            let nz = self.opt_ir(kernel, nats, z_app, depth + 1);
                            let ns = self.opt_ir(kernel, nats, s_app, depth + 1);
                            let cn = self.push_ir(Ir::CaseNat {
                                target: target_s,
                                on_zero: nz,
                                on_succ: ns,
                            });
                            return self.wrap_lets(&let_vals, cn);
                        }
                        Ir::CaseList {
                            target,
                            on_nil,
                            on_cons,
                        } => {
                            let (let_vals, btail) = self.bind_branch_tail(&args);
                            let k = let_vals.len() as i32;
                            let target_s = self.shift_ir(target, 0, k);
                            let n_s = self.shift_ir(on_nil, 0, k);
                            let c_s = self.shift_ir(on_cons, 2, k);
                            let n_app = self.push_app(n_s, &btail);
                            let mut c_tail = Vec::with_capacity(btail.len());
                            for &ta in &btail {
                                c_tail.push(self.shift_ir(ta, 0, 2));
                            }
                            let c_app = self.push_app(c_s, &c_tail);
                            let nn = self.opt_ir(kernel, nats, n_app, depth + 1);
                            let nc = self.opt_ir(kernel, nats, c_app, depth + 1);
                            let cl = self.push_ir(Ir::CaseList {
                                target: target_s,
                                on_nil: nn,
                                on_cons: nc,
                            });
                            return self.wrap_lets(&let_vals, cl);
                        }
                        _ => {}
                    }
                }

                // 2. Constant-headed applications.
                if let Ir::Const(def_id) = self.ir[opt_head.0 as usize] {
                    self.resolve_def(kernel, nats, def_id);

                    // 2a. Native binary `Nat` op.
                    if let DefKind::Native(op) = self.defs[def_id as usize]
                        && args.len() == 2
                    {
                        let n2 = self.push_ir(Ir::Native2 {
                            op,
                            a: args[0],
                            b: args[1],
                        });
                        return self.opt_ir(kernel, nats, n2, depth);
                    }

                    // 2b. `Nat.succ` of small literal.
                    if def_id == self.nat_succ_def
                        && kernel.has_nat()
                        && args.len() == 1
                        && let Ir::SmallNat(n) = self.ir[args[0].0 as usize]
                        && n + 1 < SMALL_NAT_LIMIT
                    {
                        return self.push_ir(Ir::SmallNat(n + 1));
                    }

                    // 2c. Small non-recursive `Def` inlining.
                    if let DefKind::Def {
                        arity,
                        body,
                        inline_ok: true,
                        ..
                    } = self.defs[def_id as usize]
                        && args.len() >= arity as usize
                        && depth < MAX_INLINE_DEPTH
                    {
                        let ar = arity as usize;
                        let reduced = self.beta_subst(body, arity, &args[..ar]);
                        let next = if args.len() > ar {
                            self.push_app(reduced, &args[ar..])
                        } else {
                            reduced
                        };
                        return self.opt_ir(kernel, nats, next, depth + 1);
                    }

                    // 2d. Recursor specializations & compile-time ι-reduction.
                    if let DefKind::Rec {
                        before,
                        major_at,
                        ctor_params,
                        is_nat_rec,
                        is_bool_rec,
                        is_list_rec,
                        ..
                    } = self.defs[def_id as usize]
                        && args.len() > major_at as usize
                    {
                        let maj_idx = major_at as usize;
                        let major = args[maj_idx];

                        // (i) Compile-time ι-reduction on known saturated constructors
                        // (including `Bool`, `Nat.zero`, and `Decidable.intro`!).
                        if depth < MAX_INLINE_DEPTH
                            && let Some(reduced) = self.try_compile_iota(
                                def_id,
                                before as usize,
                                maj_idx,
                                ctor_params as usize,
                                is_nat_rec,
                                &args,
                                major,
                            )
                        {
                            return self.opt_ir(kernel, nats, reduced, depth + 1);
                        }

                        // (ii) Lower `Bool.rec _ on_false on_true cond [tail...]` -> `Ir::IfBool`.
                        if is_bool_rec && before == 3 && major_at == 3 {
                            let tail = &args[4..];
                            let (let_vals, btail) = self.bind_branch_tail(tail);
                            let k = let_vals.len() as i32;
                            let cond_s = self.shift_ir(args[3], 0, k);
                            let f_base = self.shift_ir(args[1], 0, k);
                            let t_base = self.shift_ir(args[2], 0, k);
                            let f_app = self.push_app(f_base, &btail);
                            let t_app = self.push_app(t_base, &btail);
                            let nf = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, f_app, depth + 1)
                            } else {
                                f_app
                            };
                            let nt = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, t_app, depth + 1)
                            } else {
                                t_app
                            };
                            let branch = self.push_ir(Ir::IfBool {
                                cond: cond_s,
                                on_false: nf,
                                on_true: nt,
                            });
                            return self.wrap_lets(&let_vals, branch);
                        }

                        // (iii) Lower non-recursive `Nat.rec _ z (λ k _ => s_body) n [tail...]`
                        // -> `Ir::CaseNat` (captures `Nat.casesOn` with zero closures/allocs!).
                        if is_nat_rec
                            && before == 3
                            && major_at == 3
                            && let Ir::Lam {
                                arity: s_arity,
                                body: s_body,
                                ..
                            } = self.ir[args[2].0 as usize]
                            && s_arity >= 2
                            && (self.used_params(s_body, s_arity) & 2) == 0
                        {
                            let tail = &args[4..];
                            let (let_vals, btail) = self.bind_branch_tail(tail);
                            let k = let_vals.len() as i32;
                            let target_s = self.shift_ir(args[3], 0, k);
                            let z_base = self.shift_ir(args[1], 0, k);
                            let z_app = self.push_app(z_base, &btail);
                            let nz = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, z_app, depth + 1)
                            } else {
                                z_app
                            };
                            // Build `on_succ` with `Bvar(0) = pred` under `k` lets:
                            // `args[2]` lives in outer env; under `k` lets + 1 `pred`
                            // binder, shift by `k + 1`, then beta-apply `[Bvar(0), Erased]`.
                            let s_shifted = self.shift_ir(args[2], 0, k + 1);
                            let pred_var = self.push_ir(Ir::Bvar(0));
                            let mut s_call_args = Vec::with_capacity(2 + btail.len());
                            s_call_args.push(pred_var);
                            s_call_args.push(self.erased_ir);
                            for &ta in &btail {
                                s_call_args.push(self.shift_ir(ta, 0, 1));
                            }
                            let s_app = self.push_app(s_shifted, &s_call_args);
                            let ns = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, s_app, depth + 1)
                            } else {
                                s_app
                            };
                            let cn = self.push_ir(Ir::CaseNat {
                                target: target_s,
                                on_zero: nz,
                                on_succ: ns,
                            });
                            return self.wrap_lets(&let_vals, cn);
                        }

                        // (iii-b) Lower non-recursive `List.rec _ _ nil (λ hd tl _ => c_body) l [tail...]`
                        // -> `Ir::CaseList` (captures `List.casesOn` & `_sparseCasesOn_1` with zero allocs!).
                        if is_list_rec
                            && before == 4
                            && major_at == 4
                            && let Ir::Lam {
                                arity: c_arity,
                                body: c_body,
                                ..
                            } = self.ir[args[3].0 as usize]
                            && c_arity >= 3
                            && (self.used_params(c_body, c_arity) & 4) == 0
                        {
                            let tail = &args[5..];
                            let (let_vals, btail) = self.bind_branch_tail(tail);
                            let k = let_vals.len() as i32;
                            let target_s = self.shift_ir(args[4], 0, k);
                            let n_base = self.shift_ir(args[2], 0, k);
                            let n_app = self.push_app(n_base, &btail);
                            let nn = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, n_app, depth + 1)
                            } else {
                                n_app
                            };
                            let c_shifted = self.shift_ir(args[3], 0, k + 2);
                            let hd_var = self.push_ir(Ir::Bvar(1));
                            let tl_var = self.push_ir(Ir::Bvar(0));
                            let mut c_call_args = Vec::with_capacity(3 + btail.len());
                            c_call_args.push(hd_var);
                            c_call_args.push(tl_var);
                            c_call_args.push(self.erased_ir);
                            for &ta in &btail {
                                c_call_args.push(self.shift_ir(ta, 0, 2));
                            }
                            let c_app = self.push_app(c_shifted, &c_call_args);
                            let nc = if depth < MAX_INLINE_DEPTH {
                                self.opt_ir(kernel, nats, c_app, depth + 1)
                            } else {
                                c_app
                            };
                            let cl = self.push_ir(Ir::CaseList {
                                target: target_s,
                                on_nil: nn,
                                on_cons: nc,
                            });
                            return self.wrap_lets(&let_vals, cl);
                        }

                        // (iv) Lower 1-constructor structure recursors (like `Decidable.rec`)
                        // when only a single field is used strictly -> `Ir::Proj`!
                        if before == major_at
                            && depth < MAX_INLINE_DEPTH
                            && let Some(lowered) = self.try_lower_struct_rec(
                                kernel,
                                nats,
                                def_id,
                                before as usize,
                                ctor_params as usize,
                                &args,
                                depth,
                            )
                        {
                            return lowered;
                        }
                    }
                }

                self.push_app(opt_head, &args)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_compile_iota(
        &mut self,
        rec_def: u32,
        before: usize,
        major_at: usize,
        ctor_params: usize,
        is_nat_rec: bool,
        args: &[IrId],
        major: IrId,
    ) -> Option<IrId> {
        let (ctor_def, fields): (u32, Vec<IrId>) = match self.ir[major.0 as usize] {
            Ir::Bool(true) => (self.bool_true_def, Vec::new()),
            Ir::Bool(false) => (self.bool_false_def, Vec::new()),
            // Only iota-reduce `Nat.zero` at compile time (never unroll `succ` loops!).
            Ir::SmallNat(0) if is_nat_rec => (self.nat_zero_def, Vec::new()),
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                let Ir::Const(c) = self.ir[head.0 as usize] else {
                    return None;
                };
                if (args_len as usize) < ctor_params {
                    return None;
                }
                let s = args_start as usize + ctor_params;
                let n = args_len as usize - ctor_params;
                let mut fs = Vec::with_capacity(n);
                for i in 0..n {
                    fs.push(self.ir_args[s + i]);
                }
                (c, fs)
            }
            _ => return None,
        };
        let rule_ir = match &self.defs[rec_def as usize] {
            DefKind::Rec { rules, .. } => rules
                .iter()
                .find(|&&(c, arity, _)| c == ctor_def && arity as usize == fields.len())
                .map(|&(_, _, ir)| ir),
            _ => None,
        }?;
        let mut call_args = Vec::with_capacity(before + fields.len() + (args.len() - major_at - 1));
        call_args.extend_from_slice(&args[..before]);
        call_args.extend_from_slice(&fields);
        call_args.extend_from_slice(&args[major_at + 1..]);
        if let Ir::Lam {
            arity,
            body,
            capture: 0,
        } = self.ir[rule_ir.0 as usize]
            && call_args.len() >= arity as usize
        {
            let ar = arity as usize;
            let reduced = self.beta_subst(body, arity, &call_args[..ar]);
            return Some(if call_args.len() > ar {
                self.push_app(reduced, &call_args[ar..])
            } else {
                reduced
            });
        }
        Some(self.push_app(rule_ir, &call_args))
    }

    /// Lower a 1-constructor non-indexed recursor (such as `Decidable.rec`) when
    /// instantiating its single rule with the minor premises & tail args yields
    /// an expression that uses at most one field, and uses that field strictly
    /// (guaranteeing `major` is always forced and checked to be `ctor_def`).
    #[allow(clippy::too_many_arguments)]
    fn try_lower_struct_rec(
        &mut self,
        kernel: &mut Kernel,
        nats: &mut NatStore,
        rec_def: u32,
        before: usize,
        ctor_params: usize,
        args: &[IrId],
        depth: u8,
    ) -> Option<IrId> {
        let (ctor_def, field_arity, rule_ir) = match &self.defs[rec_def as usize] {
            DefKind::Rec { rules, .. } if rules.len() == 1 => rules[0],
            _ => return None,
        };
        let nf = field_arity as usize;
        if nf == 0 || nf > 8 {
            return None;
        }
        let Ir::Lam {
            arity: rule_arity,
            body: rule_body,
            capture: 0,
        } = self.ir[rule_ir.0 as usize]
        else {
            return None;
        };
        if rule_arity as usize != before + nf {
            return None;
        }
        // Build `call_args` under `nf` placeholder field binders `Bvar(nf-1)..Bvar(0)`:
        // `[shift(args[0..before], nf), Bvar(nf-1), ..., Bvar(0)]`.
        let mut subst_args = Vec::with_capacity(before + nf);
        for &a in &args[..before] {
            subst_args.push(self.shift_ir(a, 0, nf as i32));
        }
        for i in 0..nf {
            subst_args.push(self.push_ir(Ir::Bvar((nf - 1 - i) as u16)));
        }
        let mut instantiated = self.beta_subst(rule_body, rule_arity, &subst_args);
        if args.len() > before + 1 {
            let mut shifted_tail = Vec::with_capacity(args.len() - before - 1);
            for &ta in &args[before + 1..] {
                shifted_tail.push(self.shift_ir(ta, 0, nf as i32));
            }
            instantiated = self.push_app(instantiated, &shifted_tail);
        }
        let opt_body = self.opt_ir(kernel, nats, instantiated, depth + 1);
        let (uses, under_lam) = self.count_param_uses(opt_body, nf);
        // Require exactly ONE field `f_idx` used once, not under a `Lam`, and in
        // strict evaluation position so `Proj` ALWAYS forces and checks `major`.
        let mut active: Option<usize> = None;
        for i in 0..nf {
            if uses[i] > 0 {
                if active.is_some() || uses[i] != 1 || under_lam[i] {
                    return None;
                }
                active = Some(i);
            }
        }
        let f_idx = active?;
        let var_idx = u16::try_from(nf - 1 - f_idx).ok()?;
        let num_params = u16::try_from(ctor_params).ok()?;
        let field_idx = u16::try_from(f_idx).ok()?;
        if !self.is_strict_bvar(opt_body, var_idx) {
            return None;
        }
        let proj = self.push_ir(Ir::Proj {
            ctor_def,
            num_params,
            num_fields: field_arity,
            field_idx,
            target: args[before],
        });
        let mut field_subs = vec![self.erased_ir; nf];
        field_subs[f_idx] = proj;
        let lowered = self.beta_subst(opt_body, field_arity, &field_subs);
        Some(self.opt_ir(kernel, nats, lowered, depth + 1))
    }

    fn resolve_def(&mut self, kernel: &mut Kernel, nats: &mut NatStore, def_id: u32) {
        let name = match self.defs[def_id as usize] {
            DefKind::Unresolved(name) => name,
            _ => return,
        };
        if self.ir.len() >= self.ir_limit {
            self.defs[def_id as usize] = DefKind::Stuck;
            return;
        }
        if kernel.visible_constant(&name).is_none()
            || kernel.unsafe_constants.contains(&name)
            || kernel.partial_constants.contains(&name)
        {
            self.defs[def_id as usize] = DefKind::Stuck;
            return;
        }
        // 1. Native Nat operation (checked before Def so Nat.add etc. run natively).
        if let Some(op) = kernel.native_operation(&name) {
            self.defs[def_id as usize] = DefKind::Native(op);
            return;
        }
        // 2. Quotient operations.
        if kernel.quotients.contains(&name) {
            match name.as_str() {
                QUOT_LIFT => {
                    self.defs[def_id as usize] = DefKind::Quot {
                        arity: 6,
                        fn_idx: 3,
                    };
                    return;
                }
                QUOT_IND => {
                    self.defs[def_id as usize] = DefKind::Quot {
                        arity: 5,
                        fn_idx: 3,
                    };
                    return;
                }
                QUOT_MK => {
                    self.defs[def_id as usize] = DefKind::QuotMk;
                    return;
                }
                _ => {}
            }
        }
        // 3. Recursor.
        if let Some(rec) = kernel.recursors.get(&name).cloned() {
            let Ok(before) = u16::try_from(
                rec.num_params
                    .saturating_add(rec.num_motives)
                    .saturating_add(rec.num_minors),
            ) else {
                self.defs[def_id as usize] = DefKind::Stuck;
                return;
            };
            let Some(major_at) = u16::try_from(rec.num_indices)
                .ok()
                .and_then(|idx| before.checked_add(idx))
            else {
                self.defs[def_id as usize] = DefKind::Stuck;
                return;
            };
            let Ok(ctor_params) = u16::try_from(rec.constructor_params) else {
                self.defs[def_id as usize] = DefKind::Stuck;
                return;
            };
            self.defs[def_id as usize] = DefKind::Resolving;
            self.resolving_depth += 1;
            let is_nat_rec = name.as_str() == NAT_REC && kernel.has_nat();
            let mut rules = Vec::with_capacity(rec.rules.len());
            let mut used_mask = if major_at < 64 {
                1u64 << major_at
            } else {
                u64::MAX
            };
            for (ctor_name, rule_expr, field_arity) in rec.rules {
                let Ok(field_arity_u16) = u16::try_from(field_arity) else {
                    self.resolving_depth -= 1;
                    self.defs[def_id as usize] = DefKind::Stuck;
                    return;
                };
                let ctor_def = self.intern_def(ctor_name);
                let raw_rule = self.compile_expr(kernel, nats, rule_expr);
                let rule_ir = self.opt_ir(kernel, nats, raw_rule, 0);
                if let Ir::Lam {
                    arity: lam_arity,
                    body,
                    capture: 0,
                } = self.ir[rule_ir.0 as usize]
                {
                    let rule_used = self.used_params(body, lam_arity);
                    let before_mask = if before >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << before) - 1
                    };
                    used_mask |= rule_used & before_mask;
                } else {
                    used_mask = u64::MAX;
                }
                rules.push((ctor_def, field_arity_u16, rule_ir));
            }
            // Verify `Bool.rec` rule shapes structurally before enabling `IfBool`.
            let is_bool_rec = name.as_str() == BOOL_REC
                && kernel.is_canonical_bool()
                && before == 3
                && major_at == 3
                && rules.len() == 2
                && rules[0].0 == self.bool_false_def
                && rules[0].1 == 0
                && matches!(
                    self.ir[rules[0].2.0 as usize],
                    Ir::Lam { arity: 3, body, capture: 0 }
                        if matches!(self.ir[body.0 as usize], Ir::Bvar(1))
                )
                && rules[1].0 == self.bool_true_def
                && rules[1].1 == 0
                && matches!(
                    self.ir[rules[1].2.0 as usize],
                    Ir::Lam { arity: 3, body, capture: 0 }
                        if matches!(self.ir[body.0 as usize], Ir::Bvar(0))
                );
            if is_nat_rec && before == 3 && major_at == 3 {
                // `finish_rec` never reads the motive (param 0) of `Nat.rec`.
                used_mask &= !1u64;
            }
            // Verify `List.rec` rule shapes structurally before enabling
            // `CaseList` and the direct `List.rec` fast path.
            let is_list_rec = name.as_str() == LIST_REC
                && before == 4
                && major_at == 4
                && ctor_params == 1
                && rules.len() == 2
                && rules[0].0 == self.list_nil_def
                && rules[0].1 == 0
                && matches!(
                    self.ir[rules[0].2.0 as usize],
                    Ir::Lam { arity: 4, body, capture: 0 }
                        if matches!(self.ir[body.0 as usize], Ir::Bvar(1))
                )
                && rules[1].0 == self.list_cons_def
                && rules[1].1 == 2
                && matches!(
                    self.ir[rules[1].2.0 as usize],
                    Ir::Lam { arity: 6, body, capture: 0 }
                        if matches!(
                            self.ir[body.0 as usize],
                            Ir::App { head, args_start, args_len: 3 }
                                if matches!(self.ir[head.0 as usize], Ir::Bvar(2))
                                    && matches!(self.ir[self.ir_args[args_start as usize].0 as usize], Ir::Bvar(1))
                                    && matches!(self.ir[self.ir_args[args_start as usize + 1].0 as usize], Ir::Bvar(0))
                                    && matches!(
                                        self.ir[self.ir_args[args_start as usize + 2].0 as usize],
                                        Ir::App { head: rh, args_start: rs, args_len: 5 }
                                            if matches!(self.ir[rh.0 as usize], Ir::Const(rd) if rd == def_id)
                                                && matches!(self.ir[self.ir_args[rs as usize + 2].0 as usize], Ir::Bvar(3))
                                                && matches!(self.ir[self.ir_args[rs as usize + 3].0 as usize], Ir::Bvar(2))
                                                && matches!(self.ir[self.ir_args[rs as usize + 4].0 as usize], Ir::Bvar(0))
                                    )
                        )
                );
            if is_list_rec {
                // `finish_rec` never reads `α` (param 0) or `motive` (param 1) of `List.rec`.
                used_mask &= !3u64;
            }
            let k_indices = match (&rec.k_indices, rules.as_slice()) {
                (Some(indices), [(_, 0, _)])
                    if indices.len() == rec.num_indices && rec.num_params < 64 =>
                {
                    let compiled: Rc<[IrId]> = indices
                        .iter()
                        .map(|&index| {
                            let raw = self.compile_expr(kernel, nats, index);
                            self.opt_ir(kernel, nats, raw, 0)
                        })
                        .collect();
                    // The K check reads the parameters and the indices.
                    let params = (1u64 << rec.num_params) - 1;
                    let indices = if major_at >= 64 {
                        u64::MAX
                    } else {
                        ((1u64 << major_at) - 1) & !((1u64 << before.min(63)) - 1)
                    };
                    used_mask |= params | indices;
                    Some(compiled)
                }
                _ => None,
            };
            let is_decidable_rec = name.as_str() == "s9:Decidables3:rec"
                && before == 4
                && major_at == 4
                && ctor_params == 1
                && rules.len() == 2
                && k_indices.is_none();
            let struct_eta_projs = if rec.structure.is_some()
                && !rec.major_sort_check
                && rec.structure_sort.is_none()
                && rules.len() == 1
            {
                let (ctor_def, field_arity, _) = rules[0];
                let bvar0 = self.push_ir(Ir::Bvar(0));
                let projs: Rc<[IrId]> = (0..field_arity)
                    .map(|field_idx| {
                        self.push_ir(Ir::Proj {
                            ctor_def,
                            num_params: ctor_params,
                            num_fields: field_arity,
                            field_idx,
                            target: bvar0,
                        })
                    })
                    .collect();
                Some(projs)
            } else {
                None
            };
            self.resolving_depth -= 1;
            self.defs[def_id as usize] = DefKind::Rec {
                before,
                major_at,
                ctor_params,
                is_nat_rec,
                is_bool_rec,
                is_list_rec,
                is_decidable_rec,
                k_indices,
                struct_eta_projs,
                used_mask,
                rules,
            };
            return;
        }
        // 4. Constructor (with proof-field bitmask).
        if let Some((num_params, num_fields, _)) = kernel.constructor_info(&name) {
            let (Ok(num_params), Ok(num_fields)) =
                (u16::try_from(num_params), u16::try_from(num_fields))
            else {
                self.defs[def_id as usize] = DefKind::Stuck;
                return;
            };
            if num_params.checked_add(num_fields).is_none() {
                self.defs[def_id as usize] = DefKind::Stuck;
                return;
            }
            let proof_mask = if !self.keep_proof_fields {
                kernel.fast_proof_mask(name, num_params as usize, num_fields as usize)
            } else {
                0
            };
            self.defs[def_id as usize] = DefKind::Ctor {
                num_params,
                num_fields,
                proof_mask,
            };
            return;
        }
        // 5. Definition (never theorems: `constant.value` is `None` for theorems).
        if let Some(constant) = kernel.visible_constant(&name)
            && let Some(mut body) = constant.value
        {
            let level_free = constant.params.is_empty();
            let mut arity = 0u16;
            while arity < u16::MAX
                && let Node::Lam(_, next) = kernel.arena.get(body)
            {
                arity += 1;
                body = next;
            }
            self.defs[def_id as usize] = DefKind::Resolving;
            self.resolving_depth += 1;
            let raw_body = self.compile_expr(kernel, nats, body);
            let body_ir = self.opt_ir(kernel, nats, raw_body, 0);
            self.resolving_depth -= 1;
            let used_mask = self.used_params(body_ir, arity);
            let pure_memo = level_free && (1..=4).contains(&arity);
            let inline_ok = !self.references_def(body_ir, def_id)
                && self.ir_size(body_ir, MAX_INLINE_SIZE) <= MAX_INLINE_SIZE;
            self.defs[def_id as usize] = DefKind::Def {
                arity,
                body: body_ir,
                used_mask,
                pure_memo,
                memo_budget: if pure_memo { 16 } else { 0 },
                inline_ok,
            };
            return;
        }
        self.defs[def_id as usize] = DefKind::Opaque;
    }

    /// Lazily compile the real Lean definition body of a native `Nat` op for
    /// open-term neutral evaluation (when a native op receives a neutral/local
    /// argument).
    fn resolve_native_fallback(
        &mut self,
        kernel: &mut Kernel,
        nats: &mut NatStore,
        op: NatOp,
    ) -> Option<(u16, IrId)> {
        let slot = op as usize;
        if let Some(cached) = self.native_fallbacks[slot] {
            return cached;
        }
        let spec = match op {
            NatOp::Add => "s3:Nats3:add",
            NatOp::Sub => "s3:Nats3:sub",
            NatOp::Mul => "s3:Nats3:mul",
            NatOp::Div => "s3:Nats3:div",
            NatOp::Mod => "s3:Nats3:mod",
            NatOp::Gcd => "s3:Nats3:gcd",
            NatOp::Pow => "s3:Nats3:pow",
            NatOp::Shl => "s3:Nats9:shiftLeft",
            NatOp::Shr => "s3:Nats10:shiftRight",
            NatOp::And => "s3:Nats4:land",
            NatOp::Or => "s3:Nats3:lor",
            NatOp::Xor => "s3:Nats3:xor",
            NatOp::Beq => "s3:Nats3:beq",
            NatOp::Ble => "s3:Nats3:ble",
        };
        let name = Name::new(spec);
        let result = if let Some(constant) = kernel.visible_constant(&name)
            && !kernel.unsafe_constants.contains(&name)
            && !kernel.partial_constants.contains(&name)
            && let Some(mut body) = constant.value
        {
            let mut arity = 0u16;
            while arity < u16::MAX
                && let Node::Lam(_, next) = kernel.arena.get(body)
            {
                arity += 1;
                body = next;
            }
            self.resolving_depth += 1;
            let raw_body = self.compile_expr(kernel, nats, body);
            let body_ir = self.opt_ir(kernel, nats, raw_body, 0);
            self.resolving_depth -= 1;
            Some((arity, body_ir))
        } else {
            None
        };
        self.native_fallbacks[slot] = Some(result);
        result
    }

    fn references_def(&self, id: IrId, target_def: u32) -> bool {
        match self.ir[id.0 as usize] {
            Ir::Const(d) => d == target_def,
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                if self.references_def(head, target_def) {
                    return true;
                }
                let s = args_start as usize;
                for i in 0..args_len as usize {
                    if self.references_def(self.ir_args[s + i], target_def) {
                        return true;
                    }
                }
                false
            }
            Ir::Lam { body, .. } => self.references_def(body, target_def),
            Ir::Let { val, body } => {
                self.references_def(val, target_def) || self.references_def(body, target_def)
            }
            Ir::Proj { target, .. } => self.references_def(target, target_def),
            Ir::IfBool {
                cond,
                on_false,
                on_true,
            } => {
                self.references_def(cond, target_def)
                    || self.references_def(on_false, target_def)
                    || self.references_def(on_true, target_def)
            }
            Ir::CaseNat {
                target,
                on_zero,
                on_succ,
            } => {
                self.references_def(target, target_def)
                    || self.references_def(on_zero, target_def)
                    || self.references_def(on_succ, target_def)
            }
            Ir::CaseList {
                target,
                on_nil,
                on_cons,
            } => {
                self.references_def(target, target_def)
                    || self.references_def(on_nil, target_def)
                    || self.references_def(on_cons, target_def)
            }
            Ir::Native2 { a, b, .. } => {
                self.references_def(a, target_def) || self.references_def(b, target_def)
            }
            Ir::Erased
            | Ir::Bvar(_)
            | Ir::SmallNat(_)
            | Ir::Nat(_)
            | Ir::Bool(_)
            | Ir::EtaWrap { .. }
            | Ir::Local(_)
            | Ir::Stuck => false,
        }
    }
}

// ---------------------------------------------------------------------------
// 2-space copying nursery GC heap (100% safe Rust)

#[derive(Clone, Copy)]
enum Obj {
    Fwd(H),
    Nat(NatId),
    Clo {
        arity: u16,
        body: IrId,
        env_start: u32,
        env_len: u16,
    },
    App {
        def_id: u32,
        args_start: u32,
        args_len: u16,
    },
    Thunk {
        ir: IrId,
        env_start: u32,
        env_len: u16,
    },
    Ind(H),
}

struct Heap {
    nodes: Vec<Obj>,
    args: Vec<H>,
    to_nodes: Vec<Obj>,
    to_args: Vec<H>,
    /// Collect when this many nodes are allocated: at least the configured
    /// limit, and twice what survived the last collection, so a large live
    /// set does not make every allocation collect.
    node_limit: usize,
    arg_limit: usize,
}

impl Heap {
    fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(4096),
            args: Vec::with_capacity(8192),
            to_nodes: Vec::new(),
            to_args: Vec::new(),
            node_limit: gc_node_limit(),
            arg_limit: gc_node_limit().saturating_mul(2),
        }
    }

    #[inline]
    fn needs_gc(&self) -> bool {
        self.nodes.len() >= self.node_limit || self.args.len() >= self.arg_limit
    }

    #[inline]
    fn alloc(&mut self, obj: Obj) -> H {
        let idx = self.nodes.len() as u32;
        debug_assert!((idx & H_IMM_BIT) == 0);
        self.nodes.push(obj);
        H(idx)
    }

    #[inline(always)]
    fn push_args(&mut self, slice: &[H]) -> (u32, u16) {
        let n = slice.len();
        let len = u16::try_from(n).expect("argument slice exceeds u16::MAX");
        let start = self.args.len() as u32;
        if n <= 4 {
            self.args.reserve(n);
            for &h in slice {
                self.args.push(h);
            }
        } else {
            self.args.extend_from_slice(slice);
        }
        (start, len)
    }

    #[inline]
    fn try_push_args(&mut self, slice: &[H]) -> Option<(u32, u16)> {
        let len = u16::try_from(slice.len()).ok()?;
        let start = self.args.len() as u32;
        self.args.extend_from_slice(slice);
        Some((start, len))
    }

    #[inline(always)]
    fn deref(&self, mut h: H) -> H {
        while !h.is_imm() {
            if let Obj::Ind(next) = self.nodes[h.0 as usize] {
                h = next;
            } else {
                break;
            }
        }
        h
    }

    /// Cheney copying collection: copies all objects reachable from roots into
    /// `to_nodes` / `to_args`, collapsing `Ind` chains along the way. Also
    /// runs an ephemeron pass for `rec_memo` (preserving cached `List.rec`
    /// results whose `major` list is live) and forwards live `clo_memo` keys.
    #[allow(clippy::too_many_arguments)]
    fn collect(
        &mut self,
        arg_stack: &mut [H],
        frames: &mut [Frame],
        clo_memo_keys: &mut [(CloMemoKey, IrId)],
        rec_memo_keys: &mut [RecMemoKey],
        cur_env: &mut [H],
        env_save: &mut [H],
        cafs: &mut [Option<H>],
        closed_cafs: &mut [Option<H>],
        closed_cafs_touched: &[u32],
        rec_memo: &mut HashMap<RecMemoKey, H>,
        clo_memo: &mut HashMap<CloMemoKey, SmallVal>,
        compare_roots: &mut [H],
    ) {
        crate::profile_span!("fast_eval_gc");
        self.to_nodes.clear();
        self.to_args.clear();

        for r in arg_stack.iter_mut() {
            *r = self.copy_handle(*r);
        }
        for r in compare_roots.iter_mut() {
            *r = self.copy_handle(*r);
        }
        for r in cur_env.iter_mut() {
            *r = self.copy_handle(*r);
        }
        for r in env_save.iter_mut() {
            *r = self.copy_handle(*r);
        }
        for slot in cafs.iter_mut() {
            if let Some(h) = slot {
                *h = self.copy_handle(*h);
            }
        }
        for &idx in closed_cafs_touched.iter() {
            if let Some(h) = closed_cafs[idx as usize].as_mut() {
                *h = self.copy_handle(*h);
            }
        }
        for frame in frames.iter_mut() {
            match frame {
                Frame::UpdateThunk(h) => *h = self.copy_handle(*h),
                Frame::QuotMajor { fn_arg, .. } => *fn_arg = self.copy_handle(*fn_arg),
                Frame::NativeFirst { second, .. } => *second = self.copy_handle(*second),
                Frame::Apply { .. }
                | Frame::Proj { .. }
                | Frame::RecMajor { .. }
                | Frame::NativeSecond { .. }
                | Frame::Native2B { .. }
                | Frame::IfBool { .. }
                | Frame::CaseNat { .. }
                | Frame::CaseList { .. }
                | Frame::MemoFinish
                | Frame::CloMemoFinish
                | Frame::RecMemoFinish
                | Frame::Stop => {}
            }
        }
        for (key, _) in clo_memo_keys.iter_mut() {
            key.clo = self.copy_handle(key.clo);
        }
        for key in rec_memo_keys.iter_mut() {
            key.major = self.copy_handle(key.major);
            key.nil_key.copy_handles(self);
            key.step_key.copy_handles(self);
        }

        // Cheney BFS scan of `to_nodes`.
        let mut scan = 0usize;
        self.cheney_scan(&mut scan);

        // Ephemeron pass for `rec_memo`: retain entries whose `major` (and any
        // captured handle in `nil_key` / `step_key`) is live and keep their
        // cached values alive.
        if !rec_memo.is_empty() {
            let mut next = HashMap::default();
            for (mut k, v) in rec_memo.drain() {
                if !k.major.is_imm()
                    && let Obj::Fwd(new_major) = self.nodes[k.major.0 as usize]
                    && let Some(nn) = k.nil_key.forward_live(&self.nodes)
                    && let Some(ns) = k.step_key.forward_live(&self.nodes)
                {
                    k.major = new_major;
                    k.nil_key = nn;
                    k.step_key = ns;
                    let new_v = self.copy_handle(v);
                    next.insert(k, new_v);
                }
            }
            *rec_memo = next;
            self.cheney_scan(&mut scan);
        }

        // Forward live closure handles in `clo_memo` and drop dead closures.
        if !clo_memo.is_empty() {
            let mut next = HashMap::default();
            for (mut k, v) in clo_memo.drain() {
                if !k.clo.is_imm()
                    && let Obj::Fwd(new_clo) = self.nodes[k.clo.0 as usize]
                {
                    k.clo = new_clo;
                    next.insert(k, v);
                }
            }
            *clo_memo = next;
        }

        std::mem::swap(&mut self.nodes, &mut self.to_nodes);
        std::mem::swap(&mut self.args, &mut self.to_args);
        self.to_nodes.clear();
        self.to_args.clear();
        let limit = gc_node_limit();
        self.node_limit = limit.max(self.nodes.len().saturating_mul(2));
        self.arg_limit = limit
            .saturating_mul(2)
            .max(self.args.len().saturating_mul(2));
    }

    fn cheney_scan(&mut self, scan: &mut usize) {
        while *scan < self.to_nodes.len() {
            let obj = self.to_nodes[*scan];
            match obj {
                Obj::Clo {
                    arity,
                    body,
                    env_start,
                    env_len,
                } => {
                    let new_start = self.copy_arg_slice(env_start, env_len);
                    self.to_nodes[*scan] = Obj::Clo {
                        arity,
                        body,
                        env_start: new_start,
                        env_len,
                    };
                }
                Obj::App {
                    def_id,
                    args_start,
                    args_len,
                } => {
                    let new_start = self.copy_arg_slice(args_start, args_len);
                    self.to_nodes[*scan] = Obj::App {
                        def_id,
                        args_start: new_start,
                        args_len,
                    };
                }
                Obj::Thunk {
                    ir,
                    env_start,
                    env_len,
                } => {
                    let new_start = self.copy_arg_slice(env_start, env_len);
                    self.to_nodes[*scan] = Obj::Thunk {
                        ir,
                        env_start: new_start,
                        env_len,
                    };
                }
                Obj::Nat(_) => {}
                Obj::Fwd(_) | Obj::Ind(_) => unreachable!("unreachable variant in to-space"),
            }
            *scan += 1;
        }
    }

    fn copy_arg_slice(&mut self, old_start: u32, len: u16) -> u32 {
        let new_start = self.to_args.len() as u32;
        let len = len as usize;
        if len == 0 {
            return new_start;
        }
        let old = old_start as usize;
        for i in 0..len {
            let old_h = self.args[old + i];
            let new_h = self.copy_handle(old_h);
            self.to_args.push(new_h);
        }
        new_start
    }

    #[inline]
    fn copy_handle(&mut self, mut h: H) -> H {
        loop {
            if h.is_imm() {
                return h;
            }
            match self.nodes[h.0 as usize] {
                Obj::Ind(next) => h = next,
                Obj::Fwd(new_h) => return new_h,
                obj => {
                    let new_h = H(self.to_nodes.len() as u32);
                    self.to_nodes.push(obj);
                    self.nodes[h.0 as usize] = Obj::Fwd(new_h);
                    return new_h;
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pure small-data function memoization (`(def_id, small_args) -> small_val`)

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum SmallVal {
    None,
    Bool(bool),
    Nat(u64),
    BigNat(NatId),
    Ctor {
        def_id: u32,
        total_args: u8,
        pos0: u8,
        val0: u64,
        pos1: u8,
        val1: u64,
    },
}

const NO_POS: u8 = u8::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct MemoKey {
    def_id: u32,
    arity: u8,
    args: [SmallVal; 4],
}

const MEMO_BITS: u32 = 13;
const MEMO_SIZE: usize = 1 << MEMO_BITS;
const MAX_CLO_MEMO: usize = 16_384;
const MAX_REC_MEMO: usize = 16_384;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CloMemoKey {
    clo: H,
    arity: u8,
    args: [SmallVal; 4],
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum CapturedKey {
    Small(SmallVal),
    Handle(H),
    Clo0(u16, IrId),
    Clo1Handle(u16, IrId, H),
    Clo1Small(u16, IrId, SmallVal),
}

impl CapturedKey {
    fn copy_handles(&mut self, heap: &mut Heap) {
        match self {
            Self::Handle(h) | Self::Clo1Handle(_, _, h) => *h = heap.copy_handle(*h),
            _ => {}
        }
    }

    fn forward_live(self, old_nodes: &[Obj]) -> Option<Self> {
        match self {
            Self::Handle(h) => {
                if h.is_imm() {
                    Some(Self::Handle(h))
                } else if let Obj::Fwd(nh) = old_nodes[h.0 as usize] {
                    Some(Self::Handle(nh))
                } else {
                    None
                }
            }
            Self::Clo1Handle(arity, ir, h) => {
                if h.is_imm() {
                    Some(Self::Clo1Handle(arity, ir, h))
                } else if let Obj::Fwd(nh) = old_nodes[h.0 as usize] {
                    Some(Self::Clo1Handle(arity, ir, nh))
                } else {
                    None
                }
            }
            other => Some(other),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum ClosedArgKey {
    Imm(H),
    Thunk0(IrId),
    Thunk1(IrId, CapturedKey),
    Clo0(u16, IrId),
    Clo1(u16, IrId, CapturedKey),
    App0(u32),
}

impl ClosedArgKey {
    fn copy_handles(&mut self, heap: &mut Heap) {
        match self {
            Self::Thunk1(_, ck) | Self::Clo1(_, _, ck) => ck.copy_handles(heap),
            _ => {}
        }
    }

    fn forward_live(self, old_nodes: &[Obj]) -> Option<Self> {
        match self {
            Self::Thunk1(ir, ck) => Some(Self::Thunk1(ir, ck.forward_live(old_nodes)?)),
            Self::Clo1(arity, ir, ck) => Some(Self::Clo1(arity, ir, ck.forward_live(old_nodes)?)),
            other => Some(other),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct RecMemoKey {
    rec_def: u32,
    nil_key: ClosedArgKey,
    step_key: ClosedArgKey,
    major: H,
}

struct FnMemo {
    slots: Vec<(u32, MemoKey, SmallVal)>,
    epoch: u32,
}

impl FnMemo {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            epoch: 1,
        }
    }

    #[inline]
    fn clear(&mut self) {
        if self.epoch == u32::MAX {
            self.epoch = 1;
            self.slots.clear();
        } else {
            self.epoch += 1;
        }
    }

    #[inline]
    fn idx(key: &MemoKey) -> usize {
        use std::hash::{BuildHasher, Hash, Hasher};
        let mut h = crate::hash::FxBuild::default().build_hasher();
        key.hash(&mut h);
        (h.finish().wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - MEMO_BITS)) as usize
    }

    #[inline]
    fn get(&self, key: &MemoKey) -> Option<SmallVal> {
        let &(ep, ref k, v) = self.slots.get(Self::idx(key))?;
        if ep == self.epoch && k == key {
            Some(v)
        } else {
            None
        }
    }

    #[inline]
    fn insert(&mut self, key: MemoKey, val: SmallVal) {
        if self.slots.is_empty() {
            let dummy = MemoKey {
                def_id: 0,
                arity: 0,
                args: [SmallVal::None; 4],
            };
            self.slots = vec![(0, dummy, SmallVal::None); MEMO_SIZE];
        }
        let idx = Self::idx(&key);
        self.slots[idx] = (self.epoch, key, val);
    }
}

// ---------------------------------------------------------------------------
// Iterative continuation frames

enum Frame {
    UpdateThunk(H),
    Apply {
        arg_base: usize,
        arg_count: usize,
    },
    Proj {
        ctor_def: u32,
        num_params: u16,
        num_fields: u16,
        field_idx: u16,
    },
    RecMajor {
        rec_def: u32,
        arg_base: usize,
        arg_count: usize,
    },
    QuotMajor {
        fn_arg: H,
        arg_base: usize,
        arg_count: usize,
    },
    NativeFirst {
        op: NatOp,
        second: H,
        succs: u64,
    },
    NativeSecond {
        op: NatOp,
        first_small: Option<u64>,
        first_big: Option<NatId>,
        succs: u64,
    },
    Native2B {
        op: NatOp,
        b_ir: IrId,
        env_base: usize,
        succs: u64,
    },
    IfBool {
        on_false: IrId,
        on_true: IrId,
        env_base: usize,
    },
    CaseNat {
        on_zero: IrId,
        on_succ: IrId,
        env_base: usize,
    },
    CaseList {
        on_nil: IrId,
        on_cons: IrId,
        env_base: usize,
    },
    MemoFinish,
    /// The bottom of a nested `run_whnf` (`Machine::run_nested`).
    Stop,
    CloMemoFinish,
    RecMemoFinish,
}

const _: () = assert!(std::mem::size_of::<Frame>() <= 40);

struct Stuck;
type R<T> = Result<T, Stuck>;

/// Persistent per-worker compiled IR and reusable evaluation buffers for
/// `fast_eval`, eliminating repeated `Compiler::new()` recompilations and
/// `Heap` allocations across calls.
pub(super) struct FastEvalState {
    compiler: Compiler,
    heap: Heap,
    nats: NatStore,
    memo: FnMemo,
    clo_memo: HashMap<CloMemoKey, SmallVal>,
    clo_memo_bodies: Vec<IrId>,
    rec_memo: HashMap<RecMemoKey, H>,
    frames: Vec<Frame>,
    memo_keys: Vec<MemoKey>,
    clo_memo_keys: Vec<(CloMemoKey, IrId)>,
    rec_memo_keys: Vec<RecMemoKey>,
    arg_stack: Vec<H>,
    cur_env: Vec<H>,
    env_save: Vec<H>,
    tmp_args: Vec<H>,
    cafs: Vec<Option<H>>,
    closed_cafs: Vec<Option<H>>,
    closed_cafs_touched: Vec<u32>,
    compare_roots: Vec<H>,
    /// Snapshot metadata for soundness invalidation across `order_limit` / `env` changes.
    env_len: usize,
    order_limit: Option<u32>,
    has_nat: bool,
    has_bool: bool,
}

impl FastEvalState {
    fn new() -> Self {
        Self {
            compiler: Compiler::new(),
            heap: Heap::new(),
            nats: NatStore::default(),
            memo: FnMemo::new(),
            clo_memo: HashMap::default(),
            clo_memo_bodies: Vec::with_capacity(8),
            rec_memo: HashMap::default(),
            frames: Vec::with_capacity(256),
            memo_keys: Vec::new(),
            clo_memo_keys: Vec::new(),
            rec_memo_keys: Vec::new(),
            arg_stack: Vec::with_capacity(512),
            cur_env: Vec::with_capacity(64),
            env_save: Vec::with_capacity(256),
            tmp_args: Vec::with_capacity(64),
            cafs: Vec::new(),
            closed_cafs: Vec::new(),
            closed_cafs_touched: Vec::new(),
            compare_roots: Vec::new(),
            env_len: 0,
            order_limit: None,
            has_nat: false,
            has_bool: false,
        }
    }

    fn prepare_for(&mut self, kernel: &Kernel) {
        let env_len = kernel.env_count();
        let order_limit = kernel.order_limit;
        let has_nat = kernel.has_nat();
        let has_bool = kernel.is_canonical_bool();
        let order_regressed = match (self.order_limit, order_limit) {
            (Some(prev), Some(cur)) => cur < prev,
            (None, Some(_)) => true,
            (Some(_), None) => false,
            (None, None) => false,
        };
        let need_full_reset = env_len < self.env_len
            || self.has_nat != has_nat
            || self.has_bool != has_bool
            || order_regressed
            || self.compiler.ir.len() >= MAX_IR_NODES
            || self.compiler.ir_exhausted
            || self.compiler.defs.len() > 8_192
            || self.nats.bytes() > (8 << 20);
        if need_full_reset {
            let keep_proof_fields = self.compiler.keep_proof_fields;
            self.compiler = Compiler::new();
            self.compiler.keep_proof_fields = keep_proof_fields;
            self.nats.clear();
            self.cafs.clear();
            self.closed_cafs.clear();
            self.closed_cafs_touched.clear();
        } else {
            // Always clear transient ExprId -> IrId cache so overlay arena
            // truncations can never alias a stale ExprId.
            self.compiler.expr_cache.clear();
            if self.order_limit != order_limit || self.env_len != env_len {
                // `order_limit` / `env_len` grew monotonically: constants that
                // were previously invisible (`DefKind::Stuck`) may now be visible.
                for (i, kind) in self.compiler.defs.iter_mut().enumerate() {
                    if matches!(kind, DefKind::Stuck) {
                        *kind = DefKind::Unresolved(self.compiler.def_names[i]);
                    }
                }
            }
        }
        self.env_len = env_len;
        self.order_limit = order_limit;
        self.has_nat = has_nat;
        self.has_bool = has_bool;

        // Clear per-evaluation heap & stacks while retaining warm capacities
        // (capped to avoid RSS bloat after an unusually large single evaluation).
        if self.heap.nodes.capacity() > 65_536 {
            self.heap = Heap::new();
        } else {
            self.heap.nodes.clear();
            self.heap.args.clear();
            self.heap.to_nodes.clear();
            self.heap.to_args.clear();
        }
        if self.frames.capacity() > 65_536 {
            self.frames = Vec::with_capacity(256);
        } else {
            self.frames.clear();
        }
        self.memo_keys.clear();
        self.clo_memo_keys.clear();
        self.rec_memo_keys.clear();
        self.arg_stack.clear();
        self.cur_env.clear();
        self.env_save.clear();
        self.tmp_args.clear();
        self.compare_roots.clear();
        self.cafs.fill(None);
        for idx in self.closed_cafs_touched.drain(..) {
            self.closed_cafs[idx as usize] = None;
        }
        self.memo.clear();
        if self.clo_memo.capacity() > 16_384 {
            self.clo_memo = HashMap::default();
        } else {
            self.clo_memo.clear();
        }
        self.clo_memo_bodies.clear();
        if self.rec_memo.capacity() > 16_384 {
            self.rec_memo = HashMap::default();
        } else {
            self.rec_memo.clear();
        }
    }
}

struct Machine<'a> {
    kernel: &'a mut Kernel,
    pub(super) compiler: Compiler,
    heap: Heap,
    nats: NatStore,
    memo: FnMemo,
    clo_memo: HashMap<CloMemoKey, SmallVal>,
    clo_memo_bodies: Vec<IrId>,
    rec_memo: HashMap<RecMemoKey, H>,
    frames: Vec<Frame>,
    memo_keys: Vec<MemoKey>,
    clo_memo_keys: Vec<(CloMemoKey, IrId)>,
    rec_memo_keys: Vec<RecMemoKey>,
    arg_stack: Vec<H>,
    cur_env: Vec<H>,
    env_save: Vec<H>,
    tmp_args: Vec<H>,
    /// Shared thunks for 0-arg constant definitions (CAFs), evaluated at most once.
    cafs: Vec<Option<H>>,
    /// Shared thunks for closed compound IR subexpressions (`ir_capture == 0`)
    /// evaluated inside lambdas (full laziness / closed-subexpression sharing).
    closed_cafs: Vec<Option<H>>,
    closed_cafs_touched: Vec<u32>,
    /// GC-rooted worklist for `disprove_equal`.
    compare_roots: Vec<H>,
    /// Bloom filter of closure handles already applied at least once since the
    /// last GC/reset, so one-shot closures skip `clo_memo` lookup & insertion.
    clo_seen: [u64; 32],
    gc_mask: u64,
    /// When true, free `Local`s and opaque theorems propagate as neutral values
    /// (used exclusively by `fast_eval_disprove_open`).
    allow_locals: bool,
    steps: u64,
    step_limit: u64,
    saved_env_len: usize,
    saved_order_limit: Option<u32>,
    saved_has_nat: bool,
    saved_has_bool: bool,
}

impl<'a> Machine<'a> {
    #[cfg(test)]
    fn new(kernel: &'a mut Kernel) -> Self {
        let mut st = FastEvalState::new();
        st.prepare_for(kernel);
        Self::from_state(kernel, st)
    }

    fn from_state(kernel: &'a mut Kernel, st: FastEvalState) -> Self {
        Self {
            kernel,
            compiler: st.compiler,
            heap: st.heap,
            nats: st.nats,
            memo: st.memo,
            clo_memo: st.clo_memo,
            clo_memo_bodies: st.clo_memo_bodies,
            rec_memo: st.rec_memo,
            frames: st.frames,
            memo_keys: st.memo_keys,
            clo_memo_keys: st.clo_memo_keys,
            rec_memo_keys: st.rec_memo_keys,
            arg_stack: st.arg_stack,
            cur_env: st.cur_env,
            env_save: st.env_save,
            tmp_args: st.tmp_args,
            cafs: st.cafs,
            closed_cafs: st.closed_cafs,
            closed_cafs_touched: st.closed_cafs_touched,
            compare_roots: st.compare_roots,
            clo_seen: [0; 32],
            gc_mask: if gc_node_limit() <= 256 { 0 } else { 255 },
            allow_locals: false,
            steps: 0,
            step_limit: FAST_STEP_LIMIT,
            saved_env_len: st.env_len,
            saved_order_limit: st.order_limit,
            saved_has_nat: st.has_nat,
            saved_has_bool: st.has_bool,
        }
    }

    fn into_state(self) -> (&'a mut Kernel, FastEvalState) {
        let st = FastEvalState {
            compiler: self.compiler,
            heap: self.heap,
            nats: self.nats,
            memo: self.memo,
            clo_memo: self.clo_memo,
            clo_memo_bodies: self.clo_memo_bodies,
            rec_memo: self.rec_memo,
            frames: self.frames,
            memo_keys: self.memo_keys,
            clo_memo_keys: self.clo_memo_keys,
            rec_memo_keys: self.rec_memo_keys,
            arg_stack: self.arg_stack,
            cur_env: self.cur_env,
            env_save: self.env_save,
            tmp_args: self.tmp_args,
            cafs: self.cafs,
            closed_cafs: self.closed_cafs,
            closed_cafs_touched: self.closed_cafs_touched,
            compare_roots: self.compare_roots,
            env_len: self.saved_env_len,
            order_limit: self.saved_order_limit,
            has_nat: self.saved_has_nat,
            has_bool: self.saved_has_bool,
        };
        (self.kernel, st)
    }

    #[inline]
    fn get_or_init_caf(&mut self, def_id: u32, body: IrId) -> H {
        let idx = def_id as usize;
        if idx >= self.cafs.len() {
            self.cafs.resize(idx + 1, None);
        }
        if let Some(h) = self.cafs[idx] {
            return h;
        }
        let th = self.heap.alloc(Obj::Thunk {
            ir: body,
            env_start: 0,
            env_len: 0,
        });
        self.cafs[idx] = Some(th);
        th
    }

    #[inline]
    fn get_or_init_closed_ir(&mut self, ir: IrId) -> H {
        let idx = ir.0 as usize;
        if idx >= self.closed_cafs.len() {
            self.closed_cafs.resize(idx + 1, None);
        }
        if let Some(h) = self.closed_cafs[idx] {
            return self.heap.deref(h);
        }
        let th = self.heap.alloc(Obj::Thunk {
            ir,
            env_start: 0,
            env_len: 0,
        });
        self.closed_cafs[idx] = Some(th);
        self.closed_cafs_touched.push(ir.0);
        th
    }

    #[cold]
    #[inline(never)]
    fn try_enter_closed_caf(&mut self, ir: IrId) -> Option<H> {
        let idx = ir.0 as usize;
        if let Some(Some(existing)) = self.closed_cafs.get(idx).copied() {
            let h = self.heap.deref(existing);
            let same_unforced = !h.is_imm()
                && matches!(
                    self.heap.nodes[h.0 as usize],
                    Obj::Thunk { ir: th_ir, .. } if th_ir == ir
                );
            if !same_unforced {
                return Some(h);
            }
            return None;
        }
        if idx >= self.closed_cafs.len() {
            self.closed_cafs.resize(idx + 1, None);
        }
        let th = self.heap.alloc(Obj::Thunk {
            ir,
            env_start: 0,
            env_len: 0,
        });
        self.closed_cafs[idx] = Some(th);
        self.closed_cafs_touched.push(ir.0);
        self.frames.push(Frame::UpdateThunk(th));
        None
    }

    #[inline(always)]
    fn ensure_resolved(&mut self, def_id: u32) {
        if matches!(
            self.compiler.defs[def_id as usize],
            DefKind::Unresolved(_)
        ) {
            self.compiler
                .resolve_def(self.kernel, &mut self.nats, def_id);
        }
    }

    #[inline(always)]
    fn tick(&mut self) -> R<()> {
        self.steps += 1;
        if (self.steps & 255) == 0
            && (self.steps > self.step_limit || self.frames.len() > MAX_FRAME_DEPTH - 256)
        {
            return Err(Stuck);
        }
        Ok(())
    }

    #[inline(always)]
    fn maybe_gc(&mut self) -> R<()> {
        if (self.steps & self.gc_mask) == 0 && self.heap.needs_gc() {
            return self.collect_gc_checked();
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn collect_gc_checked(&mut self) -> R<()> {
        self.collect_gc();
        if self.heap.nodes.len() > (1 << 24) {
            return Err(Stuck);
        }
        Ok(())
    }

    #[inline(always)]
    fn save_env(&mut self, need: usize) -> usize {
        let env_base = self.env_save.len();
        let start = self.cur_env.len() - need;
        if need <= 4 {
            self.env_save.reserve(need);
            for i in 0..need {
                self.env_save.push(self.cur_env[start + i]);
            }
        } else {
            self.env_save.extend_from_slice(&self.cur_env[start..]);
        }
        env_base
    }

    #[cold]
    #[inline(never)]
    fn collect_gc(&mut self) {
        self.heap.collect(
            &mut self.arg_stack,
            &mut self.frames,
            &mut self.clo_memo_keys,
            &mut self.rec_memo_keys,
            &mut self.cur_env,
            &mut self.env_save,
            &mut self.cafs,
            &mut self.closed_cafs,
            &self.closed_cafs_touched,
            &mut self.rec_memo,
            &mut self.clo_memo,
            &mut self.compare_roots,
        );
        self.clo_seen = [0; 32];
    }

    #[inline(always)]
    fn make_nat_u64(&mut self, n: u64) -> H {
        if n < SMALL_NAT_LIMIT as u64 {
            H::small_nat(n as u32)
        } else {
            let id = self.nats.small(n);
            self.heap.alloc(Obj::Nat(id))
        }
    }

    #[inline]
    fn extract_captured_key(&mut self, h: H) -> CapturedKey {
        const OVERFLOW: u64 = 1u64 << 63;
        let h = self.heap.deref(h);
        if let Some(sv) = self.extract_small(h) {
            return CapturedKey::Small(sv);
        }
        if !h.is_imm()
            && let Obj::Clo {
                arity,
                body,
                env_start,
                env_len,
            } = self.heap.nodes[h.0 as usize]
        {
            if env_len == 0 {
                return CapturedKey::Clo0(arity, body);
            }
            let mask = self.compiler.free_bvars(body, arity);
            if mask == 0 {
                return CapturedKey::Clo0(arity, body);
            }
            if (mask & OVERFLOW) == 0 && mask.count_ones() == 1 {
                let k = mask.trailing_zeros() as usize;
                if k < env_len as usize {
                    let slot = env_start as usize + env_len as usize - 1 - k;
                    let inner = self.heap.deref(self.heap.args[slot]);
                    if let Some(sv) = self.extract_small(inner) {
                        return CapturedKey::Clo1Small(arity, body, sv);
                    }
                    return CapturedKey::Clo1Handle(arity, body, inner);
                }
            }
        }
        CapturedKey::Handle(h)
    }

    #[inline]
    fn extract_closed_key(&mut self, h: H) -> Option<ClosedArgKey> {
        const OVERFLOW: u64 = 1u64 << 63;
        if h.is_imm() {
            return Some(ClosedArgKey::Imm(h));
        }
        match self.heap.nodes[h.0 as usize] {
            Obj::Thunk {
                ir,
                env_start,
                env_len,
            } => {
                if env_len == 0 {
                    return Some(ClosedArgKey::Thunk0(ir));
                }
                let mask = self.compiler.free_bvars(ir, 0);
                if mask == 0 {
                    Some(ClosedArgKey::Thunk0(ir))
                } else if (mask & OVERFLOW) == 0 && mask.count_ones() == 1 {
                    let k = mask.trailing_zeros() as usize;
                    if k < env_len as usize {
                        let slot = env_start as usize + env_len as usize - 1 - k;
                        let captured = self.heap.args[slot];
                        Some(ClosedArgKey::Thunk1(ir, self.extract_captured_key(captured)))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Obj::Clo {
                arity,
                body,
                env_start,
                env_len,
            } => {
                if env_len == 0 {
                    return Some(ClosedArgKey::Clo0(arity, body));
                }
                let mask = self.compiler.free_bvars(body, arity);
                if mask == 0 {
                    Some(ClosedArgKey::Clo0(arity, body))
                } else if (mask & OVERFLOW) == 0 && mask.count_ones() == 1 {
                    let k = mask.trailing_zeros() as usize;
                    if k < env_len as usize {
                        let slot = env_start as usize + env_len as usize - 1 - k;
                        let captured = self.heap.args[slot];
                        Some(ClosedArgKey::Clo1(
                            arity,
                            body,
                            self.extract_captured_key(captured),
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            Obj::App {
                def_id,
                args_len: 0,
                ..
            } => Some(ClosedArgKey::App0(def_id)),
            _ => None,
        }
    }

    /// Encode a heap value as a `SmallVal` if it is already a pure small data value
    /// (without forcing any thunks!).
    fn extract_small(&self, h: H) -> Option<SmallVal> {
        let h = self.heap.deref(h);
        if let Some(n) = h.as_small_nat() {
            return Some(SmallVal::Nat(n as u64));
        }
        if let Some(b) = h.as_bool() {
            return Some(SmallVal::Bool(b));
        }
        if h.is_imm() {
            return None;
        }
        match self.heap.nodes[h.0 as usize] {
            Obj::Nat(id) => Some(match self.nats.as_small(id) {
                Some(n) => SmallVal::Nat(n),
                None => SmallVal::BigNat(id),
            }),
            Obj::App {
                def_id,
                args_start,
                args_len,
            } => {
                if !matches!(self.compiler.defs[def_id as usize], DefKind::Ctor { .. }) {
                    return None;
                }
                let len = args_len as usize;
                if len > 16 {
                    return None;
                }
                let start = args_start as usize;
                let mut pos0 = NO_POS;
                let mut val0 = 0u64;
                let mut pos1 = NO_POS;
                let mut val1 = 0u64;
                for i in 0..len {
                    let arg = self.heap.deref(self.heap.args[start + i]);
                    if arg == H::ERASED {
                        continue;
                    }
                    let n = if let Some(s) = arg.as_small_nat() {
                        s as u64
                    } else if !arg.is_imm()
                        && let Obj::Nat(id) = self.heap.nodes[arg.0 as usize]
                    {
                        self.nats.as_small(id)?
                    } else {
                        return None;
                    };
                    if pos0 == NO_POS {
                        pos0 = i as u8;
                        val0 = n;
                    } else if pos1 == NO_POS {
                        pos1 = i as u8;
                        val1 = n;
                    } else {
                        return None;
                    }
                }
                Some(SmallVal::Ctor {
                    def_id,
                    total_args: len as u8,
                    pos0,
                    val0,
                    pos1,
                    val1,
                })
            }
            _ => None,
        }
    }

    /// Reconstruct a handle from a cached `SmallVal`.
    fn materialize_small(&mut self, val: SmallVal) -> H {
        match val {
            SmallVal::None => H::ERASED,
            SmallVal::Bool(b) => H::from_bool(b),
            SmallVal::Nat(n) => self.make_nat_u64(n),
            SmallVal::BigNat(id) => self.heap.alloc(Obj::Nat(id)),
            SmallVal::Ctor {
                def_id,
                total_args,
                pos0,
                val0,
                pos1,
                val1,
            } => {
                if total_args == 0 {
                    if def_id == self.compiler.bool_true_def {
                        return H::BOOL_TRUE;
                    }
                    if def_id == self.compiler.bool_false_def {
                        return H::BOOL_FALSE;
                    }
                }
                let len = total_args as usize;
                let mut buf = [H::ERASED; 16];
                if pos0 != NO_POS {
                    buf[pos0 as usize] = self.make_nat_u64(val0);
                }
                if pos1 != NO_POS {
                    buf[pos1 as usize] = self.make_nat_u64(val1);
                }
                let (args_start, args_len) = self.heap.push_args(&buf[..len]);
                self.heap.alloc(Obj::App {
                    def_id,
                    args_start,
                    args_len,
                })
            }
        }
    }

    #[inline]
    fn eval_lam(&mut self, arity: u16, body: IrId, capture: u16) -> H {
        let need = (capture as usize).min(self.cur_env.len());
        let slice = &self.cur_env[self.cur_env.len() - need..];
        let (env_start, env_len) = self.heap.push_args(slice);
        self.heap.alloc(Obj::Clo {
            arity,
            body,
            env_start,
            env_len,
        })
    }

    #[inline]
    fn eval_eta_wrap(
        &mut self,
        arity: u16,
        outer_var: u16,
        drop_mask: u64,
        fallback_lam: IrId,
    ) -> H {
        let len = self.cur_env.len();
        if (outer_var as usize) < len {
            let target = self.heap.deref(self.cur_env[len - 1 - outer_var as usize]);
            if !target.is_imm()
                && let Obj::Clo {
                    arity: ca,
                    body: cb,
                    ..
                } = self.heap.nodes[target.0 as usize]
                && ca == arity
                && (self.compiler.clo_used_mask(cb, ca) & drop_mask) == 0
            {
                return target;
            }
        }
        if let Ir::Lam {
            arity: fa,
            body: fb,
            capture: fc,
        } = self.compiler.ir[fallback_lam.0 as usize]
        {
            return self.eval_lam(fa, fb, fc);
        }
        H::STUCK
    }

    /// Evaluate a cheap argument IR node directly without allocating a `Thunk`,
    /// returning `None` if it requires lazy thunking.
    #[inline]
    fn try_cheap_arg(&mut self, arg_ir: IrId) -> Option<H> {
        match self.compiler.ir[arg_ir.0 as usize] {
            Ir::Erased => Some(H::ERASED),
            Ir::Stuck => Some(H::STUCK),
            Ir::Local(id) => Some(H::local(id)),
            Ir::Bvar(idx) => Some(self.cur_env[self.cur_env.len() - 1 - idx as usize]),
            Ir::SmallNat(n) => Some(H::small_nat(n)),
            Ir::Bool(b) => Some(H::from_bool(b)),
            Ir::Nat(id) => Some(self.heap.alloc(Obj::Nat(id))),
            Ir::App {
                head,
                args_start,
                args_len: 1,
            } if self.kernel.has_nat() => {
                if let Ir::Const(d) = self.compiler.ir[head.0 as usize]
                    && d == self.compiler.nat_succ_def
                {
                    let inner = self.compiler.ir_args[args_start as usize];
                    if let Some(n) = self.try_imm_small_nat(inner)
                        && n + 1 < SMALL_NAT_LIMIT
                    {
                        return Some(H::small_nat(n + 1));
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Build a handle for `ir` in `cur_env`. Immediates, `Bvar`s, `Lam`s,
    /// `EtaWrap`s, 0-arg `Ctor`s, `Nat.succ` of small Nats, partial `Def`s of
    /// cheap args, and saturated `Ctor`s of cheap args are built directly
    /// without `Thunk`.
    #[inline]
    fn make_thunk(&mut self, ir: IrId) -> H {
        let node = self.compiler.ir[ir.0 as usize];
        match node {
            Ir::Erased => H::ERASED,
            Ir::Stuck => H::STUCK,
            Ir::Local(id) => H::local(id),
            Ir::Bvar(idx) => {
                let len = self.cur_env.len();
                self.cur_env[len - 1 - idx as usize]
            }
            Ir::SmallNat(n) => H::small_nat(n),
            Ir::Bool(b) => H::from_bool(b),
            Ir::Nat(id) => self.heap.alloc(Obj::Nat(id)),
            Ir::Native2 { op, a, b } => {
                if let (Some(x), Some(y)) =
                    (self.try_imm_small_nat(a), self.try_imm_small_nat(b))
                    && let Some(val) = arithmetic::compute_small(op, x as u64, y as u64)
                {
                    match val {
                        NatValue::Small(r) if r < SMALL_NAT_LIMIT as u64 => {
                            return H::small_nat(r as u32);
                        }
                        NatValue::Bool(yes) => return H::from_bool(yes),
                        _ => {}
                    }
                }
                let need =
                    (self.compiler.ir_capture[ir.0 as usize] as usize).min(self.cur_env.len());
                let slice = &self.cur_env[self.cur_env.len() - need..];
                let (env_start, env_len) = self.heap.push_args(slice);
                self.heap.alloc(Obj::Thunk {
                    ir,
                    env_start,
                    env_len,
                })
            }
            Ir::Lam {
                arity,
                body,
                capture,
            } => {
                if !self.cur_env.is_empty() && self.compiler.ir_capture[ir.0 as usize] == 0 {
                    return self.get_or_init_closed_ir(ir);
                }
                self.eval_lam(arity, body, capture)
            }
            Ir::EtaWrap {
                arity,
                outer_var,
                drop_mask,
                fallback_lam,
            } => self.eval_eta_wrap(arity, outer_var, drop_mask, fallback_lam),
            Ir::Const(def_id) => {
                self.ensure_resolved(def_id);
                match self.compiler.defs[def_id as usize] {
                    DefKind::Ctor {
                        num_params: 0,
                        num_fields: 0,
                        ..
                    } => self.heap.alloc(Obj::App {
                        def_id,
                        args_start: 0,
                        args_len: 0,
                    }),
                    DefKind::Def { arity: 0, body, .. } => self.get_or_init_caf(def_id, body),
                    DefKind::Def {
                        arity,
                        pure_memo: true,
                        ..
                    } if arity > 0 => self.heap.alloc(Obj::App {
                        def_id,
                        args_start: 0,
                        args_len: 0,
                    }),
                    _ => self.heap.alloc(Obj::Thunk {
                        ir,
                        env_start: 0,
                        env_len: 0,
                    }),
                }
            }
            Ir::App {
                head,
                args_start,
                args_len,
            } => {
                if !self.cur_env.is_empty() && self.compiler.ir_capture[ir.0 as usize] == 0 {
                    return self.get_or_init_closed_ir(ir);
                }
                if let Ir::Const(def_id) = self.compiler.ir[head.0 as usize] {
                    // Fold `Nat.succ n` directly to unboxed `H::small_nat(n + 1)`!
                    if def_id == self.compiler.nat_succ_def
                        && args_len == 1
                        && self.kernel.has_nat()
                    {
                        let inner = self.compiler.ir_args[args_start as usize];
                        if let Some(n) = self.try_imm_small_nat(inner)
                            && n + 1 < SMALL_NAT_LIMIT
                        {
                            return H::small_nat(n + 1);
                        }
                    }
                    self.ensure_resolved(def_id);
                    match self.compiler.defs[def_id as usize] {
                        DefKind::Ctor {
                            num_params,
                            num_fields,
                            proof_mask,
                        } if args_len == num_params + num_fields && args_len <= 16 => {
                            let count = args_len as usize;
                            let np = num_params as usize;
                            let mut buf = [std::mem::MaybeUninit::<H>::uninit(); 16];
                            for slot in buf.iter_mut().take(np) {
                                slot.write(H::ERASED);
                            }
                            let mut cheap = true;
                            for i in np..count {
                                let fi = i - np;
                                if fi < 64 && ((proof_mask >> fi) & 1) != 0 {
                                    buf[i].write(H::ERASED);
                                    continue;
                                }
                                let arg_ir = self.compiler.ir_args[args_start as usize + i];
                                if let Some(h) = self.try_cheap_arg(arg_ir) {
                                    buf[i].write(h);
                                } else {
                                    cheap = false;
                                    break;
                                }
                            }
                            if cheap {
                                let slice = unsafe {
                                    std::slice::from_raw_parts(buf.as_ptr() as *const H, count)
                                };
                                let (as_start, as_len) = self.heap.push_args(slice);
                                return self.heap.alloc(Obj::App {
                                    def_id,
                                    args_start: as_start,
                                    args_len: as_len,
                                });
                            }
                        }
                        // Partial `Def` application with cheap args is already a value!
                        DefKind::Def {
                            arity,
                            body,
                            pure_memo,
                            ..
                        } if args_len < arity && args_len <= 16 => {
                            let count = args_len as usize;
                            let mut buf = [std::mem::MaybeUninit::<H>::uninit(); 16];
                            let mut cheap = true;
                            for (i, slot) in buf.iter_mut().enumerate().take(count) {
                                let arg_ir = self.compiler.ir_args[args_start as usize + i];
                                if let Some(h) = self.try_cheap_arg(arg_ir) {
                                    slot.write(h);
                                } else {
                                    cheap = false;
                                    break;
                                }
                            }
                            if cheap {
                                let slice = unsafe {
                                    std::slice::from_raw_parts(buf.as_ptr() as *const H, count)
                                };
                                let (env_start, env_len) = self.heap.push_args(slice);
                                if pure_memo {
                                    return self.heap.alloc(Obj::App {
                                        def_id,
                                        args_start: env_start,
                                        args_len: env_len,
                                    });
                                }
                                return self.heap.alloc(Obj::Clo {
                                    arity: arity - args_len,
                                    body,
                                    env_start,
                                    env_len,
                                });
                            }
                        }
                        _ => {}
                    }
                }
                let need =
                    (self.compiler.ir_capture[ir.0 as usize] as usize).min(self.cur_env.len());
                let slice = &self.cur_env[self.cur_env.len() - need..];
                let (env_start, env_len) = self.heap.push_args(slice);
                self.heap.alloc(Obj::Thunk {
                    ir,
                    env_start,
                    env_len,
                })
            }
            Ir::Let { .. } | Ir::Proj { .. } => {
                if !self.cur_env.is_empty() && self.compiler.ir_capture[ir.0 as usize] == 0 {
                    return self.get_or_init_closed_ir(ir);
                }
                let need =
                    (self.compiler.ir_capture[ir.0 as usize] as usize).min(self.cur_env.len());
                let slice = &self.cur_env[self.cur_env.len() - need..];
                let (env_start, env_len) = self.heap.push_args(slice);
                self.heap.alloc(Obj::Thunk {
                    ir,
                    env_start,
                    env_len,
                })
            }
            _ => {
                let need =
                    (self.compiler.ir_capture[ir.0 as usize] as usize).min(self.cur_env.len());
                let slice = &self.cur_env[self.cur_env.len() - need..];
                let (env_start, env_len) = self.heap.push_args(slice);
                self.heap.alloc(Obj::Thunk {
                    ir,
                    env_start,
                    env_len,
                })
            }
        }
    }

    fn make_app_from_stack(&mut self, def_id: u32, arg_base: usize) -> H {
        let count = self.arg_stack.len() - arg_base;
        if count == 0 {
            if def_id == self.compiler.bool_true_def {
                return H::BOOL_TRUE;
            }
            if def_id == self.compiler.bool_false_def {
                return H::BOOL_FALSE;
            }
        }
        let Some((args_start, args_len)) = self.heap.try_push_args(&self.arg_stack[arg_base..])
        else {
            self.arg_stack.truncate(arg_base);
            return H::STUCK;
        };
        self.arg_stack.truncate(arg_base);
        self.erase_ctor_fields(def_id, args_start, count);
        self.heap.alloc(Obj::App {
            def_id,
            args_start,
            args_len,
        })
    }


    #[inline]
    fn erase_ctor_fields(&mut self, def_id: u32, args_start: u32, count: usize) {
        if let DefKind::Ctor {
            num_params,
            num_fields,
            proof_mask,
        } = self.compiler.defs[def_id as usize]
            && count == num_params as usize + num_fields as usize
        {
            let start = args_start as usize;
            let np = num_params as usize;
            for i in 0..np {
                self.heap.args[start + i] = H::ERASED;
            }
            if proof_mask != 0 {
                let nf = (num_fields as usize).min(64);
                for i in 0..nf {
                    if ((proof_mask >> i) & 1) != 0 {
                        self.heap.args[start + np + i] = H::ERASED;
                    }
                }
            }
        }
    }

    /// Try to evaluate `ir` purely from already-evaluated values in `cur_env`
    /// to an unboxed `u32` small Nat (never forces thunks, never allocates).
    #[inline]
    fn try_imm_small_nat(&self, ir: IrId) -> Option<u32> {
        match self.compiler.ir[ir.0 as usize] {
            Ir::SmallNat(n) => Some(n),
            Ir::Bvar(idx) => {
                let h = self
                    .heap
                    .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                h.as_small_nat()
            }
            Ir::Proj {
                ctor_def,
                num_params,
                num_fields,
                field_idx,
                target,
            } => {
                if let Ir::Bvar(idx) = self.compiler.ir[target.0 as usize] {
                    let h = self
                        .heap
                        .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                    if !h.is_imm()
                        && let Obj::App {
                            def_id,
                            args_start,
                            args_len,
                        } = self.heap.nodes[h.0 as usize]
                        && def_id == ctor_def
                        && args_len == num_params + num_fields
                    {
                        let field = self.heap.deref(
                            self.heap.args[args_start as usize
                                + num_params as usize
                                + field_idx as usize],
                        );
                        return field.as_small_nat();
                    }
                }
                None
            }
            Ir::Native2 { op, a, b } => {
                let x = self.try_imm_small_nat(a)?;
                let y = self.try_imm_small_nat(b)?;
                match arithmetic::compute_small(op, x as u64, y as u64)? {
                    NatValue::Small(r) if r < SMALL_NAT_LIMIT as u64 => Some(r as u32),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Try to evaluate `ir` purely from already-evaluated values in `cur_env`
    /// to a `bool` (never forces thunks, never allocates).
    #[inline]
    fn try_imm_bool(&self, ir: IrId) -> Option<bool> {
        match self.compiler.ir[ir.0 as usize] {
            Ir::Bool(b) => Some(b),
            Ir::Bvar(idx) => {
                let h = self
                    .heap
                    .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                h.as_bool()
            }
            Ir::Proj {
                ctor_def,
                num_params,
                num_fields,
                field_idx,
                target,
            } => {
                if let Ir::Bvar(idx) = self.compiler.ir[target.0 as usize] {
                    let h = self
                        .heap
                        .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                    if !h.is_imm()
                        && let Obj::App {
                            def_id,
                            args_start,
                            args_len,
                        } = self.heap.nodes[h.0 as usize]
                        && def_id == ctor_def
                        && args_len == num_params + num_fields
                    {
                        let field = self.heap.deref(
                            self.heap.args[args_start as usize
                                + num_params as usize
                                + field_idx as usize],
                        );
                        return field.as_bool();
                    }
                }
                None
            }
            Ir::Native2 { op, a, b } => {
                let x = self.try_imm_small_nat(a)?;
                let y = self.try_imm_small_nat(b)?;
                match arithmetic::compute_small(op, x as u64, y as u64)? {
                    NatValue::Bool(yes) => Some(yes),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    #[inline]
    fn finish_small_native(&mut self, op: NatOp, x: u64, y: u64) -> R<H> {
        if let Some(val) = arithmetic::compute_small(op, x, y) {
            return Ok(match val {
                NatValue::Small(r) => self.make_nat_u64(r),
                NatValue::Bool(yes) => H::from_bool(yes),
                NatValue::Big(_) => unreachable!(),
            });
        }
        let a = self.nats.small(x);
        let b = self.nats.small(y);
        let outcome = self
            .nats
            .compute(op, a, b, &self.kernel.arena)
            .map_err(|_| Stuck)?;
        Ok(match outcome {
            NatOutcome::Nat(id) => {
                if let Some(n) = self.nats.as_small(id)
                    && n < SMALL_NAT_LIMIT as u64
                {
                    H::small_nat(n as u32)
                } else {
                    self.heap.alloc(Obj::Nat(id))
                }
            }
            NatOutcome::Bool(yes) => H::from_bool(yes),
        })
    }

    fn eval_bool(&mut self, root: H) -> Option<bool> {
        let val = self.run_whnf(root).ok()?;
        let val = self.heap.deref(val);
        if let Some(b) = val.as_bool() {
            return Some(b);
        }
        if !val.is_imm()
            && let Obj::App {
                def_id,
                args_len: 0,
                ..
            } = self.heap.nodes[val.0 as usize]
        {
            if def_id == self.compiler.bool_true_def {
                return Some(true);
            }
            if def_id == self.compiler.bool_false_def {
                return Some(false);
            }
        }
        None
    }

    fn extract_nat_head(&self, h: H) -> Option<NatHead> {
        if let Some(n) = h.as_small_nat() {
            return Some(NatHead::Small(n));
        }
        if h.is_imm() {
            return None;
        }
        match self.heap.nodes[h.0 as usize] {
            Obj::Nat(id) => Some(NatHead::Big(id)),
            Obj::App {
                def_id,
                args_len: 0,
                ..
            } if def_id == self.compiler.nat_zero_def => Some(NatHead::Small(0)),
            Obj::App {
                def_id,
                args_start,
                args_len: 1,
            } if def_id == self.compiler.nat_succ_def => {
                Some(NatHead::Succ(self.heap.args[args_start as usize]))
            }
            _ => None,
        }
    }

    fn extract_bool_head(&self, h: H) -> Option<bool> {
        if let Some(b) = h.as_bool() {
            return Some(b);
        }
        if !h.is_imm()
            && let Obj::App {
                def_id,
                args_len: 0,
                ..
            } = self.heap.nodes[h.0 as usize]
        {
            if def_id == self.compiler.bool_true_def {
                return Some(true);
            }
            if def_id == self.compiler.bool_false_def {
                return Some(false);
            }
        }
        None
    }

    /// Return `true` only when `a` and `b` are provably not definitionally
    /// equal because they evaluate to distinct literals or distinct saturated
    /// constructors of a non-`Prop` inductive at the same non-proof data path.
    /// Returns `false` whenever inconclusive (never produces a false accept).
    fn disprove_equal(&mut self, a: H, b: H) -> bool {
        let has_nat = self.kernel.has_nat();
        let has_bool = self.kernel.is_canonical_bool();
        self.compare_roots.clear();
        self.compare_roots.push(b);
        self.compare_roots.push(a);
        while self.compare_roots.len() >= 2 {
            let x = self.compare_roots.pop().unwrap();
            let x = self.heap.deref(x);
            let y_peek = self.heap.deref(*self.compare_roots.last().unwrap());
            if x == y_peek {
                self.compare_roots.pop();
                continue;
            }
            self.cur_env.clear();
            let Ok(vx) = self.run_whnf(x) else {
                self.compare_roots.clear();
                return false;
            };
            // `y` stayed rooted in `compare_roots` across `run_whnf(x)`.
            let y = self.compare_roots.pop().unwrap();
            self.compare_roots.push(vx);
            self.cur_env.clear();
            let Ok(vy) = self.run_whnf(y) else {
                self.compare_roots.clear();
                return false;
            };
            let vx = self.heap.deref(self.compare_roots.pop().unwrap());
            let vy = self.heap.deref(vy);
            if vx == vy {
                continue;
            }
            if has_nat
                && let (Some(nx), Some(ny)) =
                    (self.extract_nat_head(vx), self.extract_nat_head(vy))
            {
                match (nx, ny) {
                    (NatHead::Small(m), NatHead::Small(n)) => {
                        if m != n {
                            self.compare_roots.clear();
                            return true;
                        }
                    }
                    (NatHead::Small(m), NatHead::Big(id))
                    | (NatHead::Big(id), NatHead::Small(m)) => {
                        let m_id = self.nats.small(u64::from(m));
                        match self.nats.equal(m_id, id, &self.kernel.arena) {
                            Ok(true) => {}
                            Ok(false) => {
                                self.compare_roots.clear();
                                return true;
                            }
                            Err(_) => {
                                self.compare_roots.clear();
                                return false;
                            }
                        }
                    }
                    (NatHead::Big(ia), NatHead::Big(ib)) => {
                        match self.nats.equal(ia, ib, &self.kernel.arena) {
                            Ok(true) => {}
                            Ok(false) => {
                                self.compare_roots.clear();
                                return true;
                            }
                            Err(_) => {
                                self.compare_roots.clear();
                                return false;
                            }
                        }
                    }
                    (NatHead::Succ(_), NatHead::Small(0))
                    | (NatHead::Small(0), NatHead::Succ(_)) => {
                        self.compare_roots.clear();
                        return true;
                    }
                    (NatHead::Succ(p), NatHead::Small(n)) => {
                        self.compare_roots.push(H::small_nat(n - 1));
                        self.compare_roots.push(p);
                    }
                    (NatHead::Small(n), NatHead::Succ(q)) => {
                        self.compare_roots.push(q);
                        self.compare_roots.push(H::small_nat(n - 1));
                    }
                    (NatHead::Succ(p), NatHead::Big(id)) => {
                        if self.nats.is_zero(id) {
                            self.compare_roots.clear();
                            return true;
                        }
                        let Ok(pred) = self.nats.pred(id, &self.kernel.arena) else {
                            self.compare_roots.clear();
                            return false;
                        };
                        let pred_h = if let Some(s) = self.nats.as_small(pred)
                            && s < SMALL_NAT_LIMIT as u64
                        {
                            H::small_nat(s as u32)
                        } else {
                            self.heap.alloc(Obj::Nat(pred))
                        };
                        self.compare_roots.push(pred_h);
                        self.compare_roots.push(p);
                    }
                    (NatHead::Big(id), NatHead::Succ(q)) => {
                        if self.nats.is_zero(id) {
                            self.compare_roots.clear();
                            return true;
                        }
                        let Ok(pred) = self.nats.pred(id, &self.kernel.arena) else {
                            self.compare_roots.clear();
                            return false;
                        };
                        let pred_h = if let Some(s) = self.nats.as_small(pred)
                            && s < SMALL_NAT_LIMIT as u64
                        {
                            H::small_nat(s as u32)
                        } else {
                            self.heap.alloc(Obj::Nat(pred))
                        };
                        self.compare_roots.push(q);
                        self.compare_roots.push(pred_h);
                    }
                    (NatHead::Succ(p), NatHead::Succ(q)) => {
                        self.compare_roots.push(q);
                        self.compare_roots.push(p);
                    }
                }
                continue;
            }
            if has_bool
                && let (Some(bx), Some(by)) =
                    (self.extract_bool_head(vx), self.extract_bool_head(vy))
            {
                if bx != by {
                    self.compare_roots.clear();
                    return true;
                }
                continue;
            }
            if !vx.is_imm()
                && !vy.is_imm()
                && let (
                    Obj::App {
                        def_id: dx,
                        args_start: sx,
                        args_len: lx,
                    },
                    Obj::App {
                        def_id: dy,
                        args_start: sy,
                        args_len: ly,
                    },
                ) = (self.heap.nodes[vx.0 as usize], self.heap.nodes[vy.0 as usize])
            {
                let cx = self.compiler.def_names[dx as usize];
                let cy = self.compiler.def_names[dy as usize];
                if let (
                    Some((cx_params, cx_fields, cx_data)),
                    Some((cy_params, cy_fields, cy_data)),
                ) = (
                    self.kernel.constructor_info(&cx),
                    self.kernel.constructor_info(&cy),
                ) && lx as usize == cx_params + cx_fields
                    && ly as usize == cy_params + cy_fields
                    && cx_data
                    && cy_data
                {
                    if cx != cy {
                        self.compare_roots.clear();
                        return true;
                    }
                    self.kernel.ensure_proof_fields(cx);
                    let proofs = self
                        .kernel
                        .proof_fields
                        .get(&cx)
                        .or_else(|| self.kernel.local_proof_fields.get(&cx));
                    // Cheap-first field order: a mismatch in any field refutes
                    // the pair, so compare fields whose heads are already
                    // known (immediates / evaluated constructor applications)
                    // before thunk fields that need full evaluation. Without
                    // this, `(expensive, false) = (expensive', true)` evaluates
                    // both expensive fields before seeing the cheap mismatch.
                    let mut cheap: Vec<(H, H)> = Vec::new();
                    let mut costly: Vec<(H, H)> = Vec::new();
                    for i in 0..cx_fields {
                        if proofs.is_some_and(|p| p.get(i).copied().unwrap_or(false)) {
                            continue;
                        }
                        let px = self.heap.args[sx as usize + cx_params + i];
                        let py = self.heap.args[sy as usize + cy_params + i];
                        let head_known = |h: H| {
                            let h = self.heap.deref(h);
                            h.is_imm()
                                || matches!(
                                    self.heap.nodes[h.0 as usize],
                                    Obj::App { .. } | Obj::Nat(_)
                                )
                        };
                        if head_known(px) && head_known(py) {
                            cheap.push((px, py));
                        } else {
                            costly.push((px, py));
                        }
                    }
                    for (px, py) in costly.iter().rev().chain(cheap.iter().rev()) {
                        self.compare_roots.push(*py);
                        self.compare_roots.push(*px);
                    }
                    continue;
                }
            }
            self.compare_roots.clear();
            return false;
        }
        self.compare_roots.clear();
        false
    }

    fn run_whnf(&mut self, start: H) -> R<H> {
        let mut mode = EvalMode::Force(start);
        loop {
            match mode {
                EvalMode::Force(mut h) => {
                    self.tick()?;
                    h = self.heap.deref(h);
                    if h == H::ERASED || h == H::STUCK {
                        return Err(Stuck);
                    }
                    if h.is_imm() {
                        mode = EvalMode::Return(h);
                        continue;
                    }
                    match self.heap.nodes[h.0 as usize] {
                        Obj::Thunk {
                            ir,
                            env_start,
                            env_len,
                        } => {
                            self.frames.push(Frame::UpdateThunk(h));
                            self.cur_env.clear();
                            let el = env_len as usize;
                            if el > 0 {
                                let s = env_start as usize;
                                if el <= 4 {
                                    self.cur_env.reserve(el);
                                    for i in 0..el {
                                        self.cur_env.push(self.heap.args[s + i]);
                                    }
                                } else {
                                    self.cur_env.extend_from_slice(&self.heap.args[s..s + el]);
                                }
                            }
                            mode = EvalMode::Eval(ir);
                        }
                        Obj::Nat(_) | Obj::Clo { .. } => {
                            mode = EvalMode::Return(h);
                        }
                        Obj::App {
                            def_id,
                            args_start,
                            args_len,
                        } => {
                            self.ensure_resolved(def_id);
                            match &self.compiler.defs[def_id as usize] {
                                DefKind::Ctor { .. }
                                | DefKind::QuotMk
                                | DefKind::Opaque
                                | DefKind::Stuck => {
                                    mode = EvalMode::Return(h);
                                }
                                &DefKind::Def { arity, .. } if args_len < arity => {
                                    mode = EvalMode::Return(h);
                                }
                                &DefKind::Rec { major_at, .. } if args_len <= major_at => {
                                    mode = EvalMode::Return(h);
                                }
                                _ => {
                                    // Update reducible `Obj::App` in place so shared
                                    // lazy calls (e.g. `Nat.brecOn`'s `ih`) are never
                                    // recomputed!
                                    self.frames.push(Frame::UpdateThunk(h));
                                    let arg_base = self.arg_stack.len();
                                    let s = args_start as usize;
                                    let count = args_len as usize;
                                    self.arg_stack
                                        .extend_from_slice(&self.heap.args[s..s + count]);
                                    mode = self.dispatch_def(def_id, arg_base, count)?;
                                }
                            }
                        }
                        Obj::Ind(_) | Obj::Fwd(_) => unreachable!(),
                    }
                }

                EvalMode::Eval(ir) => {
                    self.tick()?;
                    self.maybe_gc()?;
                    let node = self.compiler.ir[ir.0 as usize];
                    match node {
                        Ir::Erased => return Err(Stuck),
                        Ir::Bvar(idx) => {
                            let len = self.cur_env.len();
                            if idx as usize >= len {
                                return Err(Stuck);
                            }
                            let val = self.cur_env[len - 1 - idx as usize];
                            mode = EvalMode::Force(val);
                        }
                        Ir::SmallNat(n) => {
                            mode = EvalMode::Return(H::small_nat(n));
                        }
                        Ir::Bool(b) => {
                            mode = EvalMode::Return(H::from_bool(b));
                        }
                        Ir::Nat(id) => {
                            let val = self.heap.alloc(Obj::Nat(id));
                            mode = EvalMode::Return(val);
                        }
                        Ir::Const(def_id) => {
                            self.ensure_resolved(def_id);
                            let arg_base = self.arg_stack.len();
                            mode = self.dispatch_def(def_id, arg_base, 0)?;
                        }
                        Ir::Lam {
                            arity,
                            body,
                            capture,
                        } => {
                            if !self.cur_env.is_empty()
                                && self.compiler.ir_capture[ir.0 as usize] == 0
                                && let Some(h) = self.try_enter_closed_caf(ir)
                            {
                                mode = EvalMode::Return(h);
                                continue;
                            }
                            let clo = self.eval_lam(arity, body, capture);
                            mode = EvalMode::Return(clo);
                        }
                        Ir::EtaWrap {
                            arity,
                            outer_var,
                            drop_mask,
                            fallback_lam,
                        } => {
                            let clo = self.eval_eta_wrap(arity, outer_var, drop_mask, fallback_lam);
                            if clo == H::STUCK {
                                return Err(Stuck);
                            }
                            mode = EvalMode::Return(clo);
                        }
                        Ir::Let { val, body } => {
                            if !self.cur_env.is_empty()
                                && self.compiler.ir_capture[ir.0 as usize] == 0
                                && let Some(h) = self.try_enter_closed_caf(ir)
                            {
                                mode = EvalMode::Return(h);
                                continue;
                            }
                            let th = self.make_thunk(val);
                            self.cur_env.push(th);
                            mode = EvalMode::Eval(body);
                        }
                        Ir::Proj {
                            ctor_def,
                            num_params,
                            num_fields,
                            field_idx,
                            target,
                        } => {
                            if !self.cur_env.is_empty()
                                && self.compiler.ir_capture[ir.0 as usize] == 0
                                && let Some(h) = self.try_enter_closed_caf(ir)
                            {
                                mode = EvalMode::Return(h);
                                continue;
                            }
                            // Fast-path: `target` is a `Bvar` already evaluated to `ctor_def`!
                            if let Ir::Bvar(idx) = self.compiler.ir[target.0 as usize] {
                                let h = self
                                    .heap
                                    .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                                if !h.is_imm()
                                    && let Obj::App {
                                        def_id,
                                        args_start,
                                        args_len,
                                    } = self.heap.nodes[h.0 as usize]
                                    && def_id == ctor_def
                                    && args_len == num_params + num_fields
                                {
                                    let field = self.heap.args[args_start as usize
                                        + num_params as usize
                                        + field_idx as usize];
                                    mode = EvalMode::Force(field);
                                    continue;
                                }
                            }
                            self.frames.push(Frame::Proj {
                                ctor_def,
                                num_params,
                                num_fields,
                                field_idx,
                            });
                            mode = EvalMode::Eval(target);
                        }
                        Ir::Native2 { op, a, b } => {
                            if self.allow_locals && op == NatOp::Beq {
                                // `Nat.beq x y` matches on `y` in both `0` and `succ`
                                // branches, so an irreducible neutral `y` makes the
                                // whole `Nat.beq` stuck on `Nat.rec` without evaluating `x`.
                                let b_neutral = match self.compiler.ir[b.0 as usize] {
                                    Ir::Local(_) => true,
                                    Ir::Bvar(idx) => self
                                        .heap
                                        .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize])
                                        .is_local_neutral(),
                                    _ => false,
                                };
                                if b_neutral {
                                    mode = EvalMode::Return(H::NEUTRAL_NAT_REC);
                                    continue;
                                }
                            }
                            let xa = self.try_imm_small_nat(a);
                            let yb = self.try_imm_small_nat(b);
                            match (xa, yb) {
                                (Some(x), Some(y)) => {
                                    let res = self.finish_small_native(op, x as u64, y as u64)?;
                                    mode = EvalMode::Return(res);
                                }
                                (Some(x), None) => {
                                    self.frames.push(Frame::NativeSecond {
                                        op,
                                        first_small: Some(x as u64),
                                        first_big: None,
                                        succs: 0,
                                    });
                                    mode = EvalMode::Eval(b);
                                }
                                (None, Some(y)) => {
                                    self.frames.push(Frame::NativeFirst {
                                        op,
                                        second: H::small_nat(y),
                                        succs: 0,
                                    });
                                    mode = EvalMode::Eval(a);
                                }
                                (None, None) => {
                                    let need = (self.compiler.ir_capture[b.0 as usize] as usize)
                                        .min(self.cur_env.len());
                                    let env_base = self.save_env(need);
                                    self.frames.push(Frame::Native2B {
                                        op,
                                        b_ir: b,
                                        env_base,
                                        succs: 0,
                                    });
                                    mode = EvalMode::Eval(a);
                                }
                            }
                        }
                        Ir::IfBool {
                            cond,
                            on_false,
                            on_true,
                        } => {
                            // Zero-frame fast path when `cond` evaluates immediately!
                            if let Some(yes) = self.try_imm_bool(cond) {
                                mode = EvalMode::Eval(if yes { on_true } else { on_false });
                                continue;
                            }
                            let need = self.compiler.ir_capture[on_false.0 as usize]
                                .max(self.compiler.ir_capture[on_true.0 as usize])
                                as usize;
                            let need = need.min(self.cur_env.len());
                            let env_base = self.save_env(need);
                            self.frames.push(Frame::IfBool {
                                on_false,
                                on_true,
                                env_base,
                            });
                            mode = EvalMode::Eval(cond);
                        }
                        Ir::CaseNat {
                            target,
                            on_zero,
                            on_succ,
                        } => {
                            // Zero-frame fast path when `target` is already a small Nat!
                            if let Some(n) = self.try_imm_small_nat(target) {
                                if n == 0 {
                                    mode = EvalMode::Eval(on_zero);
                                } else {
                                    self.cur_env.push(H::small_nat(n - 1));
                                    mode = EvalMode::Eval(on_succ);
                                }
                                continue;
                            }
                            let need = self.compiler.ir_capture[on_zero.0 as usize]
                                .max(self.compiler.ir_capture[on_succ.0 as usize].saturating_sub(1))
                                as usize;
                            let need = need.min(self.cur_env.len());
                            let env_base = self.save_env(need);
                            self.frames.push(Frame::CaseNat {
                                on_zero,
                                on_succ,
                                env_base,
                            });
                            mode = EvalMode::Eval(target);
                        }
                        Ir::CaseList {
                            target,
                            on_nil,
                            on_cons,
                        } => {
                            // Zero-frame fast path when `target` is a `Bvar` already pointing to
                            // `List.nil` or `List.cons`!
                            if let Ir::Bvar(idx) = self.compiler.ir[target.0 as usize] {
                                let h = self
                                    .heap
                                    .deref(self.cur_env[self.cur_env.len() - 1 - idx as usize]);
                                if !h.is_imm()
                                    && let Obj::App {
                                        def_id,
                                        args_start,
                                        args_len,
                                    } = self.heap.nodes[h.0 as usize]
                                {
                                    if def_id == self.compiler.list_nil_def && args_len == 1 {
                                        mode = EvalMode::Eval(on_nil);
                                        continue;
                                    }
                                    if def_id == self.compiler.list_cons_def && args_len == 3 {
                                        let s = args_start as usize;
                                        let hd = self.heap.args[s + 1];
                                        let tl = self.heap.args[s + 2];
                                        self.cur_env.push(hd);
                                        self.cur_env.push(tl);
                                        mode = EvalMode::Eval(on_cons);
                                        continue;
                                    }
                                }
                            }
                            let need = self.compiler.ir_capture[on_nil.0 as usize]
                                .max(self.compiler.ir_capture[on_cons.0 as usize].saturating_sub(2))
                                as usize;
                            let need = need.min(self.cur_env.len());
                            let env_base = self.save_env(need);
                            self.frames.push(Frame::CaseList {
                                on_nil,
                                on_cons,
                                env_base,
                            });
                            mode = EvalMode::Eval(target);
                        }
                        Ir::App {
                            head,
                            args_start,
                            args_len,
                        } => {
                            if !self.cur_env.is_empty()
                                && self.compiler.ir_capture[ir.0 as usize] == 0
                                && let Some(h) = self.try_enter_closed_caf(ir)
                            {
                                mode = EvalMode::Return(h);
                                continue;
                            }
                            let arg_base = self.arg_stack.len();
                            let count = args_len as usize;
                            if let Ir::Const(def_id) = self.compiler.ir[head.0 as usize] {
                                if def_id == self.compiler.nat_succ_def
                                    && count == 1
                                    && self.kernel.has_nat()
                                {
                                    let inner = self.compiler.ir_args[args_start as usize];
                                    if let Some(n) = self.try_imm_small_nat(inner)
                                        && n + 1 < SMALL_NAT_LIMIT
                                    {
                                        mode = EvalMode::Return(H::small_nat(n + 1));
                                        continue;
                                    }
                                }
                                self.ensure_resolved(def_id);
                                match self.compiler.defs[def_id as usize] {
                                    DefKind::Ctor {
                                        num_params,
                                        num_fields,
                                        proof_mask,
                                    } if count == num_params as usize + num_fields as usize => {
                                        let np = num_params as usize;
                                        let (as_start, as_len) = if count <= 16 {
                                            let mut buf = [std::mem::MaybeUninit::<H>::uninit(); 16];
                                            for slot in buf.iter_mut().take(np) {
                                                slot.write(H::ERASED);
                                            }
                                            for i in np..count {
                                                let fi = i - np;
                                                let h = if fi < 64 && ((proof_mask >> fi) & 1) != 0 {
                                                    H::ERASED
                                                } else {
                                                    let arg_ir =
                                                        self.compiler.ir_args[args_start as usize + i];
                                                    self.make_thunk(arg_ir)
                                                };
                                                buf[i].write(h);
                                            }
                                            let slice = unsafe {
                                                std::slice::from_raw_parts(
                                                    buf.as_ptr() as *const H,
                                                    count,
                                                )
                                            };
                                            self.heap.push_args(slice)
                                        } else {
                                            for i in 0..count {
                                                let h = if i < np
                                                    || (i - np < 64
                                                        && ((proof_mask >> (i - np)) & 1) != 0)
                                                {
                                                    H::ERASED
                                                } else {
                                                    let arg_ir =
                                                        self.compiler.ir_args[args_start as usize + i];
                                                    self.make_thunk(arg_ir)
                                                };
                                                self.arg_stack.push(h);
                                            }
                                            let r = self.heap.push_args(&self.arg_stack[arg_base..]);
                                            self.arg_stack.truncate(arg_base);
                                            r
                                        };
                                        let val = self.heap.alloc(Obj::App {
                                            def_id,
                                            args_start: as_start,
                                            args_len: as_len,
                                        });
                                        mode = EvalMode::Return(val);
                                        continue;
                                    }
                                    DefKind::Def {
                                        arity,
                                        body,
                                        used_mask,
                                        memo_budget: 0,
                                        ..
                                    } if count == arity as usize && count <= 16 => {
                                        let mut buf = [std::mem::MaybeUninit::<H>::uninit(); 16];
                                        for (i, slot) in buf.iter_mut().enumerate().take(count) {
                                            let h = if i < 64 && ((used_mask >> i) & 1) == 0 {
                                                H::ERASED
                                            } else {
                                                let arg_ir =
                                                    self.compiler.ir_args[args_start as usize + i];
                                                self.make_thunk(arg_ir)
                                            };
                                            slot.write(h);
                                        }
                                        let slice = unsafe {
                                            std::slice::from_raw_parts(
                                                buf.as_ptr() as *const H,
                                                count,
                                            )
                                        };
                                        self.cur_env.clear();
                                        self.cur_env.extend_from_slice(slice);
                                        mode = EvalMode::Eval(body);
                                        continue;
                                    }
                                    _ => {}
                                }
                                for i in 0..count {
                                    let arg_ir = self.compiler.ir_args[args_start as usize + i];
                                    let th = self.make_thunk(arg_ir);
                                    self.arg_stack.push(th);
                                }
                                mode = self.dispatch_def(def_id, arg_base, count)?;
                                continue;
                            }
                            // Fast-path: `head` is a `Bvar` already evaluated to `Clo`/`App`!
                            if let Ir::Bvar(idx) = self.compiler.ir[head.0 as usize] {
                                let len = self.cur_env.len();
                                if (idx as usize) < len {
                                    let fun = self.heap.deref(self.cur_env[len - 1 - idx as usize]);
                                    if !fun.is_imm()
                                        && matches!(
                                            self.heap.nodes[fun.0 as usize],
                                            Obj::Clo { .. } | Obj::App { .. }
                                        )
                                    {
                                        for i in 0..count {
                                            let arg_ir =
                                                self.compiler.ir_args[args_start as usize + i];
                                            let th = self.make_thunk(arg_ir);
                                            self.arg_stack.push(th);
                                        }
                                        mode = self.apply_value(fun, arg_base, count)?;
                                        continue;
                                    }
                                }
                            }
                            for i in 0..count {
                                let arg_ir = self.compiler.ir_args[args_start as usize + i];
                                let th = self.make_thunk(arg_ir);
                                self.arg_stack.push(th);
                            }
                            self.frames.push(Frame::Apply {
                                arg_base,
                                arg_count: count,
                            });
                            mode = EvalMode::Eval(head);
                        }
                        Ir::Local(id) => {
                            if !self.allow_locals {
                                return Err(Stuck);
                            }
                            mode = EvalMode::Return(H::local(id));
                        }
                        Ir::Stuck => return Err(Stuck),
                    }
                }

                EvalMode::Return(mut val) => {
                    let Some(frame) = self.frames.pop() else {
                        return Ok(val);
                    };
                    match frame {
                        Frame::UpdateThunk(th) => {
                            let target = self.heap.deref(val);
                            self.heap.nodes[th.0 as usize] = Obj::Ind(target);
                            mode = EvalMode::Return(target);
                        }
                        Frame::Stop => return Ok(val),
                        Frame::MemoFinish => {
                            let key = self.memo_keys.pop().expect("memo key stack");
                            if let Some(small) = self.extract_small(val) {
                                self.memo.insert(key, small);
                            }
                            mode = EvalMode::Return(val);
                        }
                        Frame::CloMemoFinish => {
                            let (key, body) = self.clo_memo_keys.pop().expect("clo memo key stack");
                            if let Some(pos) =
                                self.clo_memo_bodies.iter().rposition(|&b| b == body)
                            {
                                self.clo_memo_bodies.remove(pos);
                            }
                            if self.clo_memo.len() < MAX_CLO_MEMO
                                && let Some(small) = self.extract_small(val)
                            {
                                self.clo_memo.insert(key, small);
                            }
                            mode = EvalMode::Return(val);
                        }
                        Frame::RecMemoFinish => {
                            let key = self.rec_memo_keys.pop().expect("rec memo key stack");
                            let target = self.heap.deref(val);
                            if self.rec_memo.len() < MAX_REC_MEMO {
                                self.rec_memo.insert(key, target);
                            }
                            mode = EvalMode::Return(target);
                        }
                        Frame::IfBool {
                            on_false,
                            on_true,
                            env_base,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                self.env_save.truncate(env_base);
                                mode = EvalMode::Return(H::NEUTRAL_BOOL_REC);
                                continue;
                            }
                            let yes = if let Some(b) = val.as_bool() {
                                b
                            } else if !val.is_imm()
                                && let Obj::App {
                                    def_id,
                                    args_len: 0,
                                    ..
                                } = self.heap.nodes[val.0 as usize]
                            {
                                if def_id == self.compiler.bool_true_def {
                                    true
                                } else if def_id == self.compiler.bool_false_def {
                                    false
                                } else {
                                    return Err(Stuck);
                                }
                            } else {
                                return Err(Stuck);
                            };
                            self.restore_env(env_base);
                            mode = EvalMode::Eval(if yes { on_true } else { on_false });
                        }
                        Frame::CaseNat {
                            on_zero,
                            on_succ,
                            env_base,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                self.env_save.truncate(env_base);
                                mode = EvalMode::Return(H::neutral_nat_rec_for(val));
                                continue;
                            }
                            let pred = if let Some(n) = val.as_small_nat() {
                                if n == 0 {
                                    None
                                } else {
                                    Some(H::small_nat(n - 1))
                                }
                            } else if val.is_imm() {
                                return Err(Stuck);
                            } else {
                                match self.heap.nodes[val.0 as usize] {
                                    Obj::Nat(id) => {
                                        if self.nats.is_zero(id) {
                                            None
                                        } else {
                                            let p = self
                                                .nats
                                                .pred(id, &self.kernel.arena)
                                                .map_err(|_| Stuck)?;
                                            Some(if let Some(s) = self.nats.as_small(p)
                                                && s < SMALL_NAT_LIMIT as u64
                                            {
                                                H::small_nat(s as u32)
                                            } else {
                                                self.heap.alloc(Obj::Nat(p))
                                            })
                                        }
                                    }
                                    Obj::App {
                                        def_id,
                                        args_len: 0,
                                        ..
                                    } if def_id == self.compiler.nat_zero_def => None,
                                    Obj::App {
                                        def_id,
                                        args_start,
                                        args_len: 1,
                                    } if def_id == self.compiler.nat_succ_def => {
                                        Some(self.heap.args[args_start as usize])
                                    }
                                    _ => return Err(Stuck),
                                }
                            };
                            self.restore_env(env_base);
                            if let Some(p) = pred {
                                self.cur_env.push(p);
                                mode = EvalMode::Eval(on_succ);
                            } else {
                                mode = EvalMode::Eval(on_zero);
                            }
                        }
                        Frame::CaseList {
                            on_nil,
                            on_cons,
                            env_base,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                self.env_save.truncate(env_base);
                                mode = EvalMode::Return(H::NEUTRAL_LIST_REC);
                                continue;
                            }
                            if val.is_imm() {
                                return Err(Stuck);
                            }
                            match self.heap.nodes[val.0 as usize] {
                                Obj::App {
                                    def_id,
                                    args_len: 1,
                                    ..
                                } if def_id == self.compiler.list_nil_def => {
                                    self.restore_env(env_base);
                                    mode = EvalMode::Eval(on_nil);
                                }
                                Obj::App {
                                    def_id,
                                    args_start,
                                    args_len: 3,
                                } if def_id == self.compiler.list_cons_def => {
                                    let s = args_start as usize;
                                    let hd = self.heap.args[s + 1];
                                    let tl = self.heap.args[s + 2];
                                    self.restore_env(env_base);
                                    self.cur_env.push(hd);
                                    self.cur_env.push(tl);
                                    mode = EvalMode::Eval(on_cons);
                                }
                                _ => return Err(Stuck),
                            }
                        }
                        Frame::Proj {
                            ctor_def,
                            num_params,
                            num_fields,
                            field_idx,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                mode = EvalMode::Return(H::NEUTRAL_PROJ);
                                continue;
                            }
                            if val.is_imm() {
                                return Err(Stuck);
                            }
                            match self.heap.nodes[val.0 as usize] {
                                Obj::App {
                                    def_id,
                                    args_start,
                                    args_len,
                                } if def_id == ctor_def
                                    && args_len == num_params + num_fields =>
                                {
                                    let field = self.heap.args[args_start as usize
                                        + num_params as usize
                                        + field_idx as usize];
                                    mode = EvalMode::Force(field);
                                }
                                _ => return Err(Stuck),
                            }
                        }
                        Frame::Apply {
                            arg_base,
                            arg_count,
                        } => {
                            mode = self.apply_value(val, arg_base, arg_count)?;
                        }
                        Frame::RecMajor {
                            rec_def,
                            arg_base,
                            arg_count,
                        } => {
                            mode = self.finish_rec(rec_def, val, arg_base, arg_count)?;
                        }
                        Frame::QuotMajor {
                            fn_arg,
                            arg_base,
                            arg_count,
                        } => {
                            val = self.heap.deref(val);
                            if val.is_imm() {
                                return Err(Stuck);
                            }
                            match self.heap.nodes[val.0 as usize] {
                                Obj::App {
                                    def_id,
                                    args_start,
                                    args_len: 3,
                                } if def_id == self.compiler.quot_mk_def => {
                                    let inner = self.heap.args[args_start as usize + 2];
                                    self.arg_stack.insert(arg_base, inner);
                                    self.frames.push(Frame::Apply {
                                        arg_base,
                                        arg_count: arg_count + 1,
                                    });
                                    mode = EvalMode::Force(fn_arg);
                                }
                                _ => return Err(Stuck),
                            }
                        }
                        Frame::Native2B {
                            op,
                            b_ir,
                            env_base,
                            succs,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                self.cur_env.clear();
                                self.cur_env.extend_from_slice(&self.env_save[env_base..]);
                                self.env_save.truncate(env_base);
                                let first_h = self.wrap_nat_succs(val, succs)?;
                                let b_th = self.make_thunk(b_ir);
                                mode = self.eval_native_fallback(op, first_h, b_th)?;
                                continue;
                            }
                            let (first_small, first_big) = if let Some(n) = val.as_small_nat() {
                                let x = (n as u64).checked_add(succs).ok_or(Stuck)?;
                                (Some(x), None)
                            } else if val.is_imm() {
                                return Err(Stuck);
                            } else {
                                match self.heap.nodes[val.0 as usize] {
                                    Obj::Nat(id) => {
                                        let first = self
                                            .nats
                                            .add_small(id, succs, &self.kernel.arena)
                                            .map_err(|_| Stuck)?;
                                        (self.nats.as_small(first), Some(first))
                                    }
                                    Obj::App {
                                        def_id,
                                        args_len: 0,
                                        ..
                                    } if def_id == self.compiler.nat_zero_def => {
                                        (Some(succs), None)
                                    }
                                    Obj::App {
                                        def_id,
                                        args_start,
                                        args_len: 1,
                                    } if def_id == self.compiler.nat_succ_def
                                        && succs < (1 << 16) =>
                                    {
                                        let inner = self.heap.args[args_start as usize];
                                        self.frames.push(Frame::Native2B {
                                            op,
                                            b_ir,
                                            env_base,
                                            succs: succs + 1,
                                        });
                                        mode = EvalMode::Force(inner);
                                        continue;
                                    }
                                    _ => return Err(Stuck),
                                }
                            };
                            self.restore_env(env_base);
                            self.frames.push(Frame::NativeSecond {
                                op,
                                first_small,
                                first_big,
                                succs: 0,
                            });
                            mode = EvalMode::Eval(b_ir);
                        }
                        Frame::NativeFirst { op, second, succs } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                let first_h = self.wrap_nat_succs(val, succs)?;
                                mode = self.eval_native_fallback(op, first_h, second)?;
                                continue;
                            }
                            if let Some(n) = val.as_small_nat() {
                                let first_u64 = (n as u64).checked_add(succs).ok_or(Stuck)?;
                                // Fast path: if `second` is already a small Nat, finish immediately!
                                let sec_d = self.heap.deref(second);
                                if let Some(m) = sec_d.as_small_nat() {
                                    let res =
                                        self.finish_small_native(op, first_u64, m as u64)?;
                                    mode = EvalMode::Return(res);
                                    continue;
                                }
                                self.frames.push(Frame::NativeSecond {
                                    op,
                                    first_small: Some(first_u64),
                                    first_big: None,
                                    succs: 0,
                                });
                                mode = EvalMode::Force(second);
                                continue;
                            }
                            if val.is_imm() {
                                return Err(Stuck);
                            }
                            match self.heap.nodes[val.0 as usize] {
                                Obj::Nat(id) => {
                                    let first = self
                                        .nats
                                        .add_small(id, succs, &self.kernel.arena)
                                        .map_err(|_| Stuck)?;
                                    self.frames.push(Frame::NativeSecond {
                                        op,
                                        first_small: self.nats.as_small(first),
                                        first_big: Some(first),
                                        succs: 0,
                                    });
                                    mode = EvalMode::Force(second);
                                }
                                Obj::App {
                                    def_id,
                                    args_len: 0,
                                    ..
                                } if def_id == self.compiler.nat_zero_def => {
                                    self.frames.push(Frame::NativeSecond {
                                        op,
                                        first_small: Some(succs),
                                        first_big: None,
                                        succs: 0,
                                    });
                                    mode = EvalMode::Force(second);
                                }
                                Obj::App {
                                    def_id,
                                    args_start,
                                    args_len: 1,
                                } if def_id == self.compiler.nat_succ_def
                                    && succs < (1 << 16) =>
                                {
                                    let inner = self.heap.args[args_start as usize];
                                    self.frames.push(Frame::NativeFirst {
                                        op,
                                        second,
                                        succs: succs + 1,
                                    });
                                    mode = EvalMode::Force(inner);
                                }
                                _ => return Err(Stuck),
                            }
                        }
                        Frame::NativeSecond {
                            op,
                            first_small,
                            first_big,
                            succs,
                        } => {
                            val = self.heap.deref(val);
                            if self.allow_locals && val.is_local_neutral() {
                                let first_h = if let Some(x) = first_small {
                                    self.make_nat_u64(x)
                                } else if let Some(id) = first_big {
                                    self.heap.alloc(Obj::Nat(id))
                                } else {
                                    return Err(Stuck);
                                };
                                let second_h = self.wrap_nat_succs(val, succs)?;
                                mode = self.eval_native_fallback(op, first_h, second_h)?;
                                continue;
                            }
                            let (second_small, second_big) = if let Some(n) = val.as_small_nat() {
                                let y = (n as u64).checked_add(succs).ok_or(Stuck)?;
                                (Some(y), None)
                            } else if val.is_imm() {
                                return Err(Stuck);
                            } else {
                                match self.heap.nodes[val.0 as usize] {
                                    Obj::Nat(id) => {
                                        let second = self
                                            .nats
                                            .add_small(id, succs, &self.kernel.arena)
                                            .map_err(|_| Stuck)?;
                                        (self.nats.as_small(second), Some(second))
                                    }
                                    Obj::App {
                                        def_id,
                                        args_len: 0,
                                        ..
                                    } if def_id == self.compiler.nat_zero_def => {
                                        (Some(succs), None)
                                    }
                                    Obj::App {
                                        def_id,
                                        args_start,
                                        args_len: 1,
                                    } if def_id == self.compiler.nat_succ_def
                                        && succs < (1 << 16) =>
                                    {
                                        let inner = self.heap.args[args_start as usize];
                                        self.frames.push(Frame::NativeSecond {
                                            op,
                                            first_small,
                                            first_big,
                                            succs: succs + 1,
                                        });
                                        mode = EvalMode::Force(inner);
                                        continue;
                                    }
                                    _ => return Err(Stuck),
                                }
                            };
                            if let (Some(x), Some(y)) = (first_small, second_small) {
                                let res = self.finish_small_native(op, x, y)?;
                                mode = EvalMode::Return(res);
                                continue;
                            }
                            let a = match first_big {
                                Some(id) => id,
                                None => self.nats.small(first_small.unwrap()),
                            };
                            let b = match second_big {
                                Some(id) => id,
                                None => self.nats.small(second_small.unwrap()),
                            };
                            let outcome = self
                                .nats
                                .compute(op, a, b, &self.kernel.arena)
                                .map_err(|_| Stuck)?;
                            let res = match outcome {
                                NatOutcome::Nat(id) => {
                                    if let Some(n) = self.nats.as_small(id)
                                        && n < SMALL_NAT_LIMIT as u64
                                    {
                                        H::small_nat(n as u32)
                                    } else {
                                        self.heap.alloc(Obj::Nat(id))
                                    }
                                }
                                NatOutcome::Bool(yes) => H::from_bool(yes),
                            };
                            mode = EvalMode::Return(res);
                        }
                    }
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn wrap_nat_succs(&mut self, mut h: H, succs: u64) -> R<H> {
        if succs > 64 {
            return Err(Stuck);
        }
        for _ in 0..succs {
            let (s, l) = self.heap.push_args(&[h]);
            h = self.heap.alloc(Obj::App {
                def_id: self.compiler.nat_succ_def,
                args_start: s,
                args_len: l,
            });
        }
        Ok(h)
    }

    /// Unfold a native `Nat` operation's actual Lean definition body when
    /// open-term neutral evaluation passes a neutral/local argument.
    #[cold]
    #[inline(never)]
    fn eval_native_fallback(&mut self, op: NatOp, arg0: H, arg1: H) -> R<EvalMode> {
        let Some((arity, body)) =
            self.compiler
                .resolve_native_fallback(self.kernel, &mut self.nats, op)
        else {
            return Err(Stuck);
        };
        match arity {
            0 => {
                let arg_base = self.arg_stack.len();
                self.arg_stack.push(arg0);
                self.arg_stack.push(arg1);
                self.frames.push(Frame::Apply {
                    arg_base,
                    arg_count: 2,
                });
                self.cur_env.clear();
                Ok(EvalMode::Eval(body))
            }
            1 => {
                let arg_base = self.arg_stack.len();
                self.arg_stack.push(arg1);
                self.frames.push(Frame::Apply {
                    arg_base,
                    arg_count: 1,
                });
                self.cur_env.clear();
                self.cur_env.push(arg0);
                Ok(EvalMode::Eval(body))
            }
            2 => {
                self.cur_env.clear();
                self.cur_env.push(arg0);
                self.cur_env.push(arg1);
                Ok(EvalMode::Eval(body))
            }
            _ => Err(Stuck),
        }
    }

    /// Classify a WHNF of `Bool` or `Nat` type into a canonical irreducible
    /// head tag for open-term disproof. Returns `None` for any ambiguous or
    /// opaque head (`NEUTRAL_OPAQUE`, closures, etc.).
    fn open_head_tag(&self, h: H) -> Option<u64> {
        // Tag encoding:
        // 0 = Bool.false, 1 = Bool.true, 2 = Nat.zero, 3 = Nat.succ,
        // 4 = NEUTRAL_BOOL_REC, 5 = NEUTRAL_NAT_REC, 6 = NEUTRAL_LIST_REC,
        // 7 = NEUTRAL_PROJ, (1 << 32) | id = Local(id).
        if let Some(b) = h.as_bool() {
            return Some(u64::from(b));
        }
        if let Some(n) = h.as_small_nat() {
            return Some(if n == 0 { 2 } else { 3 });
        }
        if let Some(id) = h.as_local() {
            return Some((1u64 << 32) | u64::from(id));
        }
        if let Some(id) = h.as_nat_rec_local() {
            return Some((2u64 << 32) | u64::from(id));
        }
        if h == H::NEUTRAL_BOOL_REC {
            return Some(4);
        }
        if h == H::NEUTRAL_NAT_REC {
            return Some(5);
        }
        if h == H::NEUTRAL_LIST_REC {
            return Some(6);
        }
        if h == H::NEUTRAL_PROJ {
            return Some(7);
        }
        if h == H::NEUTRAL_DECIDABLE_REC {
            return Some(8);
        }
        if h.is_imm() {
            return None;
        }
        match self.heap.nodes[h.0 as usize] {
            Obj::Nat(id) => Some(if self.nats.is_zero(id) { 2 } else { 3 }),
            Obj::App {
                def_id, args_len, ..
            } => {
                if def_id == self.compiler.bool_false_def && args_len == 0 {
                    Some(0)
                } else if def_id == self.compiler.bool_true_def && args_len == 0 {
                    Some(1)
                } else if def_id == self.compiler.nat_zero_def && args_len == 0 {
                    Some(2)
                } else if def_id == self.compiler.nat_succ_def && args_len == 1 {
                    Some(3)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn disprove_open_equal(&mut self, a: H, b: H) -> bool {
        self.compare_roots.clear();
        self.compare_roots.push(a);
        self.compare_roots.push(b);
        let Ok(va) = self.run_whnf(a) else {
            self.compare_roots.clear();
            return false;
        };
        self.compare_roots[0] = va;
        let b = self.compare_roots[1];
        let Ok(vb) = self.run_whnf(b) else {
            self.compare_roots.clear();
            return false;
        };
        let va = self.heap.deref(self.compare_roots[0]);
        let vb = self.heap.deref(vb);
        self.compare_roots.clear();
        let (Some(ta), Some(tb)) = (self.open_head_tag(va), self.open_head_tag(vb)) else {
            return false;
        };
        if ta != tb {
            // Generic `NEUTRAL_NAT_REC` (5) is inconclusive against a specific
            // local-major `Nat.rec` (`(2 << 32) | id`).
            if (ta == 5 && (tb >> 32) == 2) || (tb == 5 && (ta >> 32) == 2) {
                return false;
            }
            return true;
        }
        // Both are `Nat.succ` (tag 3) or concrete literals: compare numeric values if both are concrete.
        if ta == 3
            && let (Some(na), Some(nb)) = (self.extract_nat_head(va), self.extract_nat_head(vb))
        {
            return match (na, nb) {
                (NatHead::Small(x), NatHead::Small(y)) => x != y,
                (NatHead::Small(x), NatHead::Big(id)) | (NatHead::Big(id), NatHead::Small(x)) => {
                    let x_id = self.nats.small(u64::from(x));
                    !self.nats.equal(x_id, id, &self.kernel.arena).unwrap_or(true)
                }
                (NatHead::Big(p), NatHead::Big(q)) => {
                    !self.nats.equal(p, q, &self.kernel.arena).unwrap_or(true)
                }
                _ => false,
            };
        }
        false
    }

    /// Inline helper replacing `arg_stack.drain(arg_base..arg_base + consume)`
    /// on the hot top-of-stack application path without calling `memmove` for
    /// small tails.
    #[inline(always)]
    fn drop_front_args(&mut self, arg_base: usize, consume: usize) {
        let src = arg_base + consume;
        let len = self.arg_stack.len();
        let tail = len - src;
        if tail <= 4 {
            for i in 0..tail {
                self.arg_stack[arg_base + i] = self.arg_stack[src + i];
            }
        } else {
            self.arg_stack.copy_within(src..len, arg_base);
        }
        self.arg_stack.truncate(arg_base + tail);
    }

    #[inline(always)]
    fn restore_env(&mut self, env_base: usize) {
        let len = self.env_save.len() - env_base;
        self.cur_env.clear();
        if len <= 4 {
            self.cur_env.reserve(len);
            for i in 0..len {
                self.cur_env.push(self.env_save[env_base + i]);
            }
        } else {
            self.cur_env.extend_from_slice(&self.env_save[env_base..]);
        }
        self.env_save.truncate(env_base);
    }

    fn dispatch_def(
        &mut self,
        def_id: u32,
        arg_base: usize,
        arg_count: usize,
    ) -> R<EvalMode> {
        match &self.compiler.defs[def_id as usize] {
            &DefKind::Def {
                arity,
                body,
                pure_memo,
                memo_budget,
                ..
            } => {
                if arity == 0 {
                    let caf = self.get_or_init_caf(def_id, body);
                    if arg_count > 0 {
                        self.frames.push(Frame::Apply {
                            arg_base,
                            arg_count,
                        });
                    }
                    return Ok(EvalMode::Force(caf));
                }
                let arity_usize = arity as usize;
                if arg_count >= arity_usize {
                    if memo_budget > 0 && arity_usize <= 4 {
                        let mut key_args = [SmallVal::None; 4];
                        let mut all_small = true;
                        for (i, slot) in key_args.iter_mut().enumerate().take(arity_usize) {
                            if let Some(sv) = self.extract_small(self.arg_stack[arg_base + i]) {
                                *slot = sv;
                            } else {
                                all_small = false;
                                break;
                            }
                        }
                        if all_small {
                            if memo_budget < 16
                                && let DefKind::Def { memo_budget: mb, .. } =
                                    &mut self.compiler.defs[def_id as usize]
                            {
                                *mb = 16;
                            }
                            let key = MemoKey {
                                def_id,
                                arity: arity as u8,
                                args: key_args,
                            };
                            if let Some(cached) = self.memo.get(&key) {
                                let res = self.materialize_small(cached);
                                if arg_count == arity_usize {
                                    self.arg_stack.truncate(arg_base);
                                    return Ok(EvalMode::Return(res));
                                } else {
                                    self.drop_front_args(arg_base, arity_usize);
                                    return self.apply_value(
                                        res,
                                        arg_base,
                                        arg_count - arity_usize,
                                    );
                                }
                            }
                            if arg_count > arity_usize {
                                let rem = arg_count - arity_usize;
                                self.cur_env.clear();
                                self.cur_env.extend_from_slice(
                                    &self.arg_stack[arg_base..arg_base + arity_usize],
                                );
                                self.drop_front_args(arg_base, arity_usize);
                                self.frames.push(Frame::Apply {
                                    arg_base,
                                    arg_count: rem,
                                });
                                self.memo_keys.push(key);
                                self.frames.push(Frame::MemoFinish);
                                return Ok(EvalMode::Eval(body));
                            }
                            self.cur_env.clear();
                            self.cur_env.extend_from_slice(
                                &self.arg_stack[arg_base..arg_base + arity_usize],
                            );
                            self.arg_stack.truncate(arg_base);
                            self.memo_keys.push(key);
                            self.frames.push(Frame::MemoFinish);
                            return Ok(EvalMode::Eval(body));
                        } else if let DefKind::Def { memo_budget: mb, .. } =
                            &mut self.compiler.defs[def_id as usize]
                        {
                            *mb = mb.saturating_sub(1);
                        }
                    }

                    self.cur_env.clear();
                    if arity_usize <= 4 {
                        self.cur_env.reserve(arity_usize);
                        for i in 0..arity_usize {
                            self.cur_env.push(self.arg_stack[arg_base + i]);
                        }
                    } else {
                        self.cur_env
                            .extend_from_slice(&self.arg_stack[arg_base..arg_base + arity_usize]);
                    }
                    if arg_count > arity_usize {
                        self.drop_front_args(arg_base, arity_usize);
                        self.frames.push(Frame::Apply {
                            arg_base,
                            arg_count: arg_count - arity_usize,
                        });
                    } else {
                        self.arg_stack.truncate(arg_base);
                    }
                    Ok(EvalMode::Eval(body))
                } else if pure_memo {
                    let app = self.make_app_from_stack(def_id, arg_base);
                    Ok(EvalMode::Return(app))
                } else {
                    let (env_start, env_len) = self.heap.push_args(&self.arg_stack[arg_base..]);
                    self.arg_stack.truncate(arg_base);
                    let clo = self.heap.alloc(Obj::Clo {
                        arity: arity - arg_count as u16,
                        body,
                        env_start,
                        env_len,
                    });
                    Ok(EvalMode::Return(clo))
                }
            }
            &DefKind::Rec {
                major_at,
                is_nat_rec,
                ref k_indices,
                ..
            } => {
                if arg_count <= major_at as usize {
                    let app = self.make_app_from_stack(def_id, arg_base);
                    return Ok(EvalMode::Return(app));
                }
                if let Some(indices) = k_indices.clone()
                    && self.k_indices_match(def_id, &indices, arg_base)?
                {
                    return self.finish_k_rec(def_id, arg_base, arg_count);
                }
                let major = self.heap.deref(self.arg_stack[arg_base + major_at as usize]);
                // Fast-path when `major` is ALREADY an immediate `SmallNat` / `Bool`
                // or a saturated constructor `Obj::App`!
                if major.is_imm() {
                    if major == H::ERASED || major == H::STUCK {
                        return Err(Stuck);
                    }
                    if is_nat_rec
                        || major.as_bool().is_some()
                        || (self.allow_locals && major.is_local_neutral())
                    {
                        return self.finish_rec(def_id, major, arg_base, arg_count);
                    }
                } else if let Obj::App {
                    def_id: head_def, ..
                } = self.heap.nodes[major.0 as usize]
                    && matches!(self.compiler.defs[head_def as usize], DefKind::Ctor { .. })
                {
                    return self.finish_rec(def_id, major, arg_base, arg_count);
                }
                self.frames.push(Frame::RecMajor {
                    rec_def: def_id,
                    arg_base,
                    arg_count,
                });
                Ok(EvalMode::Force(major))
            }
            &DefKind::Native(op) => {
                if arg_count < 2 {
                    let app = self.make_app_from_stack(def_id, arg_base);
                    return Ok(EvalMode::Return(app));
                }
                let a = self.heap.deref(self.arg_stack[arg_base]);
                let b = self.heap.deref(self.arg_stack[arg_base + 1]);
                if self.allow_locals && op == NatOp::Beq && b.is_local_neutral() {
                    if arg_count > 2 {
                        self.drop_front_args(arg_base, 2);
                        return self.apply_value(H::NEUTRAL_NAT_REC, arg_base, arg_count - 2);
                    }
                    self.arg_stack.truncate(arg_base);
                    return Ok(EvalMode::Return(H::NEUTRAL_NAT_REC));
                }
                if let (Some(x), Some(y)) = (a.as_small_nat(), b.as_small_nat()) {
                    let res = self.finish_small_native(op, x as u64, y as u64)?;
                    if arg_count > 2 {
                        self.arg_stack.drain(arg_base..arg_base + 2);
                        return self.apply_value(res, arg_base, arg_count - 2);
                    }
                    self.arg_stack.truncate(arg_base);
                    return Ok(EvalMode::Return(res));
                }
                if arg_count > 2 {
                    self.arg_stack.drain(arg_base..arg_base + 2);
                    self.frames.push(Frame::Apply {
                        arg_base,
                        arg_count: arg_count - 2,
                    });
                } else {
                    self.arg_stack.truncate(arg_base);
                }
                self.frames.push(Frame::NativeFirst {
                    op,
                    second: b,
                    succs: 0,
                });
                Ok(EvalMode::Force(a))
            }
            &DefKind::Quot { arity, fn_idx } => {
                let arity = arity as usize;
                if arg_count < arity {
                    let app = self.make_app_from_stack(def_id, arg_base);
                    return Ok(EvalMode::Return(app));
                }
                let fn_arg = self.arg_stack[arg_base + fn_idx as usize];
                let major = self.arg_stack[arg_base + arity - 1];
                self.arg_stack.drain(arg_base..arg_base + arity);
                self.frames.push(Frame::QuotMajor {
                    fn_arg,
                    arg_base,
                    arg_count: arg_count - arity,
                });
                Ok(EvalMode::Force(major))
            }
            DefKind::Opaque => {
                if self.allow_locals {
                    self.arg_stack.truncate(arg_base);
                    return Ok(EvalMode::Return(H::NEUTRAL_OPAQUE));
                }
                let app = self.make_app_from_stack(def_id, arg_base);
                Ok(EvalMode::Return(app))
            }
            DefKind::Ctor { .. } | DefKind::QuotMk | DefKind::Stuck => {
                let app = self.make_app_from_stack(def_id, arg_base);
                Ok(EvalMode::Return(app))
            }
            DefKind::Unresolved(_) | DefKind::Resolving => unreachable!("resolved above"),
        }
    }

    fn apply_value(&mut self, fun: H, arg_base: usize, arg_count: usize) -> R<EvalMode> {
        if arg_count == 0 {
            return Ok(EvalMode::Return(fun));
        }
        let fun = self.heap.deref(fun);
        if fun.is_imm() {
            if self.allow_locals && (fun.is_local_neutral() || fun == H::NEUTRAL_OPAQUE) {
                self.arg_stack.truncate(arg_base);
                return Ok(EvalMode::Return(fun));
            }
            return Err(Stuck);
        }
        match self.heap.nodes[fun.0 as usize] {
            Obj::Clo {
                arity,
                body,
                env_start,
                env_len,
            } => {
                let arity_usize = arity as usize;
                let es = env_start as usize;
                let el = env_len as usize;
                if arg_count >= arity_usize {
                    let seen = if (1..=4).contains(&arity_usize) {
                        let bit_idx = (fun.0 as usize) & 2047;
                        let word = &mut self.clo_seen[bit_idx >> 6];
                        let mask = 1u64 << (bit_idx & 63);
                        let was_seen = (*word & mask) != 0;
                        *word |= mask;
                        was_seen
                    } else {
                        false
                    };
                    if seen && !self.clo_memo_bodies.contains(&body) {
                        let mut key_args = [SmallVal::None; 4];
                        let mut all_small = true;
                        for (i, slot) in key_args.iter_mut().enumerate().take(arity_usize) {
                            if let Some(sv) = self.extract_small(self.arg_stack[arg_base + i]) {
                                *slot = sv;
                            } else {
                                all_small = false;
                                break;
                            }
                        }
                        if all_small {
                            let key = CloMemoKey {
                                clo: fun,
                                arity: arity as u8,
                                args: key_args,
                            };
                            if let Some(&cached) = self.clo_memo.get(&key) {
                                let res = self.materialize_small(cached);
                                if arg_count == arity_usize {
                                    self.arg_stack.truncate(arg_base);
                                    return Ok(EvalMode::Return(res));
                                } else {
                                    self.drop_front_args(arg_base, arity_usize);
                                    return self.apply_value(
                                        res,
                                        arg_base,
                                        arg_count - arity_usize,
                                    );
                                }
                            }
                            if self.clo_memo.len() < MAX_CLO_MEMO {
                                self.cur_env.clear();
                                self.cur_env.extend_from_slice(&self.heap.args[es..es + el]);
                                self.cur_env.extend_from_slice(
                                    &self.arg_stack[arg_base..arg_base + arity_usize],
                                );
                                if arg_count > arity_usize {
                                    self.drop_front_args(arg_base, arity_usize);
                                    self.frames.push(Frame::Apply {
                                        arg_base,
                                        arg_count: arg_count - arity_usize,
                                    });
                                } else {
                                    self.arg_stack.truncate(arg_base);
                                }
                                self.clo_memo_bodies.push(body);
                                self.clo_memo_keys.push((key, body));
                                self.frames.push(Frame::CloMemoFinish);
                                return Ok(EvalMode::Eval(body));
                            }
                        }
                    }
                    self.cur_env.clear();
                    let need = el + arity_usize;
                    if need <= 6 {
                        self.cur_env.reserve(need);
                        for i in 0..el {
                            self.cur_env.push(self.heap.args[es + i]);
                        }
                        for i in 0..arity_usize {
                            self.cur_env.push(self.arg_stack[arg_base + i]);
                        }
                    } else {
                        self.cur_env.extend_from_slice(&self.heap.args[es..es + el]);
                        self.cur_env
                            .extend_from_slice(&self.arg_stack[arg_base..arg_base + arity_usize]);
                    }
                    if arg_count > arity_usize {
                        self.drop_front_args(arg_base, arity_usize);
                        self.frames.push(Frame::Apply {
                            arg_base,
                            arg_count: arg_count - arity_usize,
                        });
                    } else {
                        self.arg_stack.truncate(arg_base);
                    }
                    Ok(EvalMode::Eval(body))
                } else {
                    self.tmp_args.clear();
                    self.tmp_args
                        .extend_from_slice(&self.heap.args[es..es + el]);
                    self.tmp_args
                        .extend_from_slice(&self.arg_stack[arg_base..arg_base + arg_count]);
                    let Some((new_start, new_len)) = self.heap.try_push_args(&self.tmp_args) else {
                        return Err(Stuck);
                    };
                    self.arg_stack.truncate(arg_base);
                    let clo = self.heap.alloc(Obj::Clo {
                        arity: arity - arg_count as u16,
                        body,
                        env_start: new_start,
                        env_len: new_len,
                    });
                    Ok(EvalMode::Return(clo))
                }
            }
            Obj::App {
                def_id,
                args_start,
                args_len,
            } => {
                let old_s = args_start as usize;
                let old_l = args_len as usize;
                self.tmp_args.clear();
                self.tmp_args
                    .extend_from_slice(&self.heap.args[old_s..old_s + old_l]);
                self.tmp_args
                    .extend_from_slice(&self.arg_stack[arg_base..arg_base + arg_count]);
                let total = self.tmp_args.len();
                self.arg_stack.truncate(arg_base);
                self.arg_stack.extend_from_slice(&self.tmp_args);
                self.ensure_resolved(def_id);
                self.dispatch_def(def_id, arg_base, total)
            }
            _ => Err(Stuck),
        }
    }

    fn finish_rec(
        &mut self,
        rec_def: u32,
        major: H,
        arg_base: usize,
        arg_count: usize,
    ) -> R<EvalMode> {
        let major = self.heap.deref(major);
        let (before, major_at, ctor_params, is_nat_rec, is_bool_rec, is_list_rec, is_decidable_rec) =
            match &self.compiler.defs[rec_def as usize] {
                &DefKind::Rec {
                    before,
                    major_at,
                    ctor_params,
                    is_nat_rec,
                    is_bool_rec,
                    is_list_rec,
                    is_decidable_rec,
                    ..
                } => (
                    before as usize,
                    major_at as usize,
                    ctor_params as usize,
                    is_nat_rec,
                    is_bool_rec,
                    is_list_rec,
                    is_decidable_rec,
                ),
                _ => return Err(Stuck),
            };
        if self.allow_locals && major.is_local_neutral() {
            self.arg_stack.truncate(arg_base);
            if is_bool_rec {
                return Ok(EvalMode::Return(H::NEUTRAL_BOOL_REC));
            }
            if is_nat_rec {
                return Ok(EvalMode::Return(H::neutral_nat_rec_for(major)));
            }
            if is_list_rec {
                return Ok(EvalMode::Return(H::NEUTRAL_LIST_REC));
            }
            if is_decidable_rec {
                return Ok(EvalMode::Return(H::NEUTRAL_DECIDABLE_REC));
            }
            return Err(Stuck);
        }

        // Direct fast-path for `Nat.rec` (`before == 3, major_at == 3`): avoids
        // `rule_ir` lookup, `tmp_args`, and `Thunk` env-copying!
        if is_nat_rec && before == 3 && major_at == 3 {
            let pred_opt = if let Some(n) = major.as_small_nat() {
                if n == 0 {
                    None
                } else {
                    Some(H::small_nat(n - 1))
                }
            } else if major.is_imm() {
                return Err(Stuck);
            } else {
                match self.heap.nodes[major.0 as usize] {
                    Obj::Nat(id) => {
                        if self.nats.is_zero(id) {
                            None
                        } else {
                            let p = self.nats.pred(id, &self.kernel.arena).map_err(|_| Stuck)?;
                            Some(if let Some(s) = self.nats.as_small(p)
                                && s < SMALL_NAT_LIMIT as u64
                            {
                                H::small_nat(s as u32)
                            } else {
                                self.heap.alloc(Obj::Nat(p))
                            })
                        }
                    }
                    Obj::App {
                        def_id,
                        args_len: 0,
                        ..
                    } if def_id == self.compiler.nat_zero_def => None,
                    Obj::App {
                        def_id,
                        args_start,
                        args_len: 1,
                    } if def_id == self.compiler.nat_succ_def => {
                        Some(self.heap.args[args_start as usize])
                    }
                    _ => return Err(Stuck),
                }
            };
            let tail_count = arg_count - 4;
            match pred_opt {
                None => {
                    let z = self.arg_stack[arg_base + 1];
                    if tail_count > 0 {
                        self.arg_stack.drain(arg_base..arg_base + 4);
                        self.frames.push(Frame::Apply {
                            arg_base,
                            arg_count: tail_count,
                        });
                    } else {
                        self.arg_stack.truncate(arg_base);
                    }
                    return Ok(EvalMode::Force(z));
                }
                Some(pred) => {
                    let z = self.arg_stack[arg_base + 1];
                    let s = self.arg_stack[arg_base + 2];
                    // Shared lazy recursive call `Nat.rec _ z s pred`:
                    // `EvalMode::Force` pushes `Frame::UpdateThunk` for reducible `Obj::App`!
                    let rec_args = [H::ERASED, z, s, pred];
                    let (ra_start, ra_len) = self.heap.push_args(&rec_args);
                    let ih = self.heap.alloc(Obj::App {
                        def_id: rec_def,
                        args_start: ra_start,
                        args_len: ra_len,
                    });
                    // Apply `s` to `[pred, ih, tail...]`.
                    if tail_count == 0 {
                        self.arg_stack[arg_base] = pred;
                        self.arg_stack[arg_base + 1] = ih;
                        self.arg_stack.truncate(arg_base + 2);
                    } else {
                        self.arg_stack[arg_base + 2] = pred;
                        self.arg_stack[arg_base + 3] = ih;
                        self.arg_stack.drain(arg_base..arg_base + 2);
                    }
                    let s_d = self.heap.deref(s);
                    if !s_d.is_imm() && matches!(self.heap.nodes[s_d.0 as usize], Obj::Clo { .. }) {
                        return self.apply_value(s_d, arg_base, 2 + tail_count);
                    }
                    self.frames.push(Frame::Apply {
                        arg_base,
                        arg_count: 2 + tail_count,
                    });
                    return Ok(EvalMode::Force(s_d));
                }
            }
        }

        // Direct fast-path + closed-minor ephemeron memoization for `List.rec`
        // (`before == 4, major_at == 4`): shares `List.brecOn` spines across
        // repeated lookups into the same persistent list!
        if is_list_rec && before == 4 && major_at == 4 {
            if major.is_imm() {
                return Err(Stuck);
            }
            let nil_val = self.arg_stack[arg_base + 2];
            let cons_fn = self.arg_stack[arg_base + 3];
            let tail_count = arg_count - 5;
            let memo_key = match (
                self.extract_closed_key(nil_val),
                self.extract_closed_key(cons_fn),
            ) {
                (Some(nil_key), Some(step_key)) => Some(RecMemoKey {
                    rec_def,
                    nil_key,
                    step_key,
                    major,
                }),
                _ => None,
            };
            if let Some(key) = memo_key
                && let Some(&cached) = self.rec_memo.get(&key)
            {
                if tail_count == 0 {
                    self.arg_stack.truncate(arg_base);
                    return Ok(EvalMode::Return(cached));
                } else {
                    self.arg_stack.drain(arg_base..arg_base + 5);
                    return self.apply_value(cached, arg_base, tail_count);
                }
            }
            let cons_fields = match self.heap.nodes[major.0 as usize] {
                Obj::App {
                    def_id,
                    args_len: 1,
                    ..
                } if def_id == self.compiler.list_nil_def => None,
                Obj::App {
                    def_id,
                    args_start,
                    args_len: 3,
                } if def_id == self.compiler.list_cons_def => {
                    let s = args_start as usize;
                    Some((self.heap.args[s + 1], self.heap.args[s + 2]))
                }
                _ => return Err(Stuck),
            };
            let record_memo = memo_key.filter(|_| self.rec_memo.len() < MAX_REC_MEMO);
            match cons_fields {
                None => {
                    if tail_count > 0 {
                        self.arg_stack.drain(arg_base..arg_base + 5);
                        self.frames.push(Frame::Apply {
                            arg_base,
                            arg_count: tail_count,
                        });
                    } else {
                        self.arg_stack.truncate(arg_base);
                    }
                    if let Some(key) = record_memo {
                        self.rec_memo_keys.push(key);
                        self.frames.push(Frame::RecMemoFinish);
                    }
                    return Ok(EvalMode::Force(nil_val));
                }
                Some((hd, tl)) => {
                    let rec_args = [H::ERASED, H::ERASED, nil_val, cons_fn, tl];
                    let (ra_start, ra_len) = self.heap.push_args(&rec_args);
                    let ih = self.heap.alloc(Obj::App {
                        def_id: rec_def,
                        args_start: ra_start,
                        args_len: ra_len,
                    });
                    if let Some(key) = record_memo {
                        // Record the memoized result of `List.rec ... major` BEFORE
                        // applying any extra `tail_count` arguments.
                        if tail_count > 0 {
                            self.arg_stack.drain(arg_base..arg_base + 5);
                            self.frames.push(Frame::Apply {
                                arg_base,
                                arg_count: tail_count,
                            });
                        } else {
                            self.arg_stack.truncate(arg_base);
                        }
                        self.rec_memo_keys.push(key);
                        self.frames.push(Frame::RecMemoFinish);
                        let call_base = self.arg_stack.len();
                        self.arg_stack.push(hd);
                        self.arg_stack.push(tl);
                        self.arg_stack.push(ih);
                        let c_d = self.heap.deref(cons_fn);
                        if !c_d.is_imm()
                            && matches!(self.heap.nodes[c_d.0 as usize], Obj::Clo { .. })
                        {
                            return self.apply_value(c_d, call_base, 3);
                        }
                        self.frames.push(Frame::Apply {
                            arg_base: call_base,
                            arg_count: 3,
                        });
                        return Ok(EvalMode::Force(c_d));
                    }
                    if tail_count == 0 {
                        self.arg_stack[arg_base] = hd;
                        self.arg_stack[arg_base + 1] = tl;
                        self.arg_stack[arg_base + 2] = ih;
                        self.arg_stack.truncate(arg_base + 3);
                    } else {
                        self.arg_stack[arg_base + 2] = hd;
                        self.arg_stack[arg_base + 3] = tl;
                        self.arg_stack[arg_base + 4] = ih;
                        self.arg_stack.drain(arg_base..arg_base + 2);
                    }
                    let c_d = self.heap.deref(cons_fn);
                    if !c_d.is_imm() && matches!(self.heap.nodes[c_d.0 as usize], Obj::Clo { .. }) {
                        return self.apply_value(c_d, arg_base, 3 + tail_count);
                    }
                    self.frames.push(Frame::Apply {
                        arg_base,
                        arg_count: 3 + tail_count,
                    });
                    return Ok(EvalMode::Force(c_d));
                }
            }
        }

        // General constructor match (including unboxed `Bool` and `Nat`),
        // falling back to structure-eta for unconditional 1-constructor
        // structures (e.g. `PSigma.casesOn` on an opaque theorem).
        let mut single_field = H::ERASED;
        let matched = if let Some(b) = major.as_bool() {
            let c = if b {
                self.compiler.bool_true_def
            } else {
                self.compiler.bool_false_def
            };
            Some((c, 0, 0, false))
        } else if let Some(n) = major.as_small_nat() {
            if !is_nat_rec {
                return Err(Stuck);
            }
            if n == 0 {
                Some((self.compiler.nat_zero_def, 0, 0, false))
            } else {
                single_field = H::small_nat(n - 1);
                Some((self.compiler.nat_succ_def, 0, 1, true))
            }
        } else if major.is_imm() {
            None
        } else {
            match self.heap.nodes[major.0 as usize] {
                Obj::App {
                    def_id,
                    args_start,
                    args_len,
                } if (args_len as usize) >= ctor_params => Some((
                    def_id,
                    args_start as usize + ctor_params,
                    args_len as usize - ctor_params,
                    false,
                )),
                Obj::Nat(id) if is_nat_rec => {
                    if self.nats.is_zero(id) {
                        Some((self.compiler.nat_zero_def, 0, 0, false))
                    } else {
                        let pred = self.nats.pred(id, &self.kernel.arena).map_err(|_| Stuck)?;
                        single_field = if let Some(s) = self.nats.as_small(pred)
                            && s < SMALL_NAT_LIMIT as u64
                        {
                            H::small_nat(s as u32)
                        } else {
                            self.heap.alloc(Obj::Nat(pred))
                        };
                        Some((self.compiler.nat_succ_def, 0, 1, true))
                    }
                }
                _ => None,
            }
        };

        let (rule_ir, fields_start, fields_len, use_single) = if let Some((
            ctor_def,
            fs,
            fl,
            us,
        )) = matched
            && let DefKind::Rec { rules, .. } = &self.compiler.defs[rec_def as usize]
            && let Some(ir) = rules
                .iter()
                .find(|&&(c, arity, _)| c == ctor_def && arity as usize == fl)
                .map(|&(_, _, ir)| ir)
        {
            (ir, fs, fl, us)
        } else if major != H::ERASED
            && major != H::STUCK
            && !(self.allow_locals && major.is_local_neutral())
            && let DefKind::Rec {
                struct_eta_projs: Some(projs),
                rules,
                ..
            } = &self.compiler.defs[rec_def as usize]
        {
            let projs = projs.clone();
            let rule_ir = rules[0].2;
            let (env_start, env_len) = self.heap.push_args(&[major]);
            let fs = self.heap.args.len();
            let fl = projs.len();
            self.heap.args.reserve(fl);
            for &proj_ir in projs.iter() {
                let th = self.heap.alloc(Obj::Thunk {
                    ir: proj_ir,
                    env_start,
                    env_len,
                });
                self.heap.args.push(th);
            }
            (rule_ir, fs, fl, false)
        } else {
            return Err(Stuck);
        };

        let tail_count = arg_count - (major_at + 1);
        let total = before + fields_len + tail_count;
        self.tmp_args.clear();
        self.tmp_args
            .extend_from_slice(&self.arg_stack[arg_base..arg_base + before]);
        if use_single {
            self.tmp_args.push(single_field);
        } else if fields_len > 0 {
            self.tmp_args
                .extend_from_slice(&self.heap.args[fields_start..fields_start + fields_len]);
        }
        if tail_count > 0 {
            self.tmp_args
                .extend_from_slice(&self.arg_stack[arg_base + major_at + 1..arg_base + arg_count]);
        }
        self.arg_stack.truncate(arg_base);

        if let Ir::Lam {
            arity,
            body,
            capture: 0,
        } = self.compiler.ir[rule_ir.0 as usize]
            && total >= arity as usize
        {
            let arity_u = arity as usize;
            self.cur_env.clear();
            self.cur_env.extend_from_slice(&self.tmp_args[..arity_u]);
            if total > arity_u {
                self.arg_stack.extend_from_slice(&self.tmp_args[arity_u..]);
                self.frames.push(Frame::Apply {
                    arg_base,
                    arg_count: total - arity_u,
                });
            }
            return Ok(EvalMode::Eval(body));
        }

        self.arg_stack.extend_from_slice(&self.tmp_args);
        self.frames.push(Frame::Apply {
            arg_base,
            arg_count: total,
        });
        self.cur_env.clear();
        Ok(EvalMode::Eval(rule_ir))
    }
}

impl Machine<'_> {
    /// Evaluate `h` to weak-head normal form from inside an evaluation step:
    /// the frames, argument stack and environment of the step in progress
    /// are kept. A handle held across this call may be moved by collection,
    /// so callers keep theirs on `arg_stack`.
    fn run_nested(&mut self, h: H) -> R<H> {
        let frames = self.frames.len();
        let mk = self.memo_keys.len();
        let cmk = self.clo_memo_keys.len();
        let rmk = self.rec_memo_keys.len();
        let env_mark = self.env_save.len();
        let env_len = self.cur_env.len();
        self.env_save.extend_from_slice(&self.cur_env);
        self.frames.push(Frame::Stop);
        self.cur_env.clear();
        let result = self.run_whnf(h);
        self.frames.truncate(frames);
        self.memo_keys.truncate(mk);
        self.clo_memo_keys.truncate(cmk);
        self.rec_memo_keys.truncate(rmk);
        self.cur_env.clear();
        self.cur_env
            .extend_from_slice(&self.env_save[env_mark..env_mark + env_len]);
        self.env_save.truncate(env_mark);
        result
    }

    /// Whether the indices of a K-like recursor application (its arguments
    /// after the minor premises) are its constructor's: then the kernel
    /// replaces the major premise by the constructor (`toCtorWhenK`), whose
    /// type it checks against the major premise's by definitional equality.
    /// Here the indices must evaluate to equal data; otherwise `false`.
    fn k_indices_match(&mut self, rec_def: u32, indices: &[IrId], arg_base: usize) -> R<bool> {
        let DefKind::Rec {
            before,
            ctor_params,
            ..
        } = self.compiler.defs[rec_def as usize]
        else {
            return Ok(false);
        };
        let (before, num_params) = (before as usize, ctor_params as usize);
        for (i, &ir) in indices.iter().enumerate() {
            let (env_start, env_len) = self
                .heap
                .push_args(&self.arg_stack[arg_base..arg_base + num_params]);
            let expected = self.heap.alloc(Obj::Thunk {
                ir,
                env_start,
                env_len,
            });
            let actual = self.arg_stack[arg_base + before + i];
            if !self.prove_equal(expected, actual)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two values evaluate to the same data: equal literals, or the
    /// same saturated constructor with equal fields up to proof fields
    /// (irrelevance). Both are values of one type, so the constructors'
    /// parameters and universe levels, which that type determines, are not
    /// compared. `false` when equality cannot be established.
    ///
    /// Values leave things out: every type is `STUCK`, and the instances of
    /// a definition at different universe levels share its body and its
    /// value. Two equal handles therefore do not make two equal terms unless
    /// nothing is left out of them (`identifies_term`).
    fn prove_equal(&mut self, a: H, b: H) -> R<bool> {
        let has_nat = self.kernel.has_nat();
        let has_bool = self.kernel.is_canonical_bool();
        let base = self.arg_stack.len();
        self.arg_stack.push(a);
        self.arg_stack.push(b);
        let result = self.prove_equal_pending(base, has_nat, has_bool);
        self.arg_stack.truncate(base);
        result
    }

    fn prove_equal_pending(&mut self, base: usize, has_nat: bool, has_bool: bool) -> R<bool> {
        let mut visits = 1 << 16;
        while self.arg_stack.len() > base {
            let n = self.arg_stack.len();
            let x = self.heap.deref(self.arg_stack[n - 2]);
            let y = self.heap.deref(self.arg_stack[n - 1]);
            if x == H::ERASED || x == H::STUCK || y == H::ERASED || y == H::STUCK {
                return Ok(false);
            }
            if x == y && self.identifies_term(x, &mut visits) {
                self.arg_stack.truncate(n - 2);
                continue;
            }
            // Both stay rooted on `arg_stack` while the other is evaluated.
            let vx = self.run_nested(x)?;
            self.arg_stack[n - 2] = vx;
            let y = self.arg_stack[n - 1];
            let vy = self.run_nested(y)?;
            let vx = self.heap.deref(self.arg_stack[n - 2]);
            let vy = self.heap.deref(vy);
            self.arg_stack.truncate(n - 2);
            if vx == vy && self.identifies_term(vx, &mut visits) {
                continue;
            }
            if visits == 0 {
                return Ok(false);
            }
            if has_nat
                && let (Some(nx), Some(ny)) = (self.extract_nat_head(vx), self.extract_nat_head(vy))
            {
                let pair = match (nx, ny) {
                    (NatHead::Small(m), NatHead::Small(n)) => {
                        if m != n {
                            return Ok(false);
                        }
                        None
                    }
                    (NatHead::Small(m), NatHead::Big(id))
                    | (NatHead::Big(id), NatHead::Small(m)) => {
                        let m_id = self.nats.small(u64::from(m));
                        if !self
                            .nats
                            .equal(m_id, id, &self.kernel.arena)
                            .unwrap_or(false)
                        {
                            return Ok(false);
                        }
                        None
                    }
                    (NatHead::Big(p), NatHead::Big(q)) => {
                        if !self.nats.equal(p, q, &self.kernel.arena).unwrap_or(false) {
                            return Ok(false);
                        }
                        None
                    }
                    (NatHead::Succ(_), NatHead::Small(0))
                    | (NatHead::Small(0), NatHead::Succ(_)) => {
                        return Ok(false);
                    }
                    (NatHead::Succ(p), NatHead::Small(n)) => Some((p, H::small_nat(n - 1))),
                    (NatHead::Small(n), NatHead::Succ(q)) => Some((H::small_nat(n - 1), q)),
                    (NatHead::Succ(p), NatHead::Succ(q)) => Some((p, q)),
                    (NatHead::Succ(p), NatHead::Big(id)) | (NatHead::Big(id), NatHead::Succ(p)) => {
                        if self.nats.is_zero(id) {
                            return Ok(false);
                        }
                        let Ok(pred) = self.nats.pred(id, &self.kernel.arena) else {
                            return Ok(false);
                        };
                        let pred = if let Some(s) = self.nats.as_small(pred)
                            && s < SMALL_NAT_LIMIT as u64
                        {
                            H::small_nat(s as u32)
                        } else {
                            self.heap.alloc(Obj::Nat(pred))
                        };
                        Some((p, pred))
                    }
                };
                if let Some((p, q)) = pair {
                    self.arg_stack.push(p);
                    self.arg_stack.push(q);
                }
                continue;
            }
            if has_bool
                && let (Some(bx), Some(by)) =
                    (self.extract_bool_head(vx), self.extract_bool_head(vy))
            {
                if bx != by {
                    return Ok(false);
                }
                continue;
            }
            if vx.is_imm() || vy.is_imm() {
                return Ok(false);
            }
            let (
                Obj::App {
                    def_id: cx,
                    args_start: sx,
                    args_len: lx,
                },
                Obj::App {
                    def_id: cy,
                    args_start: sy,
                    args_len: ly,
                },
            ) = (
                self.heap.nodes[vx.0 as usize],
                self.heap.nodes[vy.0 as usize],
            )
            else {
                return Ok(false);
            };
            // `Quot.mk α r a`: values of one type `Quot r` agree on `α` and
            // `r`, and the kernel compares them by `a`.
            if cx == self.compiler.quot_mk_def {
                if cy != cx || lx != 3 || ly != 3 {
                    return Ok(false);
                }
                let p = self.heap.args[sx as usize + 2];
                let q = self.heap.args[sy as usize + 2];
                self.arg_stack.push(p);
                self.arg_stack.push(q);
                continue;
            }
            let DefKind::Ctor {
                num_params,
                num_fields,
                proof_mask,
            } = self.compiler.defs[cx as usize]
            else {
                return Ok(false);
            };
            let arity = usize::from(num_params) + usize::from(num_fields);
            if cx != cy || usize::from(lx) != arity || usize::from(ly) != arity {
                return Ok(false);
            }
            for field in (0..usize::from(num_fields)).rev() {
                if field < 64 && proof_mask & (1u64 << field) != 0 {
                    continue;
                }
                let at = usize::from(num_params) + field;
                let p = self.heap.args[sx as usize + at];
                let q = self.heap.args[sy as usize + at];
                self.arg_stack.push(p);
                self.arg_stack.push(q);
            }
        }
        Ok(true)
    }

    /// Whether every term with the value `h` is the same one, up to proofs
    /// and what its type determines. `false` when that takes more than
    /// `visits` nodes, which it counts down.
    fn identifies_term(&self, h: H, visits: &mut usize) -> bool {
        let mut todo = vec![h];
        let mut seen = crate::hash::HashSet::default();
        while let Some(h) = todo.pop() {
            let h = self.heap.deref(h);
            if h.is_imm() {
                if h.as_small_nat().is_some() || h.as_bool().is_some() || h.as_local().is_some() {
                    continue;
                }
                // A type, a proof, or a tag that many neutral terms share.
                return false;
            }
            if !seen.insert(h) {
                continue;
            }
            if *visits == 0 {
                return false;
            }
            *visits -= 1;
            match self.heap.nodes[h.0 as usize] {
                Obj::Nat(_) => {}
                Obj::Clo { body: ir, env_start, env_len, .. }
                | Obj::Thunk { ir, env_start, env_len } => {
                    if self.compiler.is_lossy(ir) {
                        return false;
                    }
                    let s = env_start as usize;
                    todo.extend_from_slice(&self.heap.args[s..s + env_len as usize]);
                }
                Obj::App { def_id, args_start, args_len } => {
                    let s = args_start as usize;
                    let args = &self.heap.args[s..s + args_len as usize];
                    match self.compiler.defs[def_id as usize] {
                        DefKind::Ctor { num_params, num_fields, proof_mask }
                            if args_len == num_params + num_fields =>
                        {
                            let fields = &args[usize::from(num_params)..];
                            todo.extend(fields.iter().enumerate().filter_map(|(i, &field)| {
                                (i >= 64 || proof_mask & (1u64 << i) == 0).then_some(field)
                            }));
                        }
                        DefKind::QuotMk if args_len == 3 => todo.push(args[2]),
                        _ => {
                            // The value does not keep the constant's levels.
                            let name = self.compiler.def_names[def_id as usize];
                            if !self.kernel.raw_constant(&name).is_some_and(|c| c.params.is_empty())
                            {
                                return false;
                            }
                            todo.extend_from_slice(args);
                        }
                    }
                }
                Obj::Ind(_) | Obj::Fwd(_) => return false,
            }
        }
        true
    }

    /// Apply the single rule of a K-like recursor to its parameters, motives
    /// and minor premises (the constructor has no fields), dropping the
    /// indices and the major premise.
    fn finish_k_rec(&mut self, rec_def: u32, arg_base: usize, arg_count: usize) -> R<EvalMode> {
        let DefKind::Rec {
            before,
            major_at,
            ref rules,
            ..
        } = self.compiler.defs[rec_def as usize]
        else {
            return Err(Stuck);
        };
        let (before, major_at, rule_ir) = (before as usize, major_at as usize, rules[0].2);
        let tail_count = arg_count - (major_at + 1);
        let total = before + tail_count;
        self.tmp_args.clear();
        self.tmp_args
            .extend_from_slice(&self.arg_stack[arg_base..arg_base + before]);
        self.tmp_args
            .extend_from_slice(&self.arg_stack[arg_base + major_at + 1..arg_base + arg_count]);
        self.arg_stack.truncate(arg_base);
        if let Ir::Lam {
            arity,
            body,
            capture: 0,
        } = self.compiler.ir[rule_ir.0 as usize]
            && total >= arity as usize
        {
            let arity = arity as usize;
            self.cur_env.clear();
            self.cur_env.extend_from_slice(&self.tmp_args[..arity]);
            if total > arity {
                self.arg_stack.extend_from_slice(&self.tmp_args[arity..]);
                self.frames.push(Frame::Apply {
                    arg_base,
                    arg_count: total - arity,
                });
            }
            return Ok(EvalMode::Eval(body));
        }
        self.arg_stack.extend_from_slice(&self.tmp_args);
        self.frames.push(Frame::Apply {
            arg_base,
            arg_count: total,
        });
        self.cur_env.clear();
        Ok(EvalMode::Eval(rule_ir))
    }
}

enum NatHead {
    Small(u32),
    Big(NatId),
    Succ(H),
}

enum EvalMode {
    Force(H),
    Eval(IrId),
    Return(H),
}

// ---------------------------------------------------------------------------
// Entry points on `Kernel`


impl Machine<'_> {
}

/// An unordered pair of terms as a key (smaller id first).
#[inline]
pub(super) fn closed_pair_key(a: ExprId, b: ExprId) -> (ExprId, ExprId) {
    if a.raw() <= b.raw() { (a, b) } else { (b, a) }
}

impl Kernel {
    fn with_fast_eval<T>(&mut self, f: impl FnOnce(&mut Machine<'_>) -> T) -> T {
        debug_assert!(!self.in_fast_eval);
        // A string literal compiles to `String.ofByteArray bytes proof` only
        // when the constructor's proof fields are known, and the compiler
        // sees the kernel read-only: a `String` loaded with deferred checks
        // has none until asked. Without them every literal was stuck.
        if self.format_v32
            && let Some(ctor) = self
                .structures
                .get(&Name::new(super::literal::STRING))
                .map(|info| info.ctor)
        {
            self.ensure_proof_fields(ctor);
        }
        self.in_fast_eval = true;
        let mut boxed = self
            .fast_eval
            .take()
            .unwrap_or_else(|| Box::new(FastEvalState::new()));
        boxed.prepare_for(self);
        let mut machine = Machine::from_state(self, *boxed);
        let out = f(&mut machine);
        let (kernel, st) = machine.into_state();
        kernel.fast_eval = Some(Box::new(st));
        kernel.in_fast_eval = false;
        out
    }

    /// Evaluate a closed `ExprId` of Boolean type to `Some(true)` (`Bool.true`)
    /// or `Some(false)` (`Bool.false`), returning `None` if stuck/unsupported.
    pub(super) fn fast_eval_bool_expr(&mut self, expr: ExprId) -> Option<bool> {
        if self.in_fast_eval
            || !fast_eval_enabled()
            || !self.is_canonical_bool()
            || self.arena.highest_bvar(expr).is_some()
            || self.arena.highest_local(expr).is_some()
        {
            return None;
        }
        crate::profile_span!("fast_eval_bool");
        self.with_fast_eval(|machine| {
            let raw = machine
                .compiler
                .compile_expr(machine.kernel, &mut machine.nats, expr);
            let ir = machine
                .compiler
                .opt_ir(machine.kernel, &mut machine.nats, raw, 0);
            let root = machine.heap.alloc(Obj::Thunk {
                ir,
                env_start: 0,
                env_len: 0,
            });
            machine.eval_bool(root)
        })
    }


    /// Evaluate a closed `ExprId` of type `Nat` to a literal, returning
    /// `None` if stuck, unsupported or too long.
    pub(super) fn fast_eval_nat_expr(&mut self, expr: ExprId) -> Option<crate::arena::lit::NatLit> {
        if self.in_fast_eval
            || !fast_eval_enabled()
            || !self.is_canonical_bool()
            || self.arena.highest_bvar(expr).is_some()
            || self.arena.highest_local(expr).is_some()
        {
            return None;
        }
        crate::profile_span!("fast_eval_nat");
        self.with_fast_eval(|machine| {
            let raw = machine
                .compiler
                .compile_expr(machine.kernel, &mut machine.nats, expr);
            let ir = machine
                .compiler
                .opt_ir(machine.kernel, &mut machine.nats, raw, 0);
            let root = machine.heap.alloc(Obj::Thunk {
                ir,
                env_start: 0,
                env_len: 0,
            });
            let val = machine.run_whnf(root).ok()?;
            let val = machine.heap.deref(val);
            match machine.extract_nat_head(val)? {
                NatHead::Small(n) => Some(crate::arena::lit::NatLit::from_u64(u64::from(n))),
                NatHead::Big(id) => {
                    let n = machine.nats.value(id, &machine.kernel.arena).ok()?;
                    Some(crate::arena::lit::NatLit::from_big(n))
                }
                NatHead::Succ(_) => None,
            }
        })
    }

    /// Return `true` only when two closed expressions provably reduce to
    /// distinct literals or distinct constructors of a non-`Prop` inductive at
    /// the same non-proof data path.
    pub(super) fn fast_eval_disprove_closed(&mut self, a: ExprId, b: ExprId) -> bool {
        self.fast_eval_disprove_closed_inner(a, b, None, true).0
    }

    /// Same as [`Self::fast_eval_disprove_closed`], without caching the
    /// `ExprId` pair in `self.refuted_closed` (for temporary quoted terms).
    pub(super) fn fast_eval_disprove_closed_uncached(&mut self, a: ExprId, b: ExprId) -> bool {
        self.fast_eval_disprove_closed_inner(a, b, None, false).0
    }


    /// Whether the fast evaluator has already shown, in this declaration,
    /// that the closed terms `a` and `b` reduce to different data.
    #[inline]
    pub(super) fn known_refuted_closed(&self, a: ExprId, b: ExprId) -> bool {
        !self.refuted_closed.is_empty()
            && self.refuted_closed.contains(&closed_pair_key(a, b))
    }

    fn fast_eval_disprove_closed_inner(
        &mut self,
        a: ExprId,
        b: ExprId,
        budget: Option<u64>,
        cache: bool,
    ) -> (bool, u64) {
        if self.in_fast_eval
            || !fast_eval_enabled()
            || self.arena.highest_bvar(a).is_some()
            || self.arena.highest_bvar(b).is_some()
            || self.arena.highest_local(a).is_some()
            || self.arena.highest_local(b).is_some()
        {
            return (false, 0);
        }
        if cache && self.known_refuted_closed(a, b) {
            return (true, 0);
        }
        crate::profile_span!("fast_eval_disprove");
        let (refuted, steps) = self.with_fast_eval(|machine| {
            if let Some(budget) = budget {
                machine.step_limit = machine.step_limit.min(budget);
            }
            let raw_a = machine
                .compiler
                .compile_expr(machine.kernel, &mut machine.nats, a);
            let ir_a = machine
                .compiler
                .opt_ir(machine.kernel, &mut machine.nats, raw_a, 0);
            let raw_b = machine
                .compiler
                .compile_expr(machine.kernel, &mut machine.nats, b);
            let ir_b = machine
                .compiler
                .opt_ir(machine.kernel, &mut machine.nats, raw_b, 0);
            let ha = machine.heap.alloc(Obj::Thunk {
                ir: ir_a,
                env_start: 0,
                env_len: 0,
            });
            let hb = machine.heap.alloc(Obj::Thunk {
                ir: ir_b,
                env_start: 0,
                env_len: 0,
            });
            let refuted = machine.disprove_equal(ha, hb);
            (refuted, machine.steps)
        });
        if cache && refuted {
            self.refuted_closed.insert(closed_pair_key(a, b));
        }
        (refuted, steps)
    }

    /// Return `true` only when two open `Bool` or `Nat` expressions (containing
    /// free `Node::Local`s, no loose `Bvar`s) provably WHNF to distinct
    /// irreducible heads (distinct constructors, or distinct stuck non-Prop
    /// non-structure recursor/projection/local heads).
    pub(super) fn fast_eval_disprove_open(&mut self, a: ExprId, b: ExprId) -> bool {
        if self.in_fast_eval
            || !fast_eval_enabled()
            || !self.is_canonical_bool()
            || !self.has_nat()
            || self.arena.highest_bvar(a).is_some()
            || self.arena.highest_bvar(b).is_some()
        {
            return false;
        }
        crate::profile_span!("fast_eval_disprove_open");
        self.in_fast_eval = true;
        let mut boxed = self.fast_eval_open.take().unwrap_or_else(|| {
            let mut st = FastEvalState::new();
            st.compiler.keep_proof_fields = true;
            Box::new(st)
        });
        boxed.prepare_for(self);
        let mut machine = Machine::from_state(self, *boxed);
        machine.allow_locals = true;
        machine.step_limit = 3_000_000;
        // Refutations that pay off compile a few thousand IR nodes; the
        // ones that compile whole libraries never conclude (init: 66 calls
        // to the 200K limit, none refuted). Cap the compilation.
        machine.compiler.ir_limit = (machine.compiler.ir.len() + OPEN_IR_BUDGET).min(MAX_IR_NODES);
        let raw_a = machine
            .compiler
            .compile_expr(machine.kernel, &mut machine.nats, a);
        let ir_a = machine
            .compiler
            .opt_ir(machine.kernel, &mut machine.nats, raw_a, 0);
        let raw_b = machine
            .compiler
            .compile_expr(machine.kernel, &mut machine.nats, b);
        let ir_b = machine
            .compiler
            .opt_ir(machine.kernel, &mut machine.nats, raw_b, 0);
        let ha = machine.heap.alloc(Obj::Thunk {
            ir: ir_a,
            env_start: 0,
            env_len: 0,
        });
        let hb = machine.heap.alloc(Obj::Thunk {
            ir: ir_b,
            env_start: 0,
            env_len: 0,
        });
        let exhausted = machine.compiler.ir.len() >= machine.compiler.ir_limit;
        let refuted = !exhausted && machine.disprove_open_equal(ha, hb);
        machine.compiler.ir_exhausted |= machine.compiler.ir.len() >= machine.compiler.ir_limit;
        machine.compiler.ir_limit = MAX_IR_NODES;
        let (kernel, st) = machine.into_state();
        kernel.fast_eval_open = Some(Box::new(st));
        kernel.in_fast_eval = false;
        refuted
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn used_params_preserves_free_variables_under_binders() {
        let mut c = Compiler::new();
        for arity in [2, u16::MAX - 1] {
            let local = c.push_ir(Ir::Bvar(arity - 1));
            let free = c.push_ir(Ir::Bvar(arity));
            let body = c.push_app(local, &[free]);
            let lam = c.push_ir(Ir::Lam { arity, body, capture: 0 });
            assert_eq!(c.used_params(lam, 3), 0b100);
        }
    }

    #[test]
    fn captures_are_exact_at_the_deepest_index() {
        let mut c = Compiler::new();
        assert!(matches!(c.push_ir(Ir::Bvar(u16::MAX)).0, id if id == c.stuck_ir.0));
        // `Bvar(65534)` under one more binder than `body` has: its free
        // variable is the binder's, not a variable of the closure.
        let body = c.push_ir(Ir::Bvar(u16::MAX - 1));
        assert_eq!(c.ir_capture[body.0 as usize], u16::MAX);
        assert_eq!(c.free_bvars(body, u16::MAX), 0);
        assert_eq!(c.free_bvars(body, u16::MAX - 1), 1);
        assert_eq!(c.free_bvars(body, u16::MAX), 0);
        // Shifting it past the last index gives up.
        assert_eq!(c.shift_ir(body, 0, 1), c.stuck_ir);
    }

    #[test]
    fn cheap_constructor_cache_waits_for_resolution() {
        let mut c = Compiler::new();
        let head = c.push_ir(Ir::Const(c.nat_succ_def));
        let arg = c.push_ir(Ir::Bvar(0));
        let app = c.push_app(head, &[arg]);
        assert!(!c.is_cheap_value(app));
        c.defs[c.nat_succ_def as usize] = DefKind::Ctor {
            num_params: 0,
            num_fields: 1,
            proof_mask: 0,
        };
        assert!(c.is_cheap_value(app));
        assert_eq!(c.clo_used_mask(app, 2), 0b10);
        assert!(c.analysis[app.0 as usize].cheap_ctor);
    }

    #[test]
    fn tagged_handle_roundtrip() {
        assert!(H::ERASED.is_imm());
        assert!(H::BOOL_TRUE.is_imm());
        assert!(H::BOOL_FALSE.is_imm());
        assert_eq!(H::ERASED.as_bool(), None);
        assert_eq!(H::ERASED.as_small_nat(), None);
        assert_eq!(H::BOOL_TRUE.as_bool(), Some(true));
        assert_eq!(H::BOOL_FALSE.as_bool(), Some(false));
        assert_eq!(H::BOOL_TRUE.as_small_nat(), None);
        for n in [0u32, 1, 21, 1024, SMALL_NAT_LIMIT - 1] {
            let h = H::small_nat(n);
            assert!(h.is_imm());
            assert_eq!(h.as_small_nat(), Some(n));
            assert_eq!(h.as_bool(), None);
        }
        let ptr = H(42);
        assert!(!ptr.is_imm());
        assert_eq!(ptr.as_small_nat(), None);
        assert_eq!(ptr.as_bool(), None);
    }

    #[test]
    fn beta_subst_preserves_debruijn_and_shares_multiuse() {
        let mut c = Compiler::new();
        // Inside body of a 2-arg lambda `(λ a b => (a + a) + (b + outer_0))`:
        // param 0 (a) = Bvar(1), param 1 (b) = Bvar(0), outer_0 = Bvar(2).
        let b0 = c.push_ir(Ir::Bvar(0));
        let b1 = c.push_ir(Ir::Bvar(1));
        let b2 = c.push_ir(Ir::Bvar(2));
        let aa = c.push_ir(Ir::Native2 {
            op: NatOp::Add,
            a: b1,
            b: b1,
        });
        let bo = c.push_ir(Ir::Native2 {
            op: NatOp::Add,
            a: b0,
            b: b2,
        });
        let body = c.push_ir(Ir::Native2 {
            op: NatOp::Add,
            a: aa,
            b: bo,
        });
        // Arg 0 is a non-cheap expr `(outer_0 + 7)` used twice -> must become Let!
        // Arg 1 is cheap `SmallNat(3)` -> inlined directly.
        let seven = c.push_ir(Ir::SmallNat(7));
        let three = c.push_ir(Ir::SmallNat(3));
        let arg0 = c.push_ir(Ir::Native2 {
            op: NatOp::Add,
            a: b0,
            b: seven,
        });
        let out = c.beta_subst(body, 2, &[arg0, three]);
        // Expect `Let(val = arg0, Native2(Add, Native2(Add, Bvar(0), Bvar(0)), Native2(Add, 3, Bvar(1))))`.
        let Ir::Let { val, body: inner } = c.ir[out.0 as usize] else {
            panic!("expected Let for multi-use non-cheap arg");
        };
        assert_eq!(val, arg0);
        let Ir::Native2 { a: left, b: right, .. } = c.ir[inner.0 as usize] else {
            panic!("expected Native2");
        };
        let Ir::Native2 { a: l1, b: l2, .. } = c.ir[left.0 as usize] else {
            panic!("expected left Native2");
        };
        assert!(matches!(c.ir[l1.0 as usize], Ir::Bvar(0)));
        assert!(matches!(c.ir[l2.0 as usize], Ir::Bvar(0)));
        let Ir::Native2 { a: r1, b: r2, .. } = c.ir[right.0 as usize] else {
            panic!("expected right Native2");
        };
        assert!(matches!(c.ir[r1.0 as usize], Ir::SmallNat(3)));
        // `outer_0` shifted by +1 for the 1 inserted Let -> Bvar(1).
        assert!(matches!(c.ir[r2.0 as usize], Ir::Bvar(1)));
    }

    #[test]
    fn closure_memo_keys_distinguish_arity() {
        let mut kernel = Kernel::default();
        let mut m = Machine::new(&mut kernel);
        let body = m.compiler.push_ir(Ir::Bvar(0));
        // `fun x => x` (arity 1) vs `fun x y => y` (arity 2) share `body = Bvar(0)`.
        let clo1 = m.heap.alloc(Obj::Clo {
            arity: 1,
            body,
            env_start: 0,
            env_len: 0,
        });
        let clo2 = m.heap.alloc(Obj::Clo {
            arity: 2,
            body,
            env_start: 0,
            env_len: 0,
        });
        assert_ne!(m.extract_closed_key(clo1), m.extract_closed_key(clo2));
        assert_ne!(m.extract_captured_key(clo1), m.extract_captured_key(clo2));
    }

    #[test]
    fn fast_eval_does_not_trust_string_decidable_by_name() {
        use crate::arena::level::Levels;
        let mut kernel = Kernel::default();
        // Build `Decidable.decide _ (Fake.instDecidableEqString "a" "a")` without
        // defining `Decidable.decide` or `instDecidableEqString`: must return None.
        let decide = kernel.intern(Node::Const(
            Name::new("s9:Decidables6:decide"),
            Levels::empty(),
        ));
        let prop = kernel.intern(Node::Const(Name::new("s4:True"), Levels::empty()));
        let fake_inst = kernel.intern(Node::Const(
            Name::new("s4:Fakes21:instDecidableEqString"),
            Levels::empty(),
        ));
        let s1 = kernel.intern(Node::String(crate::arena::lit::StrLit::new("a")));
        let s2 = kernel.intern(Node::String(crate::arena::lit::StrLit::new("a")));
        let app1 = kernel.intern(Node::App(fake_inst, s1));
        let app2 = kernel.intern(Node::App(app1, s2));
        let d1 = kernel.intern(Node::App(decide, prop));
        let expr = kernel.intern(Node::App(d1, app2));
        assert_eq!(kernel.fast_eval_bool_expr(expr), None);
    }


    #[test]
    fn fast_eval_disprove_closed_handles_open_and_unknown_safely() {
        let mut kernel = Kernel::default();
        // Without canonical `Nat` registered, `fast_eval_disprove_closed` must
        // conservatively return `false` (inconclusive).
        let n1 = kernel.intern(Node::Nat(crate::arena::lit::NatLit::from_u64(1)));
        let n2 = kernel.intern(Node::Nat(crate::arena::lit::NatLit::from_u64(2)));
        assert!(!kernel.fast_eval_disprove_closed(n1, n2));
        // Open terms must never be disproved.
        let b0 = kernel.intern(Node::Bvar(0));
        assert!(!kernel.fast_eval_disprove_closed(b0, n1));
    }

    #[test]
    fn fast_eval_disprove_open_soundness() {
        let mut kernel = Kernel::default();
        let mut m = Machine::new(&mut kernel);
        m.allow_locals = true;
        // Neutral tag round-trips and opacity invariant.
        let loc1 = H::local(1);
        let loc2 = H::local(2);
        assert!(loc1.is_local_neutral());
        assert_eq!(loc1.as_local(), Some(1));
        assert!(!H::NEUTRAL_OPAQUE.is_local_neutral());
        assert_eq!(m.open_head_tag(H::NEUTRAL_OPAQUE), None);
        let nr1 = H::neutral_nat_rec_for(loc1);
        let nr2 = H::neutral_nat_rec_for(loc2);
        let nr_gen = H::neutral_nat_rec_for(H::NEUTRAL_PROJ);
        assert_eq!(nr1.as_nat_rec_local(), Some(1));
        assert_eq!(nr2.as_nat_rec_local(), Some(2));
        assert_eq!(nr_gen, H::NEUTRAL_NAT_REC);
        // Distinct locals / distinct local-major Nat.rec / neutral vs constructor are disproved.
        assert!(m.disprove_open_equal(loc1, loc2));
        assert!(m.disprove_open_equal(loc1, H::BOOL_TRUE));
        assert!(m.disprove_open_equal(nr1, nr2));
        assert!(m.disprove_open_equal(nr1, H::small_nat(0)));
        assert!(m.disprove_open_equal(H::NEUTRAL_PROJ, H::BOOL_FALSE));
        // Equal heads, generic NEUTRAL_NAT_REC vs local-major Nat.rec, or opaque heads are conservative (`false`).
        assert!(!m.disprove_open_equal(loc1, loc1));
        assert!(!m.disprove_open_equal(nr1, nr1));
        assert!(!m.disprove_open_equal(nr1, H::NEUTRAL_NAT_REC));
        assert!(!m.disprove_open_equal(H::NEUTRAL_NAT_REC, nr2));
        assert!(!m.disprove_open_equal(H::NEUTRAL_OPAQUE, H::BOOL_TRUE));
        assert!(!m.disprove_open_equal(H::NEUTRAL_PROJ, H::NEUTRAL_PROJ));
    }
}
