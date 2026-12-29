//! A second attempt before the hash-consed checker: checking a declaration
//! where the export has it, row by row.
//!
//! A row of the export is typed in a frame, a plain run of values in which
//! loose variable `i` is cell `i`; the type that comes out is a value. The
//! value of an argument is made only when a later type reads it, so most of
//! a proof is checked and never evaluated. A function or function type is a
//! closure: its row and the values of the variables the row reads, and no
//! others. What is known of a row for some values of the variables it reads
//! holds wherever they have these values, which is the key of every cache
//! here.
//!
//! Every value is interned in one of two stores, one for values that
//! mention an opened binder and one for the others, and carries what was
//! found out about it: its type, its weak head normal forms, its unfolding.
//! An opened binder is named by its type and by how many binders of that
//! type were open before it, so the same term under the same types is the
//! same value in every declaration.
//!
//! This checker only accepts. Whatever it cannot accept, for any reason,
//! goes to the hash-consed checker (`hc`), which alone decides rejections.
//! The design follows the fast kernel of `pluplu`.

use super::{
    FLAG_HAS_VALUE, FLAG_INDUCTIVE, FLAG_PARTIAL, FLAG_QUOTIENT, FLAG_RECURSOR, FLAG_UNSAFE,
    Kernel,
};
use crate::arena::{
    expr::{ExprId, Node},
    interner::{BVAR_MASK_BITS, BVAR_MASK_OVERFLOW, IS_BVAR_BIT, META_READY_BIT, UNIV_PARAM_BIT},
    level::{LevelNode, Levels, Univ},
    lit::NatLit,
    name::{Name, Params},
};
use crate::hash::HashMap;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering::Relaxed};

mod conv;
mod copies;
mod eval;
mod info;
mod reduce;
mod store;
mod typing;

use store::{Loose, NearLine, Shut, Tier};

/// A value: where its record begins in the store, in units of 8 bytes.
/// Zero is no value.
pub(super) type V = u32;

/// Why a computation ended early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Stop {
    /// The declaration is not accepted here.
    Fail,
    /// The comparison or reduction in progress has used up its budget.
    Budget,
}

type R<T> = Result<T, Stop>;

// ---------------------------------------------------------------------------
// Values.

const T_PH: u32 = 1;
/// `a`: the level.
const T_SORT: u32 = 2;
/// `a`: the name, `b`: the levels, then what the declaration says.
const T_CONST: u32 = 3;
/// `a`: the head, never an application or a function; then the arguments,
/// last first.
const T_APP: u32 = 4;
/// `a`: the structure's name, `b`: the structure; the field above `SUB_SHIFT`.
const T_PROJ: u32 = 5;
/// `a`: the row of the function, then the values that it reads.
const T_LAM: u32 = 6;
/// The same for a function type.
const T_PI: u32 = 7;
/// `a`: the row of a function: the type of that function.
const T_PILAM: u32 = 8;
/// `(a, b)`: the literal.
const T_NAT: u32 = 9;
const T_STR: u32 = 10;
const T_BYTES: u32 = 11;
/// `a`: how many binders of this type were open, `b`: the type.
const T_LOCAL: u32 = 12;
/// `a`: a row, then the values that it reads: holds what is known of that
/// row there.
const T_RUN: u32 = 13;

/// What a term with this head may do; an application has the flags of its
/// head.
const F_CORE: u32 = 1 << 4;
const F_DELTA: u32 = 1 << 5;
const F_NAT: u32 = 1 << 6;
const F_FORMER: u32 = 1 << 7;
const F_HEAD: u32 = F_CORE | F_DELTA | F_NAT | F_FORMER;
/// Above the flags: how many arguments, which field, which universe
/// substitution.
const SUB_SHIFT: u32 = 8;
const SUB_MAX: u32 = 0x00FF_FFFF;

const ID_BITS: u32 = 27;
const ID_MASK: u32 = (1 << ID_BITS) - 1;
/// The bit of the ids of values that mention an opened binder.
const OPEN: V = 1 << (ID_BITS - 1);
/// Stands for a variable that nothing reads.
const PH: V = 4;

/// With a value's type: the term it is has been checked; it is a proof or
/// not; being a type, it is a proposition or not.
const TY_CHECKED: u32 = 1 << 31;
const TY_PROOF: u32 = 1 << 30;
const TY_DATA: u32 = 1 << 29;
const TY_PROP: u32 = 1 << 28;
const TY_TYPE: u32 = 1 << 27;

/// In a cache, with a type: the row has only been typed, not checked. With
/// a value: it does not show all of the row.
const UNCHECKED: u32 = 1 << 31;
const PART: u32 = 1 << 31;

/// A value's record: a head of 24 bytes, then what the value is made of.
/// Zero is "not known" in all that is remembered.
#[repr(C)]
#[derive(Clone, Copy)]
struct Val {
    w: u32,
    ty: u32,
    /// The weak head normal form without unfolding; of a binder, its domain.
    m0: u32,
    /// The same with the structures of projections reduced without
    /// unfolding; of a constant, its substitution plus one.
    m1: u32,
    /// The weak head normal form; of a binder, what `inst` gives if that is
    /// the same for every argument.
    m2: u32,
    /// What it unfolds to; of the type of a function, 1 if the function has
    /// been checked.
    m3: u32,
    a: u32,
    b: u32,
}

const _: () = assert!(std::mem::size_of::<Val>() == 32);

// What a constant's declaration tells about its applications (`info`).
const CI_ARGS: u32 = 48;
const CI_SKIP: u64 = (1 << CI_ARGS) - 1;
const CI_ARITY_SHIFT: u32 = 48;
const CI_PROOF: u64 = 1 << 56;
const CI_DATA: u64 = 1 << 57;
const CI_PROP: u64 = 1 << 58;
const CI_TYPE: u64 = 1 << 59;
const CI_KNOWN: u64 = 1 << 63;

// In the last word of a constant's record.
const CK_CTOR: u32 = 1 << 31;

const READS: u32 = (1 << BVAR_MASK_BITS) - 1;
const READS_ANY: u32 = READS | BVAR_MASK_OVERFLOW;
/// A cache entry is found by at most so many values.
const KEY_VALUES: u32 = 12;

const CELL: u64 = 1 << 32;

const Q_FALSE: u8 = 0;
const Q_TRUE: u8 = 1;
const Q_UNDEF: u8 = 2;

const SHUT_BITS: u32 = 13;
const LOOSE_BITS: u32 = 12;
const LEVEL_BITS: u32 = 12;
const LIST_BITS: u32 = 11;
const CONST_BITS: u32 = 12;
const EQUAL_BITS: u32 = 13;
const INFO_BITS: u32 = 12;

#[inline(always)]
fn spot(key: u64, bits: u32) -> usize {
    (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - bits)) as usize
}

#[inline(always)]
fn pair_key(a: V, b: V) -> u64 {
    if a < b { u64::from(a) << 32 | u64::from(b) } else { u64::from(b) << 32 | u64::from(a) }
}

#[derive(Clone, Copy, Default)]
struct LevelSlot {
    key: u64,
    val: u32,
    used: u32,
}

#[derive(Clone, Copy)]
struct ConstSlot {
    key: u64,
    val: V,
}

#[derive(Clone, Copy, Default)]
struct InfoSlot {
    name: u32,
    used: u32,
    info: u64,
}

/// How much work a guess may cost (see `Fk::guess`): steps outside of
/// guesses earn steps for them, a guess that runs out doubles what the next
/// may use, and one that ends halves it again.
struct ProbeBudget {
    limit: u64,
    lost: u64,
    inside: u64,
}

impl ProbeBudget {
    const MOST: u64 = 1 << 24;
    const ADVANCE: u64 = 8192;
    const START: u64 = 8192;
    const SHORT: u64 = 128;

    fn begin(&mut self) {
        self.limit = Self::START;
        self.lost = 0;
        self.inside = 0;
    }

    fn next(&self, steps: u64) -> u64 {
        let earned = Self::ADVANCE + 2 * (steps - self.inside);
        if earned >= self.lost + self.limit { self.limit } else { Self::SHORT }
    }

    fn ended(&mut self, spent: u64) {
        self.inside += spent;
        if self.limit > Self::START {
            self.limit /= 2;
        }
    }

    fn ran_out(&mut self, spent: u64) {
        self.inside += spent;
        self.lost += spent;
        if self.limit < Self::MOST {
            self.limit *= 2;
        }
    }
}

/// Constants the rules name.
#[derive(Clone, Copy)]
struct Names {
    nat: u32,
    zero: u32,
    succ: u32,
    string: u32,
    byte_array: u32,
    yes: u32,
    no: u32,
    quot_mk: u32,
    quot_lift: u32,
    quot_ind: u32,
}

/// Two calls whose arguments may be equal, as far as a guess has shown.
#[derive(Clone, Copy, Default)]
struct Unsettled {
    t: V,
    s: V,
}

pub(super) struct Fk {
    k: *mut Kernel,
    // ---- rows
    words: *const u64,
    metas: *const AtomicU32,
    /// The rows that lie one behind the other at `words`, and all that stay
    /// as they are while the kernel lives: only these are read.
    nflat: u32,
    nrows: u32,
    // ---- values, in reserved address space: a record never moves
    mem: *mut u64,
    lines: *mut NearLine,
    tier: [Tier; 2],
    /// The stack of frames grows down: the lowest cell in use.
    fsp: *mut V,
    fbase: *mut V,
    fend: *mut V,
    stack_floor: usize,
    // ---- universe levels
    subs: Vec<(Params, Levels)>,
    sub_ids: HashMap<(u32, u32), u32>,
    lvc: Box<[LevelSlot]>,
    llc: Box<[LevelSlot]>,
    canon: Vec<Univ>,
    canon_lists: Vec<Levels>,
    univ_eq: HashMap<(u32, u32), bool>,
    // ---- caches
    shut: *mut Shut,
    loose: *mut Loose,
    cvc: Box<[ConstSlot]>,
    infos: Box<[InfoSlot]>,
    /// The last pairs found equal.
    eq_last: Box<[u64]>,
    /// For a declaration that takes very many steps, all of them; those of
    /// closed values apart.
    eq_yes: [HashMap<u64, ()>; 2],
    /// Calls of the same function whose arguments differ: per declaration.
    eq_no: HashMap<u64, ()>,
    /// ... whose comparison ran out, and the budget it had.
    eq_out: HashMap<u64, u32>,
    unit_like: [HashMap<V, bool>; 2],
    // ---- opened binders
    open_ty: Vec<V>,
    lcount: HashMap<V, u32>,
    // ---- scratch
    stk: Vec<u32>,
    gathered: Box<[u64; 40]>,
    // ---- the variables of rows that read far ones
    wide: Vec<eval::WideSlot>,
    wide_n: u32,
    fars: Vec<u32>,
    wide_stk: Vec<u32>,
    seen_wide: Box<[u64]>,
    // ---- which rows are copies of which (`copies`)
    /// A word for each of the first `ncopy` rows, and the table that goes
    /// with them; the rows up to `kept` never leave memory.
    reps: *const AtomicU32,
    slab: *const crate::arena::copies::CopySlab,
    ncopy: u32,
    kept: u32,
    copy_stk: Vec<u32>,
    field_rows: Box<[reduce::FieldRow]>,
    /// Whether the environment has `String` as the literals need it: asked
    /// once per declaration.
    has_string: Option<bool>,
    #[cfg(feature = "profile")]
    cnt: [u64; C::N as usize],
    /// Goes up each time evaluation drops something of a row: the types of
    /// the binders of a function that is given its arguments, a `let`, the
    /// other fields of a constructor's application. A value shows all of its
    /// row if the count is the same before and after the row's evaluation.
    left_out: u64,
    /// The value of the application that is typed next, if it is known and
    /// shows all of the row.
    shown: V,
    steps: u64,
    step_limit: u64,
    /// Where the comparison in progress stops, as far as it is a guess.
    step_stop: u64,
    /// Where a reduction is broken off.
    step_hard: u64,
    probing: bool,
    /// The guess in progress is known to need more than it has.
    cut: bool,
    probe: ProbeBudget,
    closed_limit: u32,
    open_limit: u32,
    /// The highest visibility limit this session has served.
    limit_seen: u32,
    names: Option<Names>,
    has_nat: bool,
    format_v32: bool,
    why: &'static str,
}

// SAFETY: the pointers are to memory the checker owns, or are set for the
// duration of one check from the kernel that runs it.
unsafe impl Send for Fk {}

/// What the checker did, for `AITP_FK_STAT`.
pub(super) static TRIED: AtomicU64 = AtomicU64::new(0);
pub(super) static ACCEPTED: AtomicU64 = AtomicU64::new(0);
pub(super) static STEPS: AtomicU64 = AtomicU64::new(0);
pub(super) static SESSIONS: AtomicU64 = AtomicU64::new(0);
/// Why sessions ended: a new checker, other rows, a lower limit, too many
/// values, too many open values.
pub(super) static ENDS: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];
static WHY: std::sync::Mutex<Vec<(&'static str, u64, u64)>> = std::sync::Mutex::new(Vec::new());

/// 0: off, 1: on, 2: on, and the hash-consed checker runs as well.
pub(super) fn mode() -> u8 {
    static MODE: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("AITP_FK").as_deref() {
        Ok("0") => 0,
        Ok("shadow") => 2,
        _ => 1,
    })
}

fn stat() -> bool {
    static STAT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *STAT.get_or_init(|| std::env::var_os("AITP_FK_STAT").is_some())
}

/// `AITP_FK_COPIES=0`: every row stands for itself.
fn copies() -> bool {
    static COPIES: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *COPIES.get_or_init(|| std::env::var("AITP_FK_COPIES").as_deref() != Ok("0"))
}

/// Print what the checker did, if asked to.
pub(crate) fn report() {
    if !stat() {
        return;
    }
    eprintln!(
        "[fk] tried {} accepted {} steps {} sessions {} disagreed {}",
        TRIED.load(Relaxed),
        ACCEPTED.load(Relaxed),
        STEPS.load(Relaxed),
        SESSIONS.load(Relaxed),
        DISAGREED.load(Relaxed)
    );
    eprintln!(
        "[fk] new {} rows {} limit {} values {} open {}",
        ENDS[0].load(Relaxed),
        ENDS[1].load(Relaxed),
        ENDS[2].load(Relaxed),
        ENDS[3].load(Relaxed),
        ENDS[4].load(Relaxed)
    );
    #[cfg(feature = "profile")]
    for (i, name) in COUNT_NAMES.iter().enumerate() {
        eprintln!("[fk] {:>14} {name}", COUNTS[i].load(Relaxed));
    }
    let mut why = WHY.lock().unwrap().clone();
    why.sort_by_key(|w| std::cmp::Reverse(w.2));
    for (reason, n, steps) in why {
        eprintln!("[fk]   {n:>8} {steps:>12} {reason}");
    }
}

/// The other checker rejects what this one accepted (`AITP_FK=shadow`).
pub(super) static DISAGREED: AtomicU64 = AtomicU64::new(0);

#[cold]
pub(super) fn disagreed(name: &str) {
    DISAGREED.fetch_add(1, Relaxed);
    eprintln!("[fk] ACCEPTED BUT REJECTED BY hc: {name}");
}

fn note_why(reason: &'static str, steps: u64) {
    let mut why = WHY.lock().unwrap();
    match why.iter_mut().find(|w| w.0 == reason) {
        Some(w) => {
            w.1 += 1;
            w.2 += steps;
        }
        None => why.push((reason, 1, steps)),
    }
}

/// Count an event, in builds that profile.
macro_rules! count {
    ($self:ident, $c:ident) => {
        #[cfg(feature = "profile")]
        {
            $self.cnt[crate::kernel::fk::C::$c as usize] += 1;
        }
    };
}
pub(self) use count;

/// What `count!` counts.
#[allow(dead_code)]
#[derive(Clone, Copy)]
#[repr(usize)]
pub(self) enum C {
    EvalBvar,
    EvalShutHit,
    EvalShutMiss,
    EvalLooseHit,
    EvalLooseMiss,
    EvalFar,
    EvalClosure,
    EvalMiss,
    TypeBvar,
    TypeShutHit,
    TypeShutMiss,
    TypeLooseHit,
    TypeLooseMiss,
    TypeFar,
    TypeLam,
    TypeLamDone,
    TypeOfMiss,
    ArgBvar,
    ArgLam,
    ArgChecked,
    ArgTyped,
    ArgMatch,
    Intern,
    InternNew,
    ConstMiss,
    ConstNew,
    DefEq,
    DefEqCore,
    LazyDelta,
    Unfold,
    WhnfCore,
    Whnf,
    Apply,
    EvalCall,
    Inst,
    ProbeCall,
    Guess,
    ReadField,
    WideReads,
    CopyLeaf,
    CopyNone,
    CopyClosed,
    CopyKept,
    CopyLinkNew,
    CopyLinkHit,
    CopyLinkGone,
    CopyLinkOther,
    CopyTableHit,
    CopyTableNew,
    CopyVars,
    CopyCheck,
    N,
}

#[cfg(feature = "profile")]
static COUNTS: [AtomicU64; C::N as usize] = [const { AtomicU64::new(0) }; C::N as usize];
#[cfg(feature = "profile")]
const COUNT_NAMES: [&str; C::N as usize] = [
    "eval bvar", "eval shut hit", "eval shut miss", "eval loose hit", "eval loose miss", "eval far",
    "eval closure", "eval_miss", "type bvar", "type shut hit", "type shut miss", "type loose hit",
    "type loose miss", "type far", "type lam", "type lam done", "type_of miss", "arg bvar", "arg lam",
    "arg checked value", "arg typed", "arg match", "intern", "intern new", "const miss", "const new",
    "def_eq", "def_eq_core", "lazy_delta", "unfold", "whnf_core miss", "whnf miss", "apply",
    "eval_call", "inst", "probe_call", "guess", "read_field", "wide_reads", "copy: leaf",
    "copy: no parts", "copy: closed row", "copy: kept row", "copy: link new", "copy: link hit",
    "copy: link gone", "copy: link other", "copy: table hit", "copy: table new", "copy: of variables", "copy: check",
];

macro_rules! fail {
    ($self:ident, $why:literal) => {
        return Err($self.failed($why))
    };
}
pub(self) use fail;

impl Kernel {
    /// Try to accept a safe declaration. `false`: not decided here.
    pub(super) fn fk_check(
        &mut self,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        let mut fk = match self.fk.0.take() {
            Some(fk) => fk,
            None => match POOL.lock().unwrap().pop() {
                Some(fk) => fk,
                None => {
                    if stat() {
                        ENDS[0].fetch_add(1, Relaxed);
                    }
                    Box::new(Fk::new())
                }
            },
        };
        let limit = self.order_limit.unwrap_or(u32::MAX);
        let (words, metas, flat) = self.arena.flat_parts();
        let nflat = flat.min(i32::MAX as usize) as u32;
        let nrows = self.arena.stable_len().min(i32::MAX as usize) as u32;
        if fk.words != words || fk.nrows != nrows || fk.nflat != nflat {
            // Other rows: nothing that was found of the old ones holds.
            if stat() {
                ENDS[1].fetch_add(1, Relaxed);
            }
            fk.reset_session();
        }
        fk.k = self;
        fk.words = words;
        fk.metas = metas;
        fk.nflat = nflat;
        fk.nrows = nrows;
        // The arena's own, so the same for all sessions of these rows.
        match self.arena.copy_slab() {
            Some(slab) if copies() => {
                fk.reps = slab.words();
                fk.slab = slab;
                fk.ncopy = slab.rows().min(nflat).min(nrows);
                fk.kept = slab.kept();
            }
            _ => {
                fk.reps = std::ptr::null();
                fk.slab = std::ptr::null();
                fk.ncopy = 0;
                fk.kept = 0;
            }
        }
        fk.has_string = None;
        fk.has_nat = self.has_nat();
        fk.format_v32 = self.format_v32;
        let ok = fk.check_decl(limit, params, ty.raw(), value.map(ExprId::raw), theorem);
        fk.k = std::ptr::null_mut();
        #[cfg(feature = "profile")]
        for (i, c) in fk.cnt.iter_mut().enumerate() {
            if *c != 0 {
                COUNTS[i].fetch_add(*c, Relaxed);
                *c = 0;
            }
        }
        if stat() {
            TRIED.fetch_add(1, Relaxed);
            STEPS.fetch_add(fk.steps, Relaxed);
            if ok {
                ACCEPTED.fetch_add(1, Relaxed);
            } else {
                note_why(fk.why, fk.steps);
            }
        }
        self.fk.0 = Some(fk);
        ok
    }
}

/// The checkers of kernels that are gone: their memory is mapped, and what
/// they knew is dropped.
static POOL: std::sync::Mutex<Vec<Box<Fk>>> = std::sync::Mutex::new(Vec::new());

/// A kernel's checker, if it has needed one.
#[derive(Default)]
pub(super) struct Slot(pub(super) Option<Box<Fk>>);

impl Drop for Slot {
    fn drop(&mut self) {
        if let Some(mut fk) = self.0.take() {
            // The rows it read may go with the kernel.
            fk.reset_session();
            fk.words = std::ptr::null();
            fk.nrows = 0;
            fk.nflat = 0;
            if let Ok(mut pool) = POOL.lock() {
                pool.push(fk);
            }
        }
    }
}

impl Fk {
    #[cold]
    #[inline(never)]
    fn failed(&mut self, why: &'static str) -> Stop {
        self.why = why;
        Stop::Fail
    }

    #[inline(always)]
    fn k(&self) -> &Kernel {
        // SAFETY: set for the duration of the check by `fk_check`, which
        // holds the kernel and does not touch it meanwhile.
        unsafe { &*self.k }
    }

    #[inline(always)]
    fn tick(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > self.step_hard {
            return Err(self.out_of_steps());
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn out_of_steps(&mut self) -> Stop {
        if self.steps > self.step_limit {
            self.why = "step budget";
            return Stop::Fail;
        }
        Stop::Budget
    }

    /// The guess in progress has used up its budget: "not equal" means
    /// nothing now.
    #[inline(always)]
    fn spent(&self) -> bool {
        self.steps > self.step_stop
    }

    #[inline(always)]
    fn deep(&mut self) -> R<()> {
        let here = 0u8;
        if (std::ptr::addr_of!(here) as usize) < self.stack_floor {
            fail!(self, "stack");
        }
        Ok(())
    }

    /// One declaration. True: it is accepted.
    fn check_decl(
        &mut self,
        limit: u32,
        params: Params,
        ty: u32,
        value: Option<u32>,
        theorem: bool,
    ) -> bool {
        self.why = "";
        if !self.format_v32 {
            self.why = "old format";
            return false;
        }
        // What a session holds was found under the limits it has served:
        // under a lower one a constant it knows may not be visible.
        if limit < self.limit_seen
            || self.tier[0].used() > self.closed_limit
            || self.subs.len() > 1 << 20
        {
            if stat() {
                ENDS[if limit < self.limit_seen { 2 } else { 3 }].fetch_add(1, Relaxed);
            }
            self.reset_session();
        } else if self.tier[1].used() > self.open_limit {
            if stat() {
                ENDS[4].fetch_add(1, Relaxed);
            }
            self.reset_open();
        }
        self.limit_seen = limit;
        self.steps = 0;
        self.step_stop = u64::MAX;
        self.step_hard = self.step_limit;
        self.probing = false;
        self.cut = false;
        self.probe.begin();
        self.eq_no.clear();
        self.eq_out.clear();
        self.open_ty.clear();
        self.lcount.clear();
        self.stk.clear();
        self.fsp = self.fend;
        self.shown = 0;
        self.stack_floor = store::stack_floor();
        let r = self.declaration(params, ty, value, theorem);
        if r.is_err() && self.why.is_empty() {
            self.why = "budget";
        }
        r.is_ok()
    }

    fn declaration(&mut self, params: Params, ty: u32, value: Option<u32>, theorem: bool) -> R<()> {
        if params.len() > 64 {
            fail!(self, "many universe parameters");
        }
        self.need_closed(ty)?;
        let canon = self.canonical(params.len());
        let sub = self.mk_sub(params, canon)?;
        let mut cx = u64::from(sub);
        let Some(mut v) = value else {
            let t = self.typed::<true>(ty, self.fsp, cx)?;
            let s = self.ensure_sort(t)?;
            if theorem && !self.is_zero(Univ::from_raw(self.at(s).a))? {
                fail!(self, "theorem type is not a proposition");
            }
            return Ok(());
        };
        self.need_closed(v)?;
        // Both sides start in the same frame. It grows while the domains are
        // the very same rows; even a domain nothing reads must be a type.
        let mut t = ty;
        loop {
            let (wv, wt) = (self.word(v), self.word(t));
            if wv >> 62 != 1 || wt >> 62 != 2 {
                break;
            }
            let (dv, bv) = eval::pair(wv);
            let (dt, bt) = eval::pair(wt);
            if dv != dt {
                break;
            }
            let x = if self.reads0(bv) || self.reads0(bt) {
                let d = self.check_type(dt, self.fsp, cx)?.0;
                self.open_local(d)?
            } else {
                let s = self.typed::<true>(dt, self.fsp, cx)?;
                self.ensure_sort(s)?;
                PH
            };
            self.need_cells(1)?;
            // SAFETY: `need_cells` found room for the cell.
            unsafe {
                self.fsp = self.fsp.sub(1);
                *self.fsp = x;
            }
            cx += CELL;
            v = bv;
            t = bt;
        }
        let (expected, sort) = self.check_type(t, self.fsp, cx)?;
        // `imax u v` is zero just if `v` is, so the sort that is left decides.
        if theorem && !self.is_zero(Univ::from_raw(self.at(sort).a))? {
            fail!(self, "theorem type is not a proposition");
        }
        self.check_row(v, self.fsp, cx, expected)
    }
}
