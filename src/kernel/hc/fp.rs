//! A fast path that accepts a declaration without making values of it.
//!
//! The terms stay the export's expressions. A closure is an expression with
//! an environment for its loose bound variables, and a type is a closure:
//! the type of an application is the codomain of its function's type in the
//! environment of the arguments, which nothing evaluates. Types are compared
//! as closures, side by side, reducing only where they differ.
//!
//! The path can only accept. Wherever it cannot go on (a rule it lacks, a
//! comparison it cannot settle, a limit) it gives up and the hash-consed
//! checker decides the declaration from the start. So it must be sound, and
//! need not be complete.
//!
//! Environments are flat arrays in one store, a record per variable, and an
//! environment is the place of its innermost record. A record remembers the
//! place where its prefix was first made (`canon`), so that a closure names
//! the same environment wherever the expression's free variables are the
//! same ones: closures are then compared and looked up as plain words.

use super::super::{FLAG_PARTIAL, FLAG_RECURSOR, FLAG_UNSAFE};
use super::{Kernel, expr, imax, subst_univ};
use crate::arena::{
    expr::{ExprId, Node},
    interner::{BVAR_MASK_ALL_BITS, BVAR_MASK_OVERFLOW, UNIV_PARAM_BIT},
    level::{Levels, Univ},
    name::{Name, Params},
    packed::{as_app, as_bvar, as_const, as_lam, as_pi, as_sort},
};
use crate::hash::HashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// A closure: an expression's raw id, or an immediate, above an environment,
/// or the immediate's payload. Zero is no closure.
type C = u64;

/// Set in the upper half of an immediate.
const IMM: u32 = 1 << 31;
/// A local variable; the payload is its number.
const E_LOCAL: u32 = IMM;
/// A sort; the payload is its level, in the declaration's parameters.
const E_SORT: u32 = IMM | 1;
/// A constant without universe levels; the payload is its name.
const E_CONST: u32 = IMM | 2;

/// `HAS_LOCAL_BIT` of an expression's metadata.
const HAS_LOCAL: u32 = 1 << 29;

#[inline(always)]
fn mk(e: u32, v: u32) -> C {
    (e as u64) << 32 | v as u64
}

#[inline(always)]
fn ce(c: C) -> u32 {
    (c >> 32) as u32
}

#[inline(always)]
fn cv(c: C) -> u32 {
    c as u32
}

/// One variable of an environment.
#[derive(Clone, Copy)]
#[repr(C)]
struct Rec {
    /// What the variable stands for.
    clo: C,
    /// Where the environment up to this record was first made.
    canon: u32,
    /// The universe instance of the environment's expressions.
    lsub: u16,
    /// How many variables the environment has.
    depth: u16,
}

#[derive(Clone, Copy)]
struct Local {
    ty: C,
    /// What the variable is bound to (`let`, or a reduced application's
    /// argument once its function is checked), or zero.
    val: C,
}

/// Why the path gave up on a declaration.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(in crate::kernel) enum Bail {
    None = 0,
    Budget,
    Depth,
    InferLam,
    Proj,
    Node,
    NotPi,
    NotSort,
    Conv,
    Const,
    Scope,
    Level,
    Prop,
    Limit,
    Literal,
    Count,
}

/// Why a comparison was not settled.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Why {
    None = 0,
    Rigid,
    RigidArgs,
    Kinds,
    Sort,
    Local,
    Lit,
    Proj,
    Binder,
    Recursor,
    LitCtor,
    Count,
}

const N_STATS: usize = 96;
const S_C0: usize = 64;
const COUNTERS: [&str; 26] = [
    "conv", "conv.key", "conv.pattern", "conv.pattern-miss", "conv.yes", "conv.no", "conv.slow",
    "heads.same-const-args", "heads.unfold", "heads.binder", "heads.eta", "heads.other",
    "whnf.app", "whnf.beta", "whnf.var", "whnf.let", "whnf.delta", "whnf.iota", "whnf.proj",
    "infer.app", "infer.pi", "infer.let", "check.arg", "check.arg-same", "pattern.walk", "extend.copy",
];

/// Count an event of the path, when its statistics are wanted.
macro_rules! tally {
    ($name:literal) => {
        if TALLY {
            const AT: usize = {
                let mut i = 0;
                loop {
                    if const_str_eq(COUNTERS[i], $name) {
                        break i;
                    }
                    i += 1;
                }
            };
            LOCAL_COUNTS.with(|c| c[AT].set(c[AT].get() + 1));
        }
    };
}

const TALLY: bool = cfg!(feature = "profile");

thread_local! {
    static LOCAL_COUNTS: [std::cell::Cell<u64>; 26] = const { [const { std::cell::Cell::new(0) }; 26] };
}

const fn const_str_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
const S_ACCEPT: usize = 0;
const S_BAIL: usize = 1;
const S_FP_ACCEPT_CYCLES: usize = 2;
const S_FP_BAIL_CYCLES: usize = 3;
const S_HC_ACCEPT_CYCLES: usize = 4;
const S_HC_BAIL_CYCLES: usize = 5;
const S_DISAGREE: usize = 6;
const S_STEPS: usize = 7;
const S_BAIL0: usize = 16;
const S_WHY0: usize = 40;

static STATS: [AtomicU64; N_STATS] = [const { AtomicU64::new(0) }; N_STATS];

/// 0: off; 1: the path decides what it accepts; 2: both run on every
/// declaration and are compared.
pub(in crate::kernel) fn mode() -> u8 {
    static MODE: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("AITP_FP").as_deref() {
        Ok("1") | Ok("on") => 1,
        Ok("shadow") | Ok("2") => 2,
        _ => 0,
    })
}

/// Steps a declaration may take at first, and for each inference more.
fn budget0() -> u64 {
    static B: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *B.get_or_init(|| std::env::var("AITP_FP_B0").ok().and_then(|v| v.parse().ok()).unwrap_or(4096))
}

fn budget1() -> u64 {
    static B: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *B.get_or_init(|| std::env::var("AITP_FP_B1").ok().and_then(|v| v.parse().ok()).unwrap_or(64))
}

fn log() -> bool {
    static LOG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *LOG.get_or_init(|| std::env::var_os("AITP_FP_LOG").is_some())
}

#[inline(always)]
pub(in crate::kernel) fn clock() -> u64 {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::x86_64::_rdtsc()
    }
    #[cfg(not(target_arch = "x86_64"))]
    0
}

/// The path's counts, for the diagnostics.
pub(in crate::kernel) fn report() -> Option<String> {
    if mode() == 0 || std::env::var_os("AITP_FP_STATS").is_none() {
        return None;
    }
    let s = |i: usize| STATS[i].load(Relaxed);
    let mut out = format!(
        "fp accepted {} bailed {} | cycles: fp(accepted) {:.2}G fp(bailed) {:.2}G hc(of accepted) {:.2}G hc(of bailed) {:.2}G | disagreements {} | steps {}\n  bail:",
        s(S_ACCEPT),
        s(S_BAIL),
        s(S_FP_ACCEPT_CYCLES) as f64 / 1e9,
        s(S_FP_BAIL_CYCLES) as f64 / 1e9,
        s(S_HC_ACCEPT_CYCLES) as f64 / 1e9,
        s(S_HC_BAIL_CYCLES) as f64 / 1e9,
        s(S_DISAGREE),
        s(S_STEPS),
    );
    const BAILS: [&str; Bail::Count as usize] = [
        "none", "budget", "depth", "infer-lam", "proj", "node", "not-pi", "not-sort", "conv",
        "const", "scope", "level", "prop", "limit", "literal",
    ];
    for (i, name) in BAILS.iter().enumerate().skip(1) {
        let n = s(S_BAIL0 + i);
        if n != 0 {
            out.push_str(&format!(" {name}={n}"));
        }
    }
    const WHYS: [&str; Why::Count as usize] = [
        "none", "rigid", "rigid-args", "kinds", "sort", "local", "lit", "proj", "binder",
        "recursor", "lit-ctor",
    ];
    out.push_str("\n  conv:");
    for (i, name) in WHYS.iter().enumerate() {
        let n = s(S_WHY0 + i);
        if n != 0 {
            out.push_str(&format!(" {name}={n}"));
        }
    }
    if TALLY {
        out.push_str("\n  counts:");
        for (i, name) in COUNTERS.iter().enumerate() {
            out.push_str(&format!(" {name}={}", s(S_C0 + i)));
        }
    }
    Some(out)
}

#[inline(always)]
fn hash(k: u64) -> u64 {
    k.wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// Closures to words. A key whose environment is below the floor belongs to
/// an earlier declaration: its place is free.
struct Memo {
    keys: Vec<u64>,
    vals: Vec<u64>,
    shift: u32,
    live: usize,
}

impl Memo {
    const SMALL: u32 = 12;

    fn new(bits: u32) -> Self {
        Self { keys: vec![0; 1 << bits], vals: vec![0; 1 << bits], shift: 64 - bits, live: 0 }
    }

    #[inline(always)]
    fn get(&self, key: u64, floor: u32) -> u64 {
        let mask = self.keys.len() - 1;
        let mut i = (hash(key) >> self.shift) as usize;
        loop {
            let k = unsafe { *self.keys.get_unchecked(i) };
            if k == key {
                return unsafe { *self.vals.get_unchecked(i) };
            }
            if k == 0 || (k as u32) < floor {
                return 0;
            }
            i = (i + 1) & mask;
        }
    }

    fn put(&mut self, key: u64, val: u64, floor: u32) {
        if (self.live + 1) * 2 > self.keys.len() {
            self.grow(floor);
        }
        let mask = self.keys.len() - 1;
        let mut i = (hash(key) >> self.shift) as usize;
        loop {
            let k = self.keys[i];
            if k == key {
                self.vals[i] = val;
                return;
            }
            if k == 0 || (k as u32) < floor {
                self.keys[i] = key;
                self.vals[i] = val;
                self.live += 1;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self, floor: u32) {
        let bits = 64 - self.shift + 1;
        let mut next = Self::new(bits);
        for (i, &k) in self.keys.iter().enumerate() {
            if k != 0 && (k as u32) >= floor {
                next.put(k, self.vals[i], floor);
            }
        }
        *self = next;
    }

    /// Forget a declaration's entries.
    fn next(&mut self) {
        self.live = 0;
        if self.keys.len() > 1 << Self::SMALL {
            *self = Self::new(Self::SMALL);
        }
    }

    fn clear(&mut self) {
        *self = Self::new(Self::SMALL);
    }
}

/// Pairs of closures, forgotten when another pair takes their place.
struct Pairs {
    slots: Vec<[u64; 2]>,
    shift: u32,
}

impl Pairs {
    fn new(bits: u32) -> Self {
        Self { slots: vec![[0; 2]; 1 << bits], shift: 64 - bits }
    }

    #[inline(always)]
    fn at(&self, x: u64, y: u64) -> usize {
        ((hash(x) ^ hash(y.rotate_left(29))) >> self.shift) as usize
    }

    #[inline(always)]
    fn has(&self, x: u64, y: u64) -> bool {
        self.slots[self.at(x, y)] == [x, y]
    }

    #[inline(always)]
    fn put(&mut self, x: u64, y: u64) {
        let i = self.at(x, y);
        self.slots[i] = [x, y];
    }

    fn clear(&mut self) {
        self.slots.fill([0; 2]);
    }
}

/// Conditions of a pattern: variable `x` of the first environment against
/// variable `y` of the second; a variable against an expression in the other
/// environment; level lists or levels, each read in its own instance.
const P_VV: u32 = 0;
const P_VE: u32 = 1;
const P_EV: u32 = 2;
const P_LEVELS: u32 = 3;
const P_SORT: u32 = 4;

/// What makes two expressions the same term when each is read in its own
/// environment, without reducing either: conditions on the variables they
/// name. It depends on the two expressions alone, so it is kept from one
/// declaration to the next.
struct Patterns {
    /// `[first, second, start, length]`, the length `NO_PATTERN` for a pair
    /// that differs or is too large.
    index: Vec<[u32; 4]>,
    data: Vec<[u32; 3]>,
    shift: u32,
}

const NO_PATTERN: u32 = u32::MAX;
const PATTERN_FUEL: u32 = 96;
const PATTERN_MAX: usize = 24;
const PATTERN_DATA: usize = 1 << 18;

impl Patterns {
    fn new(bits: u32) -> Self {
        Self { index: vec![[0; 4]; 1 << bits], data: Vec::new(), shift: 64 - bits }
    }

    #[inline(always)]
    fn at(&self, a: u32, b: u32) -> usize {
        (hash((a as u64) << 32 | b as u64) >> self.shift) as usize
    }
}

/// The path's state: a declaration's environments, variables and memos.
pub(in crate::kernel) struct Fp {
    recs: Vec<Rec>,
    /// The place of `recs[0]`. Places are not reused by later declarations,
    /// so that what a memo keeps of an earlier one matches nothing.
    base: u32,
    locals: Vec<Local>,
    lbase: u32,
    /// Universe instances: a constant's parameters, their levels in the
    /// declaration's own, and the place of the empty environment under them.
    /// The first is the declaration's own.
    lsubs: Vec<(Params, Levels, u32)>,
    lsub_ids: HashMap<(u32, u32), u16>,
    infer: Memo,
    binders: Memo,
    yes: Pairs,
    no: Pairs,
    pats: Patterns,
    pat_buf: Vec<[u32; 3]>,
    /// The types of constants by `(expression, instance)`.
    ctypes: Vec<[u32; 4]>,
    stk: [Vec<C>; 2],
    spine: Vec<u32>,
    flips: Vec<(u32, C)>,
    scratch: Vec<C>,
    /// Instantiated level lists and levels by `(raw, instance)`.
    lev: Vec<[u32; 3]>,
    uni: Vec<[u32; 3]>,
    /// The declaration's number, in the keys of `lev` and `uni`.
    generation: u32,
    steps: u64,
    budget: u64,
    /// Inferences that no memo answered.
    nodes: u64,
    depth: u32,
    dead: bool,
    bail: Bail,
    why: Why,
    names: Option<(Name, Name)>,
}

const MAX_DEPTH: u32 = 200_000;
const MAX_RECS: usize = 1 << 23;
const LEV_BITS: u32 = 8;
const CTYPE_BITS: u32 = 9;

impl Default for Fp {
    fn default() -> Self {
        Self::new()
    }
}

impl Fp {
    pub(in crate::kernel) fn new() -> Self {
        Self {
            recs: Vec::new(),
            base: 1,
            locals: Vec::new(),
            lbase: 1,
            lsubs: Vec::new(),
            lsub_ids: HashMap::default(),
            infer: Memo::new(Memo::SMALL),
            binders: Memo::new(Memo::SMALL),
            yes: Pairs::new(12),
            no: Pairs::new(10),
            pats: Patterns::new(14),
            pat_buf: Vec::new(),
            ctypes: vec![[0; 4]; 1 << CTYPE_BITS],
            stk: [Vec::new(), Vec::new()],
            spine: Vec::new(),
            flips: Vec::new(),
            scratch: Vec::new(),
            lev: vec![[0; 3]; 1 << LEV_BITS],
            uni: vec![[0; 3]; 1 << LEV_BITS],
            generation: 0,
            steps: 0,
            budget: 0,
            nodes: 0,
            depth: 0,
            dead: false,
            bail: Bail::None,
            why: Why::None,
            names: None,
        }
    }

    #[cold]
    #[track_caller]
    fn stop(&mut self, why: Bail) {
        if !self.dead && log() {
            eprintln!("STOP {} at {}", why as u8, std::panic::Location::caller());
            if why == Bail::Scope && std::env::var_os("AITP_FP_BT").is_some() {
                eprintln!("{}", std::backtrace::Backtrace::force_capture());
            }
        }
        if !self.dead {
            self.dead = true;
            self.bail = why;
        }
    }

    #[inline(always)]
    fn why(&mut self, why: Why) {
        if self.why == Why::None {
            self.why = why;
        }
    }

    fn begin(&mut self, params: Params) {
        // Places and variables of the last declaration are never named again.
        self.base = self.base.wrapping_add(self.recs.len() as u32);
        self.lbase = self.lbase.wrapping_add(self.locals.len() as u32);
        self.generation = self.generation.wrapping_add(1);
        if self.base >= 1 << 30 || self.lbase >= 1 << 30 || self.generation >= 1 << 15 {
            self.base = 1;
            self.lbase = 1;
            self.generation = 1;
            self.infer.clear();
            self.binders.clear();
            self.yes.clear();
            self.no.clear();
            self.lev.fill([0; 3]);
            self.uni.fill([0; 3]);
            self.ctypes.fill([0; 4]);
        } else {
            self.infer.next();
            self.binders.next();
        }
        if self.recs.capacity() > 1 << 16 {
            self.recs = Vec::new();
        } else {
            self.recs.clear();
        }
        if self.locals.capacity() > 1 << 14 {
            self.locals = Vec::new();
        } else {
            self.locals.clear();
        }
        self.recs.push(Rec { clo: 0, canon: self.base, lsub: 0, depth: 0 });
        self.lsubs.clear();
        self.lsubs.push((params, Levels::EMPTY, self.base));
        if !self.lsub_ids.is_empty() {
            if self.lsub_ids.capacity() > 256 {
                self.lsub_ids = HashMap::default();
            } else {
                self.lsub_ids.clear();
            }
        }
        if self.pats.data.len() > PATTERN_DATA {
            self.pats.data.clear();
            self.pats.index.fill([0; 4]);
        }
        self.stk[0].clear();
        self.stk[1].clear();
        self.spine.clear();
        self.flips.clear();
        self.steps = 0;
        self.nodes = 0;
        self.budget = budget0();
        self.depth = 0;
        self.dead = false;
        self.bail = Bail::None;
        self.why = Why::None;
    }

    #[inline(always)]
    fn rec(&self, env: u32) -> Rec {
        self.recs[env.wrapping_sub(self.base) as usize]
    }

    #[inline(always)]
    fn lsub(&self, env: u32) -> u16 {
        self.rec(env).lsub
    }

    /// What variable `i` of `env` stands for, or zero out of scope.
    #[inline(always)]
    #[track_caller]
    fn slot(&mut self, env: u32, i: u64) -> C {
        let at = env.wrapping_sub(self.base) as usize;
        let r = self.recs[at];
        if i >= r.depth as u64 {
            self.stop(Bail::Scope);
            return 0;
        }
        self.recs[at - i as usize].clo
    }

    /// `env` with one more variable, standing for `c`.
    fn extend(&mut self, env: u32, c: C) -> u32 {
        let at = env.wrapping_sub(self.base) as usize;
        let r = self.recs[at];
        if r.depth == u16::MAX || self.recs.len() > MAX_RECS {
            self.stop(Bail::Limit);
            return env;
        }
        if at + 1 != self.recs.len() {
            tally!("extend.copy");
            let start = at - r.depth as usize;
            self.recs.extend_from_within(start..=at);
        }
        let pos = self.base + self.recs.len() as u32;
        self.recs.push(Rec { clo: c, canon: pos, lsub: r.lsub, depth: r.depth + 1 });
        pos
    }

    /// A new variable of type `ty`.
    fn local(&mut self, ty: C) -> C {
        let id = self.lbase + self.locals.len() as u32;
        self.locals.push(Local { ty, val: 0 });
        mk(E_LOCAL, id)
    }

    #[inline(always)]
    fn local_at(&self, id: u32) -> Local {
        self.locals[id.wrapping_sub(self.lbase) as usize]
    }

    /// The instance of `params` at `levels`, which are in the declaration's.
    fn instance(&mut self, params: Params, levels: Levels) -> u16 {
        if let Some(&id) = self.lsub_ids.get(&(params.raw(), levels.raw())) {
            return id;
        }
        let id = self.lsubs.len();
        if id >= u16::MAX as usize {
            self.stop(Bail::Limit);
            return 0;
        }
        let pos = self.base + self.recs.len() as u32;
        self.recs.push(Rec { clo: 0, canon: pos, lsub: id as u16, depth: 0 });
        self.lsubs.push((params, levels, pos));
        self.lsub_ids.insert((params.raw(), levels.raw()), id as u16);
        id as u16
    }
}

/// The head of a weak head normal form.
#[derive(Clone, Copy)]
enum K {
    Sort(Univ),
    Pi(ExprId, ExprId),
    Lam(ExprId, ExprId),
    /// A constant, its levels as written and the instance they are read in.
    Const(Name, Levels, u16),
    Local(u32),
    Lit(u64),
    Proj(u32, ExprId),
    Other,
}

impl Kernel {
    /// The closure of `e` in `env`: what a variable stands for, or `e` with
    /// the environment. Zero out of scope.
    #[inline(always)]
    fn f_clo(&mut self, e: ExprId, env: u32) -> C {
        if let Some(i) = as_bvar(self.arena.word(e)) {
            return self.hc.fp.slot(env, i);
        }
        mk(e.raw(), env)
    }

    /// The closure `c` with the environment of its free variables only, at
    /// the place where that one was first made: equal for closures of one
    /// expression whose environments agree on its free variables. It names
    /// the closure in the memos and is not itself a closure to read.
    #[inline]
    fn f_key(&mut self, c: C) -> C {
        let e = ce(c);
        if e & IMM != 0 {
            return c;
        }
        let m = self.arena.meta_of(expr(e));
        let fp = &mut self.hc.fp;
        if m & HAS_LOCAL != 0 {
            fp.stop(Bail::Node);
            return 0;
        }
        let at = cv(c).wrapping_sub(fp.base) as usize;
        let r = fp.recs[at];
        // The mask may name more variables than the expression has, past
        // the ones it can tell apart: none in scope is no free variable.
        let mask = m & BVAR_MASK_ALL_BITS;
        let k = mask.trailing_zeros();
        if k >= r.depth as u32 {
            let root = if m & UNIV_PARAM_BIT == 0 { fp.base } else { fp.lsubs[r.lsub as usize].2 };
            return mk(e, root);
        }
        mk(e, fp.recs[at - k as usize].canon)
    }

    /// Whether two closures are the same expression in environments that
    /// agree on its free variables.
    #[inline]
    fn f_same(&mut self, a: C, b: C) -> bool {
        a == b || (ce(a) == ce(b) && a != 0 && self.f_key(a) == self.f_key(b))
    }

    /// `u` read in the instance `lsub`.
    fn f_univ(&mut self, u: Univ, lsub: u16) -> Option<Univ> {
        if !u.has_param() {
            return Some(u);
        }
        let fp = &mut self.hc.fp;
        let key = [u.raw(), fp.generation << 16 | lsub as u32];
        let at = (hash((key[0] as u64) << 32 | key[1] as u64) >> (64 - LEV_BITS)) as usize;
        let hit = fp.uni[at];
        if hit[0] == key[0] && hit[1] == key[1] {
            return Some(Univ::from_raw(hit[2]));
        }
        let out = if lsub == 0 {
            if self.validate_level(u, 0).is_err() {
                self.hc.fp.stop(Bail::Level);
                return None;
            }
            u
        } else {
            let (params, levels, _) = fp.lsubs[lsub as usize];
            match subst_univ(u, params.as_slice(), levels.as_slice()) {
                Some(out) => out,
                None => {
                    fp.stop(Bail::Level);
                    return None;
                }
            }
        };
        self.hc.fp.uni[at] = [key[0], key[1], out.raw()];
        Some(out)
    }

    /// `us` read in the instance `lsub`.
    fn f_levels(&mut self, us: Levels, lsub: u16) -> Option<Levels> {
        if !us.has_param() {
            return Some(us);
        }
        let fp = &mut self.hc.fp;
        let key = [us.raw(), fp.generation << 16 | lsub as u32];
        let at = (hash((key[0] as u64) << 32 | key[1] as u64) >> (64 - LEV_BITS)) as usize;
        let hit = fp.lev[at];
        if hit[0] == key[0] && hit[1] == key[1] {
            return Some(Levels::from_raw(hit[2]));
        }
        let out = if lsub == 0 {
            for &u in us.as_slice() {
                if self.validate_level(u, 0).is_err() {
                    self.hc.fp.stop(Bail::Level);
                    return None;
                }
            }
            us
        } else {
            let (params, levels, _) = fp.lsubs[lsub as usize];
            let mut buf: Vec<Univ> = Vec::with_capacity(us.len());
            for &u in us.as_slice() {
                match subst_univ(u, params.as_slice(), levels.as_slice()) {
                    Some(out) => buf.push(out),
                    None => {
                        fp.stop(Bail::Level);
                        return None;
                    }
                }
            }
            Levels::from_univs(&buf)
        };
        self.hc.fp.lev[at] = [key[0], key[1], out.raw()];
        Some(out)
    }

    fn f_level_eq(&mut self, a: Univ, b: Univ) -> bool {
        if a == b {
            return true;
        }
        match self.level_eq(a, b) {
            Ok(r) => r,
            Err(_) => {
                self.hc.fp.stop(Bail::Level);
                false
            }
        }
    }

    fn f_same_levels(&mut self, a: Levels, la: u16, b: Levels, lb: u16) -> bool {
        let (Some(a), Some(b)) = (self.f_levels(a, la), self.f_levels(b, lb)) else {
            return false;
        };
        if a == b {
            return true;
        }
        let (x, y) = (a.as_slice(), b.as_slice());
        x.len() == y.len() && (0..x.len()).all(|i| self.f_level_eq(x[i], y[i]))
    }

    /// The closed `body` of a constant with `params`, at the levels `us`
    /// read in the instance `lsub`.
    fn f_instance(&mut self, body: ExprId, params: Params, us: Levels, lsub: u16) -> C {
        let root = if us.is_empty() {
            self.hc.fp.base
        } else {
            let Some(levels) = self.f_levels(us, lsub) else {
                return 0;
            };
            let fp = &mut self.hc.fp;
            let id = fp.instance(params, levels);
            fp.lsubs[id as usize].2
        };
        self.f_clo(body, root)
    }

    /// The type of the constant that the expression `e` is, read in the
    /// instance `lsub`.
    #[inline]
    fn f_const_type_at(&mut self, e: u32, n: Name, us: Levels, lsub: u16) -> C {
        let fp = &self.hc.fp;
        let tag = fp.generation << 16 | lsub as u32;
        let at = (hash((e as u64) << 32 | tag as u64) >> (64 - CTYPE_BITS)) as usize;
        let hit = fp.ctypes[at];
        if hit[0] == e && hit[1] == tag {
            return mk(hit[2], hit[3]);
        }
        let t = self.f_const_type(n, us, lsub);
        if t != 0 {
            self.hc.fp.ctypes[at] = [e, tag, ce(t), cv(t)];
        }
        t
    }

    fn f_const_type(&mut self, n: Name, us: Levels, lsub: u16) -> C {
        let Some(fc) = self.fast_const(n) else {
            self.hc.fp.stop(Bail::Const);
            return 0;
        };
        let (flags, params, ty) = (fc.flags, fc.params, fc.ty);
        let Some(ty) = ty else {
            self.hc.fp.stop(Bail::Const);
            return 0;
        };
        if flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 || params.len() != us.len() {
            self.hc.fp.stop(Bail::Const);
            return 0;
        }
        self.f_instance(ty, params, us, lsub)
    }

    /// The type of `e` in `env`, or zero.
    #[inline]
    fn f_infer_at(&mut self, e: ExprId, env: u32) -> C {
        let c = self.f_clo(e, env);
        if c == 0 {
            return 0;
        }
        self.f_infer(c)
    }

    /// The type of a closure whose environment is well typed, or zero.
    fn f_infer(&mut self, c: C) -> C {
        let e = ce(c);
        if e & IMM != 0 {
            return match e {
                E_LOCAL => self.hc.fp.local_at(cv(c)).ty,
                E_SORT => mk(E_SORT, Univ::succ(Univ::from_raw(cv(c))).raw()),
                E_CONST => self.f_const_type(Name::from_raw(cv(c)), Levels::EMPTY, 0),
                _ => 0,
            };
        }
        let id = expr(e);
        let w = self.arena.word(id);
        match w >> 62 {
            0 | 2 => self.f_infer_memo(c, w),
            1 => {
                self.hc.fp.stop(Bail::InferLam);
                0
            }
            _ => {
                let env = cv(c);
                if let Some(i) = as_bvar(w) {
                    let s = self.hc.fp.slot(env, i);
                    return if s == 0 { 0 } else { self.f_infer(s) };
                }
                if let Some(u) = as_sort(w) {
                    let lsub = self.hc.fp.lsub(env);
                    return match self.f_univ(u, lsub) {
                        Some(u) => mk(E_SORT, Univ::succ(u).raw()),
                        None => 0,
                    };
                }
                if let Some((n, us)) = as_const(w) {
                    let lsub = self.hc.fp.lsub(env);
                    return self.f_const_type_at(e, n, us, lsub);
                }
                match self.arena.get(id) {
                    Node::Let(..) => self.f_infer_memo(c, w),
                    Node::Const(n, us) => {
                        let lsub = self.hc.fp.lsub(env);
                        self.f_const_type(n, us, lsub)
                    }
                    Node::Nat(_) => self.f_literal_type(false),
                    Node::String(_) => self.f_literal_type(true),
                    Node::Proj(..) => {
                        self.hc.fp.stop(Bail::Proj);
                        0
                    }
                    _ => {
                        self.hc.fp.stop(Bail::Node);
                        0
                    }
                }
            }
        }
    }

    fn f_literal_type(&mut self, string: bool) -> C {
        let (nat, str_name) = *self.hc.fp.names.get_or_insert_with(|| {
            (Name::new(super::super::literal::NAT), Name::new(super::super::literal::STRING))
        });
        let ok = if string {
            self.has_string() && self.fast_const(str_name).is_some()
        } else {
            self.has_nat() && self.fast_const(nat).is_some()
        };
        if !ok {
            self.hc.fp.stop(Bail::Literal);
            return 0;
        }
        mk(E_CONST, if string { str_name.raw() } else { nat.raw() })
    }

    #[inline]
    fn f_infer_memo(&mut self, c: C, w: u64) -> C {
        let key = self.f_key(c);
        let fp = &mut self.hc.fp;
        if key == 0 {
            return 0;
        }
        let hit = fp.infer.get(key, fp.base);
        if hit != 0 {
            return hit;
        }
        if fp.dead {
            return 0;
        }
        if fp.depth >= MAX_DEPTH {
            fp.stop(Bail::Depth);
            return 0;
        }
        fp.depth += 1;
        fp.nodes += 1;
        fp.budget += budget1();
        let t = match w >> 62 {
            0 => {
                tally!("infer.app");
                self.f_infer_app(c)
            }
            2 => {
                tally!("infer.pi");
                self.f_infer_pi(c)
            }
            _ => {
                tally!("infer.let");
                self.f_infer_let(c)
            }
        };
        let fp = &mut self.hc.fp;
        fp.depth -= 1;
        if fp.dead {
            return 0;
        }
        if t != 0 {
            fp.infer.put(key, t, fp.base);
        }
        t
    }

    fn f_infer_pi(&mut self, c: C) -> C {
        let env = cv(c);
        let Some((d, b)) = self.arena.pi(expr(ce(c))) else {
            return 0;
        };
        let dc = self.f_clo(d, env);
        if dc == 0 {
            return 0;
        }
        let Some(s1) = self.f_sort_of(dc) else {
            return 0;
        };
        let env1 = self.f_open(c, dc);
        let t = self.f_infer_at(b, env1);
        if t == 0 {
            return 0;
        }
        let Some(s2) = self.f_sort(t) else {
            return 0;
        };
        mk(E_SORT, imax(s1, s2).raw())
    }

    fn f_infer_let(&mut self, c: C) -> C {
        let env = cv(c);
        let Node::Let(t, v, b) = self.arena.get(expr(ce(c))) else {
            return 0;
        };
        let tc = self.f_clo(t, env);
        if tc == 0 || self.f_sort_of(tc).is_none() {
            return 0;
        }
        let vc = self.f_clo(v, env);
        if vc == 0 || !self.f_check(vc, tc) {
            return 0;
        }
        let fp = &mut self.hc.fp;
        let x = fp.local(tc);
        fp.locals[cv(x).wrapping_sub(fp.lbase) as usize].val = vc;
        let env1 = fp.extend(env, x);
        self.f_infer_at(b, env1)
    }

    /// The environment of the body of the binder closure `c`, whose domain
    /// is `dc`: the same one whenever the same closure is opened.
    fn f_open(&mut self, c: C, dc: C) -> u32 {
        let key = self.f_key(c);
        let fp = &mut self.hc.fp;
        if key == 0 {
            return cv(c);
        }
        let hit = fp.binders.get(key, fp.base);
        if hit != 0 {
            return hit as u32;
        }
        let x = fp.local(dc);
        let env1 = fp.extend(cv(c), x);
        fp.binders.put(key, env1 as u64, fp.base);
        env1
    }

    /// The level of the sort that the type `tc` is in.
    fn f_sort_of(&mut self, tc: C) -> Option<Univ> {
        let t = self.f_infer(tc);
        if t == 0 {
            return None;
        }
        self.f_sort(t)
    }

    /// The level of the sort that `t` reduces to.
    fn f_sort(&mut self, t: C) -> Option<Univ> {
        let e = ce(t);
        if e == E_SORT {
            return Some(Univ::from_raw(cv(t)));
        }
        if e & IMM == 0
            && let Some(u) = as_sort(self.arena.word(expr(e)))
        {
            let lsub = self.hc.fp.lsub(cv(t));
            return self.f_univ(u, lsub);
        }
        let base = self.hc.fp.stk[0].len();
        let h = self.f_whnf(0, t, base, true);
        let fp = &mut self.hc.fp;
        let n = fp.stk[0].len() - base;
        fp.stk[0].truncate(base);
        if fp.dead {
            return None;
        }
        if n == 0
            && let Some(K::Sort(u)) = self.f_kind(h)
        {
            return Some(u);
        }
        self.hc.fp.stop(Bail::NotSort);
        None
    }

    /// The domain, body and environment of the function type `t` reduces to.
    fn f_pi(&mut self, t: C) -> Option<(ExprId, ExprId, u32)> {
        let e = ce(t);
        if e & IMM == 0
            && let Some((d, b)) = as_pi(self.arena.word(expr(e)))
        {
            return Some((d, b, cv(t)));
        }
        let base = self.hc.fp.stk[0].len();
        let h = self.f_whnf(0, t, base, true);
        let fp = &mut self.hc.fp;
        let n = fp.stk[0].len() - base;
        fp.stk[0].truncate(base);
        if fp.dead {
            return None;
        }
        let e = ce(h);
        if n == 0
            && e & IMM == 0
            && let Some((d, b)) = as_pi(self.arena.word(expr(e)))
        {
            return Some((d, b, cv(h)));
        }
        self.hc.fp.stop(Bail::NotPi);
        None
    }

    /// The type of the application closure `c`.
    fn f_infer_app(&mut self, c: C) -> C {
        let env = cv(c);
        let sp0 = self.hc.fp.spine.len();
        let mut h = expr(ce(c));
        let mut hw;
        loop {
            hw = self.arena.word(h);
            match as_app(hw) {
                Some((f, a)) => {
                    self.hc.fp.spine.push(a.raw());
                    h = f;
                }
                None => break,
            }
        }
        let n = self.hc.fp.spine.len() - sp0;
        let t = if hw >> 62 == 1 {
            self.f_infer_redex(h, env, sp0, n)
        } else {
            let t = if let Some((name, us)) = as_const(hw) {
                let lsub = self.hc.fp.lsub(env);
                self.f_const_type_at(h.raw(), name, us, lsub)
            } else {
                self.f_infer_at(h, env)
            };
            if t == 0 { 0 } else { self.f_apply(t, env, sp0, n, 0) }
        };
        self.hc.fp.spine.truncate(sp0);
        t
    }

    /// Argument `i` of the application whose arguments are on the spine
    /// stack from `sp0`, the last one first.
    #[inline(always)]
    fn f_arg(&self, sp0: usize, n: usize, i: usize) -> ExprId {
        expr(self.hc.fp.spine[sp0 + n - 1 - i])
    }

    /// `tenv` followed by a record for each of the arguments from `i` on:
    /// the place of the copy of `tenv`'s innermost record, or zero.
    fn f_block(&mut self, tenv: u32, env: u32, sp0: usize, n: usize, i: usize) -> u32 {
        let fp = &mut self.hc.fp;
        let at = tenv.wrapping_sub(fp.base) as usize;
        let r = fp.recs[at];
        if r.depth as usize + n >= u16::MAX as usize || fp.recs.len() > MAX_RECS {
            fp.stop(Bail::Limit);
            return 0;
        }
        if at + 1 != fp.recs.len() {
            let start = at - r.depth as usize;
            fp.recs.extend_from_within(start..=at);
        }
        let q = fp.base + fp.recs.len() as u32 - 1;
        // The records first, so that no argument's closure lands among them.
        for j in i..n {
            let pos = q + 1 + (j - i) as u32;
            fp.recs.push(Rec { clo: 0, canon: pos, lsub: r.lsub, depth: r.depth + 1 + (j - i) as u16 });
        }
        for j in i..n {
            let a = self.f_arg(sp0, n, j);
            let ac = self.f_clo(a, env);
            if ac == 0 {
                return 0;
            }
            let fp = &mut self.hc.fp;
            let pos = (q + 1 + (j - i) as u32).wrapping_sub(fp.base) as usize;
            fp.recs[pos].clo = ac;
        }
        q
    }

    /// The type of a function of type `t` applied to the arguments from `i`
    /// on, checking each against its domain.
    fn f_apply(&mut self, t: C, env: u32, sp0: usize, n: usize, mut i: usize) -> C {
        let mut cur = t;
        loop {
            // A function type, as written or once reduced, and the
            // arguments left as the variables after its environment.
            let Some((mut d, mut b, penv)) = self.f_pi(cur) else {
                return 0;
            };
            let q = self.f_block(penv, env, sp0, n, i);
            if q == 0 {
                return 0;
            }
            let i0 = i;
            loop {
                let senv = q + (i - i0) as u32;
                let dom = self.f_clo(d, senv);
                if dom == 0 {
                    return 0;
                }
                let ac = self.hc.fp.rec(senv + 1).clo;
                if !self.f_check(ac, dom) {
                    return 0;
                }
                i += 1;
                if i == n {
                    return self.f_clo(b, senv + 1);
                }
                match as_pi(self.arena.word(b)) {
                    Some((d2, b2)) => {
                        d = d2;
                        b = b2;
                    }
                    None => {
                        cur = self.f_clo(b, senv + 1);
                        if cur == 0 {
                            return 0;
                        }
                        break;
                    }
                }
            }
        }
    }

    /// The type of the function `h` in `env`, a lambda, applied to the `n`
    /// arguments on the spine stack.
    fn f_infer_redex(&mut self, mut h: ExprId, env: u32, sp0: usize, n: usize) -> C {
        let f0 = self.hc.fp.flips.len();
        let mut henv = env;
        let mut i = 0;
        // Each bound variable is opaque while the function is checked, as
        // for a function that is not applied.
        while i < n {
            let Some((d, b)) = self.arena.lam(h) else {
                break;
            };
            let dc = self.f_clo(d, henv);
            if dc == 0 || self.f_sort_of(dc).is_none() {
                self.hc.fp.flips.truncate(f0);
                return 0;
            }
            let fp = &mut self.hc.fp;
            let x = fp.local(dc);
            henv = fp.extend(henv, x);
            fp.flips.push((cv(x), dc));
            h = b;
            i += 1;
        }
        let t = self.f_infer_at(h, henv);
        if t == 0 {
            self.hc.fp.flips.truncate(f0);
            return 0;
        }
        // Then each stands for its argument, which the next one's domain
        // may name.
        for j in 0..i {
            let (x, dc) = self.hc.fp.flips[f0 + j];
            let a = self.f_arg(sp0, n, j);
            let ac = self.f_clo(a, env);
            if ac == 0 || !self.f_check(ac, dc) {
                self.hc.fp.flips.truncate(f0);
                return 0;
            }
            let fp = &mut self.hc.fp;
            fp.locals[x.wrapping_sub(fp.lbase) as usize].val = ac;
        }
        self.hc.fp.flips.truncate(f0);
        if i == n { t } else { self.f_apply(t, env, sp0, n, i) }
    }

    /// Whether the closure `ac` has the type `expected`.
    fn f_check(&mut self, ac: C, expected: C) -> bool {
        let e = ce(ac);
        if e & IMM == 0 && self.arena.word(expr(e)) >> 62 == 1 {
            return self.f_check_lam(ac, expected);
        }
        let t = self.f_infer(ac);
        if t == 0 {
            return false;
        }
        tally!("check.arg");
        if t == expected {
            tally!("check.arg-same");
            return true;
        }
        if self.f_conv(t, expected) {
            return true;
        }
        self.hc.fp.stop(Bail::Conv);
        false
    }

    /// Whether the lambda closure `lc` has the type `expected`.
    fn f_check_lam(&mut self, mut lc: C, mut expected: C) -> bool {
        loop {
            let lenv = cv(lc);
            let Some((ld, lb)) = self.arena.lam(expr(ce(lc))) else {
                return false;
            };
            let Some((pd, pb, penv)) = self.f_pi(expected) else {
                return false;
            };
            let dl = self.f_clo(ld, lenv);
            let dp = self.f_clo(pd, penv);
            if dl == 0 || dp == 0 {
                return false;
            }
            if !self.f_same(dl, dp) {
                if self.f_sort_of(dl).is_none() {
                    return false;
                }
                if !self.f_conv(dl, dp) {
                    self.hc.fp.stop(Bail::Conv);
                    return false;
                }
            }
            let env1 = self.f_open(lc, dl);
            let fp = &mut self.hc.fp;
            let x = fp.rec(env1).clo;
            // The body's environment is the lambda's own only if it was made
            // of this very one, in place.
            let penv1 = if penv == lenv && env1 == lenv + 1 { env1 } else { fp.extend(penv, x) };
            if fp.dead {
                return false;
            }
            let body = self.f_clo(lb, env1);
            let cod = self.f_clo(pb, penv1);
            if body == 0 || cod == 0 {
                return false;
            }
            if ce(body) & IMM == 0 && self.arena.word(expr(ce(body))) >> 62 == 1 {
                lc = body;
                expected = cod;
                continue;
            }
            let t = self.f_infer(body);
            if t == 0 {
                return false;
            }
            if self.f_conv(t, cod) {
                return true;
            }
            self.hc.fp.stop(Bail::Conv);
            return false;
        }
    }

    // -----------------------------------------------------------------------
    // Reduction

    /// Reduce `c`, applied to the arguments on stack `s` above `fb` (the
    /// first one on top), to weak head normal form: the head, its arguments
    /// left on the stack. Constants unfold only with `delta`.
    fn f_whnf(&mut self, s: usize, mut c: C, fb: usize, delta: bool) -> C {
        loop {
            let fp = &mut self.hc.fp;
            fp.steps += 1;
            if fp.steps > fp.budget {
                fp.stop(Bail::Budget);
            }
            if fp.dead || c == 0 {
                return c;
            }
            let e = ce(c);
            if e & IMM != 0 {
                if e == E_LOCAL {
                    let v = fp.local_at(cv(c)).val;
                    if v != 0 {
                        c = v;
                        continue;
                    }
                }
                return c;
            }
            let env = cv(c);
            let id = expr(e);
            let w = self.arena.word(id);
            match w >> 62 {
                0 => {
                    tally!("whnf.app");
                    let Some((f, a)) = as_app(w) else { unreachable!() };
                    let ac = self.f_clo(a, env);
                    if ac == 0 {
                        return c;
                    }
                    self.hc.fp.stk[s].push(ac);
                    c = mk(f.raw(), env);
                }
                1 => {
                    if fp.stk[s].len() == fb {
                        return c;
                    }
                    tally!("whnf.beta");
                    let Some((_, b)) = as_lam(w) else { unreachable!() };
                    let a = fp.stk[s].pop().unwrap();
                    let env1 = fp.extend(env, a);
                    c = mk(b.raw(), env1);
                }
                2 => return c,
                _ => {
                    if let Some(i) = as_bvar(w) {
                        tally!("whnf.var");
                        c = fp.slot(env, i);
                        continue;
                    }
                    if as_sort(w).is_some() {
                        return c;
                    }
                    let node = match as_const(w) {
                        Some((n, us)) => Node::Const(n, us),
                        None => self.arena.get(id),
                    };
                    match node {
                        Node::Const(n, us) => {
                            let next = self.f_step_const(s, n, us, env, fb, delta);
                            if next == 0 {
                                return c;
                            }
                            c = next;
                        }
                        Node::Let(_, v, b) => {
                            tally!("whnf.let");
                            let vc = self.f_clo(v, env);
                            if vc == 0 {
                                return c;
                            }
                            let env1 = self.hc.fp.extend(env, vc);
                            c = mk(b.raw(), env1);
                        }
                        Node::Proj(_, i, st) => {
                            let next = self.f_step_proj(s, st, i, env);
                            if next == 0 {
                                return c;
                            }
                            c = next;
                        }
                        _ => return c,
                    }
                }
            }
        }
    }

    /// What the constant `n` at `us`, the head of the frame, steps to, or
    /// zero.
    fn f_step_const(&mut self, s: usize, n: Name, us: Levels, env: u32, fb: usize, delta: bool) -> C {
        let Some(fc) = self.fast_const(n) else {
            return 0;
        };
        let (flags, params, value) = (fc.flags, fc.params, fc.value);
        if params.len() != us.len() {
            return 0;
        }
        if flags & FLAG_RECURSOR != 0 {
            return self.f_iota(s, n, us, params, env, fb);
        }
        if !delta || flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            return 0;
        }
        let Some(value) = value else {
            return 0;
        };
        tally!("whnf.delta");
        let lsub = self.hc.fp.lsub(env);
        self.f_instance(value, params, us, lsub)
    }

    /// Field `i` of the structure `st` in `env`, if that reduces to a
    /// constructor's application, or zero.
    fn f_step_proj(&mut self, s: usize, st: ExprId, i: u32, env: u32) -> C {
        let sc = self.f_clo(st, env);
        if sc == 0 {
            return 0;
        }
        let fp = &mut self.hc.fp;
        if fp.depth >= MAX_DEPTH {
            fp.stop(Bail::Depth);
            return 0;
        }
        fp.depth += 1;
        let sub = fp.stk[s].len();
        let h = self.f_whnf(s, sc, sub, true);
        let mut out = 0;
        if !self.hc.fp.dead
            && let Some(cn) = self.f_const_name(h)
            && let Some(ct) = self.h_ctor(cn)
        {
            let stk = &self.hc.fp.stk[s];
            let at = ct.params as usize + i as usize;
            if at < stk.len() - sub {
                tally!("whnf.proj");
                out = stk[stk.len() - 1 - at];
            }
        }
        let fp = &mut self.hc.fp;
        fp.stk[s].truncate(sub);
        fp.depth -= 1;
        out
    }

    /// The name of the constant that the head `h` is.
    fn f_const_name(&self, h: C) -> Option<Name> {
        let e = ce(h);
        if e == E_CONST {
            return Some(Name::from_raw(cv(h)));
        }
        if e & IMM != 0 {
            return None;
        }
        let w = self.arena.word(expr(e));
        if let Some((n, _)) = as_const(w) {
            return Some(n);
        }
        if w >> 62 != 3 {
            return None;
        }
        match self.arena.get(expr(e)) {
            Node::Const(n, _) => Some(n),
            _ => None,
        }
    }

    /// The recursor `n` at `us`, the head of the frame, applied to a major
    /// premise that reduces to a constructor's application: the rule's right
    /// hand side, the frame now its arguments. Zero if it does not apply.
    fn f_iota(&mut self, s: usize, n: Name, us: Levels, params: Params, env: u32, fb: usize) -> C {
        let recursors = self.recursors.clone();
        let Some(rec) = recursors.get(&n) else {
            return 0;
        };
        // Eliminations by the indices alone are left to the other checker.
        if rec.k_indices.is_some() || rec.rules.is_empty() {
            self.hc.fp.why(Why::Recursor);
            return 0;
        }
        let before = rec.num_params + rec.num_motives + rec.num_minors;
        let pos = before + rec.num_indices;
        let fp = &mut self.hc.fp;
        let top = fp.stk[s].len();
        if pos >= top - fb {
            return 0;
        }
        if fp.depth >= MAX_DEPTH {
            fp.stop(Bail::Depth);
            return 0;
        }
        fp.depth += 1;
        let major = fp.stk[s][top - 1 - pos];
        let h = self.f_whnf(s, major, top, true);
        self.hc.fp.depth -= 1;
        let rule = if self.hc.fp.dead {
            None
        } else {
            self.f_const_name(h).and_then(|cn| rec.rules.iter().find(|r| r.0 == cn))
        };
        let fp = &mut self.hc.fp;
        let Some(&(_, rhs, nfields)) = rule else {
            if !fp.dead {
                fp.why(if ce(h) & IMM == 0 && self.arena.word(expr(ce(h))) >> 62 == 3 {
                    Why::LitCtor
                } else {
                    Why::Recursor
                });
            }
            self.hc.fp.stk[s].truncate(top);
            return 0;
        };
        if fp.stk[s].len() - top != rec.constructor_params + nfields {
            fp.stk[s].truncate(top);
            return 0;
        }
        // The frame becomes: what followed the major premise, the fields,
        // and the parameters, motives and minor premises.
        let mut scratch = std::mem::take(&mut fp.scratch);
        scratch.clear();
        scratch.extend_from_slice(&fp.stk[s][top..top + nfields]);
        scratch.extend_from_slice(&fp.stk[s][top - before..top]);
        fp.stk[s].truncate(top - 1 - pos);
        fp.stk[s].extend_from_slice(&scratch);
        fp.scratch = scratch;
        tally!("whnf.iota");
        let lsub = fp.lsub(env);
        self.f_instance(rhs, params, us, lsub)
    }

    /// What kind of head `h` is.
    fn f_kind(&mut self, h: C) -> Option<K> {
        let e = ce(h);
        if e & IMM != 0 {
            return Some(match e {
                E_LOCAL => K::Local(cv(h)),
                E_SORT => K::Sort(Univ::from_raw(cv(h))),
                E_CONST => K::Const(Name::from_raw(cv(h)), Levels::EMPTY, 0),
                _ => K::Other,
            });
        }
        let id = expr(e);
        let w = self.arena.word(id);
        Some(match w >> 62 {
            0 => K::Other,
            1 => {
                let (d, b) = as_lam(w)?;
                K::Lam(d, b)
            }
            2 => {
                let (d, b) = as_pi(w)?;
                K::Pi(d, b)
            }
            _ => {
                let lsub = self.hc.fp.lsub(cv(h));
                if let Some((n, us)) = as_const(w) {
                    K::Const(n, us, lsub)
                } else if let Some(u) = as_sort(w) {
                    K::Sort(self.f_univ(u, lsub)?)
                } else {
                    match self.arena.get(id) {
                        Node::Const(n, us) => K::Const(n, us, lsub),
                        Node::Nat(_) | Node::String(_) => K::Lit(w),
                        Node::Proj(_, i, st) => K::Proj(i, st),
                        _ => K::Other,
                    }
                }
            }
        })
    }

    /// The height of the constant `n` if it unfolds.
    #[inline]
    fn f_height(&self, n: Name) -> Option<u32> {
        let fc = self.fast_const(n)?;
        if fc.value.is_none() || fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL | FLAG_RECURSOR) != 0 {
            return None;
        }
        Some(fc.height)
    }

    // -----------------------------------------------------------------------
    // Conversion

    /// Whether two closures of well-typed terms are definitionally equal.
    /// `false` is "not established".
    fn f_conv(&mut self, a: C, b: C) -> bool {
        if a == b {
            return true;
        }
        let fp = &mut self.hc.fp;
        if fp.dead || a == 0 || b == 0 {
            return false;
        }
        tally!("conv");
        if (ce(a) | ce(b)) & IMM == 0 {
            if ce(a) == ce(b) {
                if self.f_key(a) == self.f_key(b) {
                    tally!("conv.key");
                    return !self.hc.fp.dead;
                }
            } else if self.f_pattern(a, b) {
                tally!("conv.pattern");
                return true;
            } else {
                tally!("conv.pattern-miss");
            }
            if self.hc.fp.dead {
                return false;
            }
        }
        let (ka, kb) = (self.f_key(a), self.f_key(b));
        if ka == kb {
            return ka != 0;
        }
        let fp = &mut self.hc.fp;
        if ka == 0 || kb == 0 {
            return false;
        }
        let (x, y) = if ka < kb { (ka, kb) } else { (kb, ka) };
        if fp.yes.has(x, y) {
            tally!("conv.yes");
            return true;
        }
        if fp.no.has(x, y) {
            tally!("conv.no");
            return false;
        }
        tally!("conv.slow");
        fp.steps += 1;
        if fp.steps > fp.budget {
            fp.stop(Bail::Budget);
            return false;
        }
        if fp.depth >= MAX_DEPTH {
            fp.stop(Bail::Depth);
            return false;
        }
        fp.depth += 1;
        let (b0, b1) = (fp.stk[0].len(), fp.stk[1].len());
        let ha = self.f_whnf(0, a, b0, false);
        let hb = self.f_whnf(1, b, b1, false);
        let r = self.f_conv_heads(ha, hb, b0, b1);
        let fp = &mut self.hc.fp;
        fp.stk[0].truncate(b0);
        fp.stk[1].truncate(b1);
        fp.depth -= 1;
        if !fp.dead {
            if r {
                fp.yes.put(x, y);
            } else {
                fp.no.put(x, y);
            }
        }
        r
    }

    /// Whether the heads `ha` and `hb`, applied to the frames from `b0` and
    /// `b1` of the two stacks, are equal.
    fn f_conv_heads(&mut self, mut ha: C, mut hb: C, b0: usize, b1: usize) -> bool {
        loop {
            let fp = &mut self.hc.fp;
            fp.steps += 1;
            if fp.steps > fp.budget {
                fp.stop(Bail::Budget);
            }
            if fp.dead || ha == 0 || hb == 0 {
                return false;
            }
            let (na, nb) = (fp.stk[0].len() - b0, fp.stk[1].len() - b1);
            if ha == hb && na == nb && fp.stk[0][b0..] == fp.stk[1][b1..] {
                return true;
            }
            let (Some(ka), Some(kb)) = (self.f_kind(ha), self.f_kind(hb)) else {
                return false;
            };
            match (ka, kb) {
                (K::Lam(d1, x1), K::Lam(d2, x2)) => {
                    return self.f_conv_binder(d1, x1, cv(ha), d2, x2, cv(hb));
                }
                (K::Lam(d, x), _) => {
                    // Eta: the other side applied to the bound variable.
                    let Some(h) = self.f_eta(0, d, x, cv(ha), 1, b1, b0) else {
                        return false;
                    };
                    ha = h;
                }
                (_, K::Lam(d, x)) => {
                    let Some(h) = self.f_eta(1, d, x, cv(hb), 0, b0, b1) else {
                        return false;
                    };
                    hb = h;
                }
                (K::Sort(u), K::Sort(v)) => {
                    let r = na == 0 && nb == 0 && self.f_level_eq(u, v);
                    if !r {
                        self.hc.fp.why(Why::Sort);
                    }
                    return r;
                }
                (K::Pi(d1, x1), K::Pi(d2, x2)) => {
                    let r = na == 0
                        && nb == 0
                        && self.f_conv_binder(d1, x1, cv(ha), d2, x2, cv(hb));
                    if !r {
                        self.hc.fp.why(Why::Binder);
                    }
                    return r;
                }
                (K::Const(n1, us1, l1), K::Const(n2, us2, l2)) => {
                    let (h1, h2) = (self.f_height(n1), self.f_height(n2));
                    if n1 == n2 && na == nb && self.f_same_levels(us1, l1, us2, l2) {
                        if self.f_conv_args(b0, b1, na) {
                            tally!("heads.same-const-args");
                            return true;
                        }
                        if h1.is_none() {
                            self.hc.fp.why(Why::RigidArgs);
                            return false;
                        }
                    }
                    tally!("heads.unfold");
                    match (h1, h2) {
                        (None, None) => {
                            self.hc.fp.why(Why::Rigid);
                            return false;
                        }
                        (Some(_), None) => ha = self.f_unfold(0, n1, us1, l1, b0),
                        (None, Some(_)) => hb = self.f_unfold(1, n2, us2, l2, b1),
                        (Some(x), Some(y)) => {
                            if x >= y {
                                ha = self.f_unfold(0, n1, us1, l1, b0);
                            }
                            if y >= x {
                                hb = self.f_unfold(1, n2, us2, l2, b1);
                            }
                        }
                    }
                }
                (K::Const(n, us, l), _) => {
                    if self.f_height(n).is_none() {
                        self.hc.fp.why(Why::Kinds);
                        return false;
                    }
                    ha = self.f_unfold(0, n, us, l, b0);
                }
                (_, K::Const(n, us, l)) => {
                    if self.f_height(n).is_none() {
                        self.hc.fp.why(Why::Kinds);
                        return false;
                    }
                    hb = self.f_unfold(1, n, us, l, b1);
                }
                (K::Local(x), K::Local(y)) => {
                    let r = x == y && na == nb && self.f_conv_args(b0, b1, na);
                    if !r {
                        self.hc.fp.why(Why::Local);
                    }
                    return r;
                }
                (K::Lit(x), K::Lit(y)) => {
                    let r = x == y && na == 0 && nb == 0;
                    if !r {
                        self.hc.fp.why(Why::Lit);
                    }
                    return r;
                }
                (K::Proj(i, s1), K::Proj(j, s2)) => {
                    let r = i == j && na == nb && {
                        let (c1, c2) = (self.f_clo(s1, cv(ha)), self.f_clo(s2, cv(hb)));
                        c1 != 0 && c2 != 0 && self.f_conv(c1, c2) && self.f_conv_args(b0, b1, na)
                    };
                    if !r {
                        self.hc.fp.why(Why::Proj);
                    }
                    return r;
                }
                _ => {
                    self.hc.fp.why(Why::Kinds);
                    return false;
                }
            }
        }
    }

    /// Unfold the constant `n`, the head of the frame of stack `s` from
    /// `fb`, and reduce.
    fn f_unfold(&mut self, s: usize, n: Name, us: Levels, lsub: u16, fb: usize) -> C {
        let Some(fc) = self.fast_const(n) else {
            return 0;
        };
        let (params, Some(value)) = (fc.params, fc.value) else {
            return 0;
        };
        if params.len() != us.len() {
            return 0;
        }
        let v = self.f_instance(value, params, us, lsub);
        if v == 0 {
            return 0;
        }
        self.f_whnf(s, v, fb, false)
    }

    /// For a lambda that is the head of stack `sl`'s frame from `bl`, which
    /// is empty: apply the other side to a new variable and reduce the
    /// lambda's body with that variable.
    #[allow(clippy::too_many_arguments)]
    fn f_eta(
        &mut self,
        sl: usize,
        d: ExprId,
        body: ExprId,
        env: u32,
        so: usize,
        bo: usize,
        bl: usize,
    ) -> Option<C> {
        let dc = self.f_clo(d, env);
        if dc == 0 {
            return None;
        }
        let fp = &mut self.hc.fp;
        let x = fp.local(dc);
        let env1 = fp.extend(env, x);
        // The last argument is the lowest of the frame.
        fp.stk[so].insert(bo, x);
        let c = self.f_clo(body, env1);
        if c == 0 {
            return None;
        }
        Some(self.f_whnf(sl, c, bl, false))
    }

    /// Whether two binders with their bodies are equal, the bound variable
    /// the same new one in both.
    fn f_conv_binder(
        &mut self,
        d1: ExprId,
        x1: ExprId,
        env1: u32,
        d2: ExprId,
        x2: ExprId,
        env2: u32,
    ) -> bool {
        let (c1, c2) = (self.f_clo(d1, env1), self.f_clo(d2, env2));
        if c1 == 0 || c2 == 0 || !self.f_conv(c1, c2) {
            return false;
        }
        if self.hc.fp.dead {
            return false;
        }
        let fp = &mut self.hc.fp;
        let x = fp.local(c1);
        let e1 = fp.extend(env1, x);
        let e2 = if env1 == env2 { e1 } else { fp.extend(env2, x) };
        let (c1, c2) = (self.f_clo(x1, e1), self.f_clo(x2, e2));
        c1 != 0 && c2 != 0 && self.f_conv(c1, c2)
    }

    /// Whether the `n` arguments of the two frames are equal, one by one
    /// from the first.
    fn f_conv_args(&mut self, b0: usize, b1: usize, n: usize) -> bool {
        for i in (0..n).rev() {
            let fp = &self.hc.fp;
            let (x, y) = (fp.stk[0][b0 + i], fp.stk[1][b1 + i]);
            if x != y && !self.f_conv(x, y) {
                return false;
            }
        }
        true
    }

    // -----------------------------------------------------------------------
    // Patterns

    /// Whether the closures `a` and `b` of different expressions are the
    /// same term as written, each in its own environment.
    fn f_pattern(&mut self, a: C, b: C) -> bool {
        let (ea, eb) = (ce(a), ce(b));
        let fp = &mut self.hc.fp;
        let at = fp.pats.at(ea, eb);
        let hit = fp.pats.index[at];
        let (start, len) = if hit[0] == ea && hit[1] == eb {
            (hit[2], hit[3])
        } else {
            tally!("pattern.walk");
            let mut buf = std::mem::take(&mut fp.pat_buf);
            buf.clear();
            let mut fuel = PATTERN_FUEL;
            let ok = self.f_pattern_walk(expr(ea), expr(eb), 0, &mut buf, &mut fuel);
            let fp = &mut self.hc.fp;
            let start = fp.pats.data.len() as u32;
            let len = if ok {
                fp.pats.data.extend_from_slice(&buf);
                buf.len() as u32
            } else {
                NO_PATTERN
            };
            fp.pats.index[at] = [ea, eb, start, len];
            fp.pat_buf = buf;
            (start, len)
        };
        if len == NO_PATTERN {
            return false;
        }
        let (env1, env2) = (cv(a), cv(b));
        for k in start..start + len {
            let [kind, x, y] = self.hc.fp.pats.data[k as usize];
            let fp = &mut self.hc.fp;
            let ok = match kind {
                P_VV => {
                    let (p, q) = (fp.slot(env1, x as u64), fp.slot(env2, y as u64));
                    p == q || self.f_conv(p, q)
                }
                P_VE => {
                    let p = fp.slot(env1, x as u64);
                    self.f_conv(p, mk(y, env2))
                }
                P_EV => {
                    let q = fp.slot(env2, y as u64);
                    self.f_conv(mk(x, env1), q)
                }
                P_LEVELS => {
                    let (l1, l2) = (fp.lsub(env1), fp.lsub(env2));
                    self.f_same_levels(Levels::from_raw(x), l1, Levels::from_raw(y), l2)
                }
                _ => {
                    let (l1, l2) = (fp.lsub(env1), fp.lsub(env2));
                    match (self.f_univ(Univ::from_raw(x), l1), self.f_univ(Univ::from_raw(y), l2)) {
                        (Some(u), Some(v)) => self.f_level_eq(u, v),
                        _ => false,
                    }
                }
            };
            if !ok {
                return false;
            }
        }
        !self.hc.fp.dead
    }

    /// The conditions for `a` and `b`, `d` binders below their
    /// environments, to be the same term; `false` if they differ as
    /// written, or are too large to tell here.
    fn f_pattern_walk(
        &self,
        a: ExprId,
        b: ExprId,
        d: u64,
        out: &mut Vec<[u32; 3]>,
        fuel: &mut u32,
    ) -> bool {
        if *fuel == 0 || out.len() > PATTERN_MAX {
            return false;
        }
        *fuel -= 1;
        let push = |out: &mut Vec<[u32; 3]>, c: [u32; 3]| {
            if !out.contains(&c) {
                out.push(c);
            }
        };
        let (wa, wb) = (self.arena.word(a), self.arena.word(b));
        if a == b {
            let m = self.arena.meta_of(a);
            if m & (HAS_LOCAL | BVAR_MASK_OVERFLOW) != 0 {
                return false;
            }
            if m & UNIV_PARAM_BIT == 0 {
                // The same expression: the same term where its variables are.
                let mut mask = (m & BVAR_MASK_ALL_BITS) as u64 >> d.min(63);
                while mask != 0 {
                    let i = mask.trailing_zeros();
                    push(out, [P_VV, i, i]);
                    mask &= mask - 1;
                }
                return true;
            }
        }
        match (as_bvar(wa), as_bvar(wb)) {
            (Some(i), Some(j)) => {
                if i < d || j < d {
                    return i == j;
                }
                push(out, [P_VV, (i - d) as u32, (j - d) as u32]);
                true
            }
            (Some(i), None) => {
                if d != 0 || i > u32::MAX as u64 {
                    return false;
                }
                push(out, [P_VE, i as u32, b.raw()]);
                true
            }
            (None, Some(j)) => {
                if d != 0 || j > u32::MAX as u64 {
                    return false;
                }
                push(out, [P_EV, a.raw(), j as u32]);
                true
            }
            (None, None) => {
                if wa >> 62 != wb >> 62 {
                    return false;
                }
                match wa >> 62 {
                    0 => {
                        let (Some((f1, x1)), Some((f2, x2))) = (as_app(wa), as_app(wb)) else {
                            return false;
                        };
                        self.f_pattern_walk(f1, f2, d, out, fuel)
                            && self.f_pattern_walk(x1, x2, d, out, fuel)
                    }
                    1 => {
                        let (Some((d1, x1)), Some((d2, x2))) = (as_lam(wa), as_lam(wb)) else {
                            return false;
                        };
                        self.f_pattern_walk(d1, d2, d, out, fuel)
                            && self.f_pattern_walk(x1, x2, d + 1, out, fuel)
                    }
                    2 => {
                        let (Some((d1, x1)), Some((d2, x2))) = (as_pi(wa), as_pi(wb)) else {
                            return false;
                        };
                        self.f_pattern_walk(d1, d2, d, out, fuel)
                            && self.f_pattern_walk(x1, x2, d + 1, out, fuel)
                    }
                    _ => {
                        if let (Some((n1, us1)), Some((n2, us2))) = (as_const(wa), as_const(wb)) {
                            if n1 != n2 || us1.len() != us2.len() {
                                return false;
                            }
                            if us1 != us2 || us1.has_param() {
                                push(out, [P_LEVELS, us1.raw(), us2.raw()]);
                            }
                            true
                        } else if let (Some(u), Some(v)) = (as_sort(wa), as_sort(wb)) {
                            if u != v || u.has_param() {
                                push(out, [P_SORT, u.raw(), v.raw()]);
                            }
                            true
                        } else {
                            false
                        }
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Declarations

    /// Whether the path accepts the declaration.
    pub(in crate::kernel) fn fp_declaration(
        &mut self,
        params: Params,
        ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> bool {
        self.hc.fp.begin(params);
        let root = self.hc.fp.base;
        let tc = self.f_clo(ty, root);
        if tc == 0 {
            return false;
        }
        let Some(level) = self.f_sort_of(tc) else {
            return false;
        };
        if theorem && !level.is_zero() && !self.f_level_eq(level, Univ::ZERO) {
            self.hc.fp.stop(Bail::Prop);
            return false;
        }
        if let Some(value) = value {
            let vc = self.f_clo(value, root);
            if vc == 0 || !self.f_check(vc, tc) {
                return false;
            }
        }
        !self.hc.fp.dead
    }

    /// Count a declaration that the path ran on: whether it accepted, the
    /// cycles it took, and in shadow mode the other checker's cycles and
    /// verdict.
    pub(in crate::kernel) fn fp_record(
        &mut self,
        name: Name,
        accepted: bool,
        fp_cycles: u64,
        hc: Option<(u64, bool)>,
    ) {
        if TALLY {
            LOCAL_COUNTS.with(|c| {
                for (i, cell) in c.iter().enumerate() {
                    STATS[S_C0 + i].fetch_add(cell.replace(0), Relaxed);
                }
            });
        }
        let fp = &mut self.hc.fp;
        STATS[S_STEPS].fetch_add(fp.steps, Relaxed);
        if accepted {
            STATS[S_ACCEPT].fetch_add(1, Relaxed);
            STATS[S_FP_ACCEPT_CYCLES].fetch_add(fp_cycles, Relaxed);
        } else {
            STATS[S_BAIL].fetch_add(1, Relaxed);
            STATS[S_FP_BAIL_CYCLES].fetch_add(fp_cycles, Relaxed);
            let why = if fp.bail == Bail::None { Bail::Conv } else { fp.bail };
            STATS[S_BAIL0 + why as usize].fetch_add(1, Relaxed);
            if why == Bail::Conv {
                STATS[S_WHY0 + fp.why as usize].fetch_add(1, Relaxed);
            }
        }
        if let Some((hc_cycles, hc_accepted)) = hc {
            if log() {
                eprintln!(
                    "FP\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    if accepted { "ok" } else { "bail" },
                    fp.bail as u8,
                    fp.why as u8,
                    fp_cycles,
                    hc_cycles,
                    fp.steps,
                    fp.recs.len(),
                    fp.nodes,
                    name.as_str()
                );
            }
            let at = if accepted { S_HC_ACCEPT_CYCLES } else { S_HC_BAIL_CYCLES };
            STATS[at].fetch_add(hc_cycles, Relaxed);
            if accepted && !hc_accepted {
                STATS[S_DISAGREE].fetch_add(1, Relaxed);
                eprintln!("[aitp] fp accepted what hc rejected: {}", name.as_str());
            }
        }
    }
}
