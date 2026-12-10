//! A fast first attempt at checking a declaration, by normalization by
//! evaluation (as the fastest Arena checkers do): terms are evaluated into
//! values with closures, so that beta reduction and instantiation push onto
//! an environment instead of rebuilding terms.
//!
//! It only ever accepts. Whenever it cannot establish that a declaration is
//! well typed (an unsupported feature, a conversion it cannot show, a budget
//! exhausted, or a real error) it gives up (`Bail`), and the declaration is
//! checked by the substitution-based kernel, which decides it. So this
//! checker must be sound, but need not be complete.

use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Level, Levels, Univ},
        name::Name,
    },
    hash::HashMap,
};

/// Giving up: the declaration is left to the kernel.
#[derive(Debug)]
pub(super) struct Bail(u32);

type R<T> = Result<T, Bail>;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct VId(u32);

/// A closure: a term under one binder, with the environment for its other
/// loose bound variables and a universe substitution. A typed closure
/// stands for the type of its body (the codomain of a lambda's type).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Clo {
    env: u32,
    body: ExprId,
    sub: u32,
    typed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Head {
    /// A local by unique index (never reused within a declaration).
    Local(u32),
    Const(Name, Levels),
    Proj(Name, u32, VId),
}

/// Values are hash-consed (`Nbe::val_ids`), as are environments and
/// argument lists, so that equal values share their cached normal forms,
/// types and comparisons.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Val {
    Sort(Univ),
    Pi(VId, Clo),
    Lam(VId, Clo),
    /// A head applied to an argument list (`spines`) of a given length.
    Neu(Head, u32, u32),
    /// A natural number literal (`Nbe::nats`).
    Nat(u32),
    /// A `String` literal node.
    Str(ExprId),
    /// A term not evaluated yet, in an environment and substitution
    /// (`v_force`). Only arguments, binder domains and `let` values are
    /// delayed, and everything that inspects a value forces it first.
    Thunk(u32, u32, ExprId),
}

/// Universe substitution: parameters and the levels they stand for.
struct Sub {
    params: Vec<Name>,
    levels: Vec<Level>,
}

const HASH_ENVS: bool = true;

fn step_limit() -> u64 {
    static LIMIT: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("AITP_NBE_STEPS")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(1_000_000)
    })
}
const DEPTH_LIMIT: usize = 4_000;

#[derive(Default)]
pub(super) struct Nbe {
    /// Each value with what is known about it, together for locality.
    vals: Vec<Slot>,
    /// Argument lists, as hash-consed cells of the last argument and the
    /// list before it: list `i` is cell `i - 1`; 0 is the empty list.
    spines: Vec<(VId, u32)>,
    spine_ids: HashMap<(VId, u32), u32>,
    val_ids: HashMap<Val, VId>,
    /// Natural numbers, hash-consed: equal numbers have equal indices.
    nats: Vec<num_bigint::BigUint>,
    nat_ids: HashMap<num_bigint::BigUint, u32>,
    env_ids: HashMap<(VId, u32), u32>,
    /// Environments as linked lists: entry `i - 1` for environment `i`, with
    /// its value and the rest; 0 is the empty environment.
    envs: Vec<(VId, u32)>,
    /// Universe substitutions; 0 is the identity.
    subs: Vec<Sub>,
    sub_ids: HashMap<(Name, Levels), u32>,
    univ_cache: HashMap<(Univ, u32), Univ>,
    levels_cache: HashMap<(Levels, u32), Levels>,
    local_types: Vec<VId>,
    /// Values and types of closed terms, by term and substitution.
    closed_values: Lossy<(ExprId, u32), VId, 18>,
    closed_types: Lossy<(ExprId, u32), VId, 17>,
    /// Checked types of closed terms (the universe parameters are those of
    /// the declaration).
    checked_types: Lossy<ExprId, VId, 16>,
    /// Values and types of open terms, by term, environment and substitution
    /// (an environment is never rebuilt, so equal keys are the same scope).
    open_values: Lossy<(ExprId, u32, u32), VId, 18>,
    open_types: Lossy<(ExprId, u32, u32), VId, 18>,
    /// Checked types of open terms: these depend on the declaration's
    /// universe parameters.
    open_checked: Lossy<(ExprId, u32, u32), VId, 16>,
    conv_cache: Lossy<(VId, VId), bool, 18>,
    /// Whether a constant applied to a number of arguments is never a
    /// proof, by the shape of its type.
    not_proof: HashMap<(Name, u32), bool>,
    /// Which arguments of a constant are proofs, by the shape of its type.
    proof_args: HashMap<(Name, u32), std::rc::Rc<[bool]>>,
    steps: u64,
    depth: usize,
}

static BAIL_LINES: std::sync::Mutex<std::collections::BTreeMap<u32, u64>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// Where the NbE checker gave up, by source line (0: a conversion failed).
pub fn bail_lines() -> Vec<(u32, u64)> {
    let mut lines: Vec<_> = BAIL_LINES.lock().unwrap().iter().map(|(&l, &n)| (l, n)).collect();
    lines.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
    lines
}

static ACCEPTED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static BAILED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Declarations accepted by the NbE checker and left to the kernel.
pub fn statistics() -> (u64, u64) {
    use std::sync::atomic::Ordering::Relaxed;
    (ACCEPTED.load(Relaxed), BAILED.load(Relaxed))
}

/// Values a session may create before it starts over.
fn session_values() -> usize {
    static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("AITP_NBE_SESSION")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(300_000)
    })
}

const NONE: u32 = u32::MAX;

#[inline]
fn memo(id: u32) -> Option<VId> {
    (id != NONE).then_some(VId(id))
}

/// A value and its memoized forms (`NONE` when unknown).
struct Slot {
    val: Val,
    whnf: u32,
    force: u32,
    core: u32,
    ty: u32,
}

/// A fixed-size cache that forgets on collision: `2^BITS` slots, each
/// holding one key with its value, valid for the current epoch. A miss only
/// costs recomputation, so it suits caches and hash-consing tables whose
/// entries may be lost.
struct Lossy<K, V, const BITS: u32> {
    slots: Vec<(u32, Option<(K, V)>)>,
    epoch: u32,
}

impl<K, V, const BITS: u32> Default for Lossy<K, V, BITS> {
    fn default() -> Self {
        Self { slots: Vec::new(), epoch: 1 }
    }
}

impl<K: Copy + Eq + std::hash::Hash, V: Copy, const BITS: u32> Lossy<K, V, BITS> {
    #[inline]
    fn index(key: &K) -> usize {
        use std::hash::{BuildHasher, Hasher};
        let mut hasher = crate::hash::FxBuild::default().build_hasher();
        key.hash(&mut hasher);
        (hasher.finish().wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - BITS)) as usize
    }

    #[inline]
    fn get(&self, key: &K) -> Option<V> {
        let slot = self.slots.get(Self::index(key))?;
        match slot {
            (epoch, Some((k, v))) if *epoch == self.epoch && k == key => Some(*v),
            _ => None,
        }
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) {
        if self.slots.is_empty() {
            self.slots = vec![(0, None); 1 << BITS];
        }
        let index = Self::index(&key);
        self.slots[index] = (self.epoch, Some((key, value)));
    }

    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.iter_mut().for_each(|slot| *slot = (0, None));
            self.epoch = 1;
        }
    }
}

impl Nbe {
    /// Before each declaration. Facts about values hold across
    /// declarations (the environment only grows, and declarations are
    /// checked in order), except those checked against the declaration's
    /// universe parameters.
    fn start_declaration(&mut self) {
        if self.vals.len() > session_values() || self.subs.is_empty() {
            self.reset();
        }
        self.checked_types.clear();
        self.open_checked.clear();
        self.steps = 0;
        self.depth = 0;
    }

    fn reset(&mut self) {
        let mut fresh = Self {
            subs: vec![Sub {
                params: Vec::new(),
                levels: Vec::new(),
            }],
            ..Self::default()
        };
        // Keep the fixed-size tables' memory.
        macro_rules! keep {
            ($($table:ident),*) => {$(
                std::mem::swap(&mut fresh.$table, &mut self.$table);
                fresh.$table.clear();
            )*};
        }
        // Keep the large vectors' memory too.
        for (to, from) in [
            (&mut fresh.spines, &mut self.spines),
            (&mut fresh.envs, &mut self.envs),
        ] {
            std::mem::swap(to, from);
            to.clear();
        }
        std::mem::swap(&mut fresh.vals, &mut self.vals);
        fresh.vals.clear();
        fresh.not_proof = std::mem::take(&mut self.not_proof);
        fresh.proof_args = std::mem::take(&mut self.proof_args);
        keep!(closed_values, closed_types, checked_types, open_values,
            open_types, open_checked, conv_cache);
        *self = fresh;
    }
}

/// Whether the NbE checker is used (`AITP_NBE=0` turns it off).
pub(super) fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("AITP_NBE").map_or(true, |value| value != "0"))
}

impl Kernel {
    /// Try to show that a declaration is well typed: `true` if it is.
    pub(super) fn nbe_check(&mut self, ty: ExprId, value: Option<ExprId>, theorem: bool) -> bool {
        self.nbe.start_declaration();
        if std::env::var_os("AITP_NBE_DEBUG").is_some() {
            DEBUG_UNFOLDS.with(|d| *d.borrow_mut() = Some(Default::default()));
        }
        let t0 = std::time::Instant::now();
        let result = self.nbe_check_inner(ty, value, theorem);
        prof(if matches!(result, Ok(true)) { 0 } else { 1 }, t0.elapsed().as_nanos() as u64);
        if std::env::var_os("AITP_NBE_DEBUG").is_some() && !matches!(result, Ok(true)) {
            DEBUG_UNFOLDS.with(|d| {
                if let Some(map) = d.borrow_mut().as_mut() {
                    let mut v: Vec<_> = map.drain().collect();
                    v.sort_by_key(|x| std::cmp::Reverse(x.1));
                    eprintln!("UNFOLDS {:?}", &v[..v.len().min(12)]);
                }
            });
            let why = match result { Err(Bail(l)) => l, _ => 0 };
            eprintln!("BAIL line {} at {} after {:.3}s steps {}", self.line, why, t0.elapsed().as_secs_f64(), self.nbe.steps);
        }
        let accepted = matches!(result, Ok(true));
        if crate::diag::level() >= crate::diag::BASIC {
            let line = match result {
                Ok(_) => 0,
                Err(Bail(line)) => line,
            };
            if line != 0 || !accepted {
                *BAIL_LINES.lock().unwrap().entry(line).or_insert(0) += 1;
            }
        }
        let counter = if accepted { &ACCEPTED } else { &BAILED };
        counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        accepted
    }

    fn nbe_check_inner(&mut self, ty: ExprId, value: Option<ExprId>, theorem: bool) -> R<bool> {
        let sort = self.v_infer(ty, 0, 0, true)?;
        let level = self.v_ensure_sort(sort)?;
        if theorem && !self.level_eq(&level, &Level::Zero).map_err(|_| Bail(line!()))? {
            return Err(Bail(line!()));
        }
        if let Some(value) = value {
            let inferred = self.v_infer(value, 0, 0, true)?;
            let expected = self.v_eval(ty, 0, 0)?;
            return self.v_conv(inferred, expected);
        }
        Ok(true)
    }

    // ------------------------------------------------------------------
    // Values

    fn v_mk(&mut self, val: Val) -> VId {
        // Only atoms are shared: hash-consing every value costs more than
        // the sharing saves.
        let atom = match val {
            Val::Sort(_) | Val::Nat(_) | Val::Str(_) => true,
            Val::Neu(Head::Const(..) | Head::Local(_), _, 0) => true,
            _ => false,
        };
        if atom && let Some(&id) = self.nbe.val_ids.get(&val) {
            prof(11, 1);
            return id;
        }
        prof(2, 1);
        let id = VId(u32::try_from(self.nbe.vals.len()).expect("value limit"));
        if atom {
            self.nbe.val_ids.insert(val, id);
        }
        self.nbe.vals.push(Slot {
            val,
            whnf: NONE,
            force: NONE,
            core: NONE,
            ty: NONE,
        });
        id
    }

    #[inline]
    fn v_get(&self, id: VId) -> Val {
        self.nbe.vals[id.0 as usize].val
    }

    /// The arguments of a list, first to last.
    fn v_spine(&self, mut spine: u32, len: u32) -> Vec<VId> {
        let mut args = vec![VId(0); len as usize];
        for slot in args.iter_mut().rev() {
            let (last, rest) = self.nbe.spines[spine as usize - 1];
            *slot = last;
            spine = rest;
        }
        args
    }

    fn v_snoc(&mut self, spine: u32, arg: VId) -> u32 {
        if let Some(&id) = self.nbe.spine_ids.get(&(arg, spine)) {
            return id;
        }
        self.nbe.spines.push((arg, spine));
        let id = u32::try_from(self.nbe.spines.len()).expect("spine limit");
        self.nbe.spine_ids.insert((arg, spine), id);
        id
    }

    fn v_neu(&mut self, head: Head, args: &[VId]) -> VId {
        self.v_neu_extend(head, 0, 0, args)
    }

    fn v_neu_extend(&mut self, head: Head, mut spine: u32, len: u32, args: &[VId]) -> VId {
        for &arg in args {
            spine = self.v_snoc(spine, arg);
        }
        self.v_mk(Val::Neu(head, spine, len + args.len() as u32))
    }

    fn v_push(&mut self, env: u32, value: VId) -> u32 {
        if HASH_ENVS {
            if let Some(&id) = self.nbe.env_ids.get(&(value, env)) {
                return id;
            }
        }
        self.nbe.envs.push((value, env));
        let id = u32::try_from(self.nbe.envs.len()).expect("environment limit");
        if HASH_ENVS {
            self.nbe.env_ids.insert((value, env), id);
        }
        id
    }

    fn v_lookup(&self, mut env: u32, mut index: usize) -> R<VId> {
        loop {
            if env == 0 {
                return Err(Bail(line!()));
            }
            let (value, rest) = self.nbe.envs[env as usize - 1];
            if index == 0 {
                return Ok(value);
            }
            index -= 1;
            env = rest;
        }
    }

    fn v_fresh(&mut self, ty: VId) -> VId {
        let index = u32::try_from(self.nbe.local_types.len()).expect("local limit");
        self.nbe.local_types.push(ty);
        self.v_neu(Head::Local(index), &[])
    }

    fn v_step(&mut self) -> R<()> {
        self.nbe.steps += 1;
        if self.nbe.steps > step_limit() {
            return Err(Bail(line!()));
        }
        Ok(())
    }

    fn v_enter(&mut self) -> R<()> {
        self.nbe.depth += 1;
        if self.nbe.depth > DEPTH_LIMIT {
            self.nbe.depth -= 1;
            return Err(Bail(line!()));
        }
        Ok(())
    }

    fn v_leave(&mut self) {
        self.nbe.depth -= 1;
    }

    // ------------------------------------------------------------------
    // Universe substitutions

    /// The substitution of a constant's universe parameters by `levels`.
    fn v_sub_for(&mut self, name: Name, levels: Levels) -> R<u32> {
        if levels.is_empty() {
            return Ok(0);
        }
        if let Some(&id) = self.nbe.sub_ids.get(&(name, levels)) {
            return Ok(id);
        }
        let constant = self.visible_constant(&name).ok_or(Bail(line!()))?;
        if constant.params.len() != levels.len() {
            return Err(Bail(line!()));
        }
        let params = constant.params.clone();
        let id = u32::try_from(self.nbe.subs.len()).expect("substitution limit");
        self.nbe.subs.push(Sub {
            params,
            levels: levels.to_vec(),
        });
        self.nbe.sub_ids.insert((name, levels), id);
        Ok(id)
    }

    fn v_subst_univ(&mut self, univ: Univ, sub: u32) -> Univ {
        if sub == 0 {
            return univ;
        }
        if let Some(&result) = self.nbe.univ_cache.get(&(univ, sub)) {
            return result;
        }
        let entry = &self.nbe.subs[sub as usize];
        let result = Univ::from(univ.substitute(&|name| {
            entry
                .params
                .iter()
                .position(|param| param == name)
                .map_or_else(|| Level::Param(*name), |i| entry.levels[i].clone())
        }));
        self.nbe.univ_cache.insert((univ, sub), result);
        result
    }

    fn v_subst_levels(&mut self, levels: Levels, sub: u32) -> Levels {
        if sub == 0 || levels.is_empty() {
            return levels;
        }
        if let Some(&result) = self.nbe.levels_cache.get(&(levels, sub)) {
            return result;
        }
        let entry = &self.nbe.subs[sub as usize];
        let substituted: Vec<Level> = levels
            .iter()
            .map(|level| {
                level.substitute(&|name| {
                    entry
                        .params
                        .iter()
                        .position(|param| param == name)
                        .map_or_else(|| Level::Param(*name), |i| entry.levels[i].clone())
                })
            })
            .collect();
        let result = Levels::from(substituted);
        self.nbe.levels_cache.insert((levels, sub), result);
        result
    }

    // ------------------------------------------------------------------
    // Evaluation

    /// The value of a delayed term (any other value is itself).
    fn v_force(&mut self, value: VId) -> R<VId> {
        let Val::Thunk(env, sub, term) = self.v_get(value) else {
            return Ok(value);
        };
        if let Some(forced) = memo(self.nbe.vals[value.0 as usize].force) {
            return Ok(forced);
        }
        // A variable's value may itself be delayed.
        let mut forced = self.v_eval(term, env, sub)?;
        while let Val::Thunk(..) = self.v_get(forced) {
            forced = self.v_force(forced)?;
        }
        self.nbe.vals[value.0 as usize].force = forced.0;
        Ok(forced)
    }

    /// A term's value, evaluated only when needed.
    fn v_delay(&mut self, term: ExprId, env: u32, sub: u32) -> R<VId> {
        match self.arena.get(term) {
            Node::Bvar(index) => return self.v_lookup(env, *index),
            Node::Sort(_) | Node::Const(..) | Node::Nat(_) | Node::String(_) => {
                return self.v_eval(term, env, sub);
            }
            _ => {}
        }
        if self.arena.highest_bvar(term).is_none() {
            if let Some(value) = self.nbe.closed_values.get(&(term, sub)) {
                return Ok(value);
            }
            return Ok(self.v_mk(Val::Thunk(0, sub, term)));
        }
        Ok(self.v_mk(Val::Thunk(env, sub, term)))
    }

    fn v_eval(&mut self, term: ExprId, env: u32, sub: u32) -> R<VId> {
        let closed = self.arena.highest_bvar(term).is_none();
        if closed {
            if let Some(value) = self.nbe.closed_values.get(&(term, sub)) {
                return Ok(value);
            }
        } else if matches!(self.arena.get(term), Node::Bvar(_)) {
            return self.v_lookup_term(term, env);
        } else if let Some(value) = self.nbe.open_values.get(&(term, env, sub)) {
            return Ok(value);
        }
        self.v_enter()?;
        let result = self.v_eval_uncached(term, if closed { 0 } else { env }, sub);
        self.v_leave();
        let value = result?;
        if closed {
            self.nbe.closed_values.insert((term, sub), value);
        } else {
            self.nbe.open_values.insert((term, env, sub), value);
        }
        Ok(value)
    }

    fn v_lookup_term(&self, term: ExprId, env: u32) -> R<VId> {
        match self.arena.get(term) {
            Node::Bvar(index) => self.v_lookup(env, *index),
            _ => Err(Bail(line!())),
        }
    }

    fn v_eval_uncached(&mut self, term: ExprId, env: u32, sub: u32) -> R<VId> {
        prof(3, 1);
        self.v_step()?;
        match self.arena.get(term) {
            Node::Bvar(index) => self.v_lookup(env, *index),
            Node::Sort(univ) => {
                let univ = self.v_subst_univ(*univ, sub);
                Ok(self.v_mk(Val::Sort(univ)))
            }
            Node::Const(name, levels) => {
                let (name, levels) = (*name, *levels);
                let levels = self.v_subst_levels(levels, sub);
                Ok(self.v_neu(Head::Const(name, levels), &[]))
            }
            Node::App(..) => {
                let mut args = Vec::new();
                let mut head = term;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    args.push(arg);
                    head = fun;
                }
                let head = self.v_eval(head, env, sub)?;
                let mut values = Vec::with_capacity(args.len());
                for &arg in args.iter().rev() {
                    values.push(self.v_delay(arg, env, sub)?);
                }
                self.v_apply(head, &values)
            }
            Node::Lam(domain, body) => {
                let (domain, body) = (*domain, *body);
                let domain = self.v_delay(domain, env, sub)?;
                Ok(self.v_mk(Val::Lam(
                    domain,
                    Clo {
                        env,
                        body,
                        sub,
                        typed: false,
                    },
                )))
            }
            Node::Pi(domain, body) => {
                let (domain, body) = (*domain, *body);
                let domain = self.v_delay(domain, env, sub)?;
                Ok(self.v_mk(Val::Pi(
                    domain,
                    Clo {
                        env,
                        body,
                        sub,
                        typed: false,
                    },
                )))
            }
            Node::Let(_, value, body) => {
                let (value, body) = (*value, *body);
                let value = self.v_delay(value, env, sub)?;
                let env = self.v_push(env, value);
                self.v_eval(body, env, sub)
            }
            Node::Proj(name, index, value) => {
                let (name, index, value) = (*name, *index, *value);
                let value = self.v_delay(value, env, sub)?;
                Ok(self.v_neu(Head::Proj(name, index, value), &[]))
            }
            Node::Nat(n) => {
                let n = (**n).clone();
                Ok(self.v_nat(n))
            }
            Node::String(_) => Ok(self.v_mk(Val::Str(term))),
            Node::Local(_) | Node::ErasedProof => Err(Bail(line!())),
        }
    }

    /// Instantiate a closure with a value.
    fn v_inst(&mut self, clo: Clo, arg: VId) -> R<VId> {
        let env = self.v_push(clo.env, arg);
        if clo.typed {
            self.v_infer(clo.body, env, clo.sub, false)
        } else {
            self.v_eval(clo.body, env, clo.sub)
        }
    }

    fn v_apply(&mut self, mut fun: VId, args: &[VId]) -> R<VId> {
        for (index, &arg) in args.iter().enumerate() {
            fun = self.v_force(fun)?;
            match self.v_get(fun) {
                Val::Lam(_, clo) => fun = self.v_inst(clo, arg)?,
                Val::Neu(head, spine, len) => {
                    return Ok(self.v_neu_extend(head, spine, len, &args[index..]));
                }
                _ => return Err(Bail(line!())),
            }
        }
        Ok(fun)
    }

    // ------------------------------------------------------------------
    // Reduction

    /// Reduction without unfolding definitions (Lean's `whnf_core`).
    fn v_whnf_core(&mut self, value: VId) -> R<VId> {
        if let Some(result) = memo(self.nbe.vals[value.0 as usize].core) {
            return Ok(result);
        }
        self.v_enter()?;
        let result = self.v_whnf_core_uncached(value);
        self.v_leave();
        let result = result?;
        self.nbe.vals[value.0 as usize].core = result.0;
        Ok(result)
    }

    fn v_whnf_core_uncached(&mut self, value: VId) -> R<VId> {
        let mut value = value;
        loop {
            self.v_step()?;
            value = self.v_force(value)?;
            let Val::Neu(head, start, len) = self.v_get(value) else {
                return Ok(value);
            };
            let reduced = match head {
                Head::Proj(name, index, structure) => {
                    let structure = self.v_whnf(structure)?;
                    match self.v_field(name, index, structure)? {
                        Some(field) => {
                            let args = self.v_spine(start, len).to_vec();
                            Some(self.v_apply(field, &args)?)
                        }
                        None => None,
                    }
                }
                Head::Const(name, levels) => {
                    let args = self.v_spine(start, len).to_vec();
                    self.v_iota(name, levels, &args)?
                }
                Head::Local(_) => None,
            };
            match reduced {
                Some(next) => value = next,
                None => return Ok(value),
            }
        }
    }

    /// Field `index` of a structure value in constructor form.
    fn v_field(&mut self, name: Name, index: u32, structure: VId) -> R<Option<VId>> {
        let Some(info) = self.structures.get(&name) else {
            return Err(Bail(line!()));
        };
        let (ctor, params, fields) = (info.ctor, info.num_params, info.fields);
        if index as usize >= fields {
            return Err(Bail(line!()));
        }
        let structure = self.v_nat_ctor(structure)?;
        match self.v_get(structure) {
            Val::Neu(Head::Const(head, _), start, len)
                if head == ctor && len as usize == params + fields =>
            {
                Ok(Some(self.v_spine(start, len)[params + index as usize]))
            }
            Val::Nat(_) | Val::Str(_) => Err(Bail(line!())),
            _ => Ok(None),
        }
    }

    /// A `Nat` literal as `Nat.zero` or `Nat.succ` of a literal.
    fn v_nat(&mut self, n: num_bigint::BigUint) -> VId {
        let index = match self.nbe.nat_ids.get(&n) {
            Some(&index) => index,
            None => {
                let index = u32::try_from(self.nbe.nats.len()).expect("literal limit");
                self.nbe.nats.push(n.clone());
                self.nbe.nat_ids.insert(n, index);
                index
            }
        };
        self.v_mk(Val::Nat(index))
    }

    fn v_nat_const(&mut self, name: &str) -> VId {
        self.v_neu(Head::Const(Name::new(name), Levels::empty()), &[])
    }

    /// A `Nat` literal as `Nat.zero` or `Nat.succ` of a literal.
    fn v_nat_ctor(&mut self, value: VId) -> R<VId> {
        let Val::Nat(index) = self.v_get(value) else {
            return Ok(value);
        };
        if !self.has_nat() {
            return Err(Bail(line!()));
        }
        use num_traits::Zero;
        let n = &self.nbe.nats[index as usize];
        if n.is_zero() {
            Ok(self.v_nat_const(super::literal::NAT_ZERO))
        } else {
            let pred = n.clone() - 1u32;
            let pred = self.v_nat(pred);
            let succ = self.v_nat_const(super::literal::NAT_SUCC);
            self.v_apply(succ, &[pred])
        }
    }

    /// Recursor and quotient reduction on a constructor.
    fn v_iota(&mut self, name: Name, levels: Levels, args: &[VId]) -> R<Option<VId>> {
        prof(9, 1);
        if let Some(rec) = self.recursors.get(&name) {
            let np = rec.num_params;
            let before = np + rec.num_motives + rec.num_minors;
            let major_at = before + rec.num_indices;
            if args.len() <= major_at || rec.rules.is_empty() {
                return Ok(None);
            }
            let constructor_params = rec.constructor_params;
            let major = self.v_whnf(args[major_at])?;
            let major = if name.as_str() == super::literal::NAT_REC {
                self.v_nat_ctor(major)?
            } else {
                major
            };
            let direct = match self.v_get(major) {
                Val::Neu(Head::Const(ctor, _), start, len) => {
                    let rec = &self.recursors[&name];
                    rec.rules
                        .iter()
                        .find(|(n, _, arity)| {
                            *n == ctor && *arity + constructor_params == len as usize
                        })
                        .map(|&(_, rule, _)| (rule, start, len))
                }
                Val::Nat(_) | Val::Str(_) => return Err(Bail(line!())),
                _ => None,
            };
            let sub = self.v_sub_for(name, levels)?;
            let fields = match direct {
                Some((rule, start, len)) => {
                    let fields = self.v_spine(start, len)[constructor_params..].to_vec();
                    Some((rule, fields))
                }
                None => self.v_iota_without_constructor(name, levels, sub, args, major)?,
            };
            let Some((rule, fields)) = fields else {
                return Ok(None);
            };
            let rule = self.v_eval(rule, 0, sub)?;
            let mut arguments = args[..before].to_vec();
            arguments.extend_from_slice(&fields);
            let result = self.v_apply(rule, &arguments)?;
            return Ok(Some(self.v_apply(result, &args[major_at + 1..])?));
        }
        if self.quotients.contains(&name) {
            let (arity, function) = match name.as_str() {
                "s4:Quots4:lift" => (6, 3),
                "s4:Quots3:ind" => (5, 3),
                _ => return Ok(None),
            };
            if args.len() < arity {
                return Ok(None);
            }
            let major = self.v_whnf(args[arity - 1])?;
            if let Val::Neu(Head::Const(ctor, _), start, 3) = self.v_get(major)
                && ctor.as_str() == "s4:Quots2:mk"
                && self.quotients.contains(&ctor)
            {
                let value = self.v_spine(start, 3)[2];
                let result = self.v_apply(args[function], &[value])?;
                return Ok(Some(self.v_apply(result, &args[arity..])?));
            }
        }
        Ok(None)
    }

    /// The rule and fields for a major premise that is not a constructor
    /// application: K-like recursors (the indices match the constructor's)
    /// and structures (fields are projections), as `reduce_recursor` does.
    fn v_iota_without_constructor(
        &mut self,
        name: Name,
        levels: Levels,
        sub: u32,
        args: &[VId],
        major: VId,
    ) -> R<Option<(ExprId, Vec<VId>)>> {
        let rec = &self.recursors[&name];
        let (np, num_indices) = (rec.num_params, rec.num_indices);
        let before = np + rec.num_motives + rec.num_minors;
        if let Some(indices) = rec.k_indices.clone() {
            let [(_, rule, 0)] = rec.rules[..] else {
                return Ok(None);
            };
            // The constructor's indices mention the parameters as bound
            // variables, the last parameter innermost.
            let mut env = 0;
            for &param in &args[..np] {
                env = self.v_push(env, param);
            }
            for (index, &actual) in indices.into_iter().zip(&args[before..before + num_indices]) {
                let expected = self.v_eval(index, env, sub)?;
                if !self.v_conv(expected, actual)? {
                    return Ok(None);
                }
            }
            return Ok(Some((rule, Vec::new())));
        }
        let Some(structure) = rec.structure else {
            return Ok(None);
        };
        if rec.major_sort_check {
            return Err(Bail(line!()));
        }
        if let Some(sort) = rec.structure_sort.clone() {
            let params = rec.params.clone();
            let levels = levels.to_vec();
            let sort = sort.substitute(&|param| {
                params.iter().position(|p| p == param).map_or_else(
                    || Level::Param(*param),
                    |i| levels[i].clone(),
                )
            });
            if self.level_eq(&sort, &Level::Zero).map_err(|_| Bail(line!()))? {
                return Ok(None);
            }
        }
        let rec = &self.recursors[&name];
        let (_, rule, arity) = rec.rules[0];
        let fields = (0..arity)
            .map(|index| self.v_neu(Head::Proj(structure, index as u32, major), &[]))
            .collect();
        Ok(Some((rule, fields)))
    }

    /// Unfold the head definition of a value, if it has one.
    fn v_unfold(&mut self, value: VId) -> R<Option<VId>> {
        prof(8, 1);
        let Val::Neu(Head::Const(name, levels), start, len) = self.v_get(value) else {
            return Ok(None);
        };
        let Some(constant) = self.visible_constant(&name) else {
            return Err(Bail(line!()));
        };
        let Some(body) = constant.value else {
            return Ok(None);
        };
        if DEBUG_UNFOLDS.with(|d| d.borrow().is_some()) {
            DEBUG_UNFOLDS.with(|d| *d.borrow_mut().as_mut().unwrap().entry(name.as_str().to_string()).or_insert(0) += 1);
        }
        if constant.params.len() != levels.len() {
            return Err(Bail(line!()));
        }
        let sub = self.v_sub_for(name, levels)?;
        let body = self.v_eval(body, 0, sub)?;
        let args = self.v_spine(start, len).to_vec();
        Ok(Some(self.v_apply(body, &args)?))
    }

    /// The height of an unfoldable head, for lazy unfolding.
    fn v_height(&self, value: VId) -> Option<u64> {
        let Val::Neu(Head::Const(name, _), ..) = self.v_get(value) else {
            return None;
        };
        self.visible_constant(&name)?.value?;
        Some(self.heights.get(&name).copied().unwrap_or(0))
    }

    /// A native `Nat` operation on literals.
    fn v_native(&mut self, value: VId) -> R<Option<VId>> {
        let Val::Neu(Head::Const(name, levels), start, 2) = self.v_get(value) else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        let Some(op) = self.native_operation(&name) else {
            return Ok(None);
        };
        let [a, b] = self.v_spine(start, 2)[..] else {
            return Err(Bail(line!()));
        };
        let (Some(a), Some(b)) = (self.v_nat_literal(a)?, self.v_nat_literal(b)?) else {
            return Ok(None);
        };
        // The result node may be temporary: read it now, do not keep it.
        let result = self.compute_native(op, a, b).map_err(|_| Bail(line!()))?;
        match self.arena.get(result).clone() {
            Node::Nat(n) => Ok(Some(self.v_nat(*n))),
            Node::Const(name, levels) if levels.is_empty() => {
                Ok(Some(self.v_neu(Head::Const(name, levels), &[])))
            }
            _ => Err(Bail(line!())),
        }
    }

    /// The number a value reduces to, through `Nat.zero` and `Nat.succ`.
    fn v_nat_literal(&mut self, value: VId) -> R<Option<num_bigint::BigUint>> {
        let mut value = self.v_whnf(value)?;
        let mut succs = 0u32;
        loop {
            match self.v_get(value) {
                Val::Nat(index) => return Ok(Some(self.nbe.nats[index as usize].clone() + succs)),
                Val::Neu(Head::Const(name, _), _, 0) if name.as_str() == super::literal::NAT_ZERO => {
                    return Ok(Some(num_bigint::BigUint::from(succs)));
                }
                Val::Neu(Head::Const(name, _), start, 1)
                    if name.as_str() == super::literal::NAT_SUCC && succs < 1 << 16 =>
                {
                    succs += 1;
                    let inner = self.v_spine(start, 1)[0];
                    value = self.v_whnf(inner)?;
                }
                _ => return Ok(None),
            }
        }
    }

    fn v_whnf(&mut self, value: VId) -> R<VId> {
        if let Some(result) = memo(self.nbe.vals[value.0 as usize].whnf) {
            return Ok(result);
        }
        self.v_enter()?;
        let result = self.v_whnf_uncached(value);
        self.v_leave();
        let result = result?;
        self.nbe.vals[value.0 as usize].whnf = result.0;
        Ok(result)
    }

    fn v_whnf_uncached(&mut self, value: VId) -> R<VId> {
        prof(5, 1);
        let mut current = value;
        loop {
            self.v_step()?;
            current = self.v_whnf_core(current)?;
            if let Some(next) = self.v_native(current)? {
                current = next;
                continue;
            }
            match self.v_unfold(current)? {
                Some(next) => current = next,
                None => return Ok(current),
            }
        }
    }

    // ------------------------------------------------------------------
    // Types

    fn v_ensure_sort(&mut self, ty: VId) -> R<Level> {
        let ty = self.v_force(ty)?;
        let ty = match self.v_get(ty) {
            Val::Sort(_) => ty,
            _ => self.v_whnf(ty)?,
        };
        match self.v_get(ty) {
            Val::Sort(univ) => Ok((*univ).clone()),
            _ => Err(Bail(line!())),
        }
    }

    fn v_ensure_pi(&mut self, ty: VId) -> R<(VId, Clo)> {
        let ty = self.v_force(ty)?;
        let ty = match self.v_get(ty) {
            Val::Pi(..) => ty,
            _ => self.v_whnf(ty)?,
        };
        match self.v_get(ty) {
            Val::Pi(domain, clo) => Ok((domain, clo)),
            _ => Err(Bail(line!())),
        }
    }

    fn v_const_type(&mut self, name: Name, levels: Levels, check: bool) -> R<VId> {
        if self.unsafe_constants.contains(&name) || self.partial_constants.contains(&name) {
            return Err(Bail(line!()));
        }
        let constant = self.visible_constant(&name).ok_or(Bail(line!()))?;
        if constant.params.len() != levels.len() {
            return Err(Bail(line!()));
        }
        let ty = constant.ty;
        if check {
            for level in levels.iter() {
                self.validate_level(level, 0).map_err(|_| Bail(line!()))?;
            }
        }
        let sub = self.v_sub_for(name, levels)?;
        self.v_eval(ty, 0, sub)
    }

    /// The type of a literal, provided the environment has the canonical
    /// one (as `Kernel::literal_type` requires), built without new nodes.
    fn v_literal_type(&mut self, name: &str) -> R<VId> {
        let canonical = if name == super::literal::NAT {
            self.has_nat() && self.visible_constant(&Name::new(name)).is_some()
        } else {
            self.visible_constant(&Name::new(name)).is_some()
        };
        if !canonical {
            return Err(Bail(line!()));
        }
        Ok(self.v_nat_const(name))
    }

    /// The type of a well-typed value.
    fn v_type(&mut self, value: VId) -> R<VId> {
        if let Some(ty) = memo(self.nbe.vals[value.0 as usize].ty) {
            return Ok(ty);
        }
        self.v_enter()?;
        let result = self.v_type_uncached(value);
        self.v_leave();
        let ty = result?;
        self.nbe.vals[value.0 as usize].ty = ty.0;
        Ok(ty)
    }

    fn v_type_uncached(&mut self, value: VId) -> R<VId> {
        prof(7, 1);
        self.v_step()?;
        match self.v_get(value) {
            Val::Sort(univ) => {
                let univ = Univ::from(Level::Succ(Box::new((*univ).clone())));
                Ok(self.v_mk(Val::Sort(univ)))
            }
            Val::Nat(_) => self.v_literal_type(super::literal::NAT),
            Val::Str(_) => self.v_literal_type(super::literal::STRING),
            Val::Pi(domain, clo) => {
                let a = self.v_type(domain)?;
                let a = self.v_ensure_sort(a)?;
                let local = self.v_fresh(domain);
                let body = self.v_inst(clo, local)?;
                let b = self.v_type(body)?;
                let b = self.v_ensure_sort(b)?;
                let univ = Univ::from(Level::Imax(Box::new(a), Box::new(b)));
                Ok(self.v_mk(Val::Sort(univ)))
            }
            Val::Lam(domain, clo) => Ok(self.v_mk(Val::Pi(domain, Clo { typed: true, ..clo }))),
            Val::Thunk(env, sub, term) => self.v_infer(term, env, sub, false),
            Val::Neu(head, start, len) => {
                let mut ty = match head {
                    Head::Local(index) => self.nbe.local_types[index as usize],
                    Head::Const(name, levels) => self.v_const_type(name, levels, false)?,
                    Head::Proj(name, index, structure) => {
                        self.v_proj_type(name, index, structure)?
                    }
                };
                let args = self.v_spine(start, len).to_vec();
                for arg in args {
                    let (_, clo) = self.v_ensure_pi(ty)?;
                    ty = self.v_inst(clo, arg)?;
                }
                Ok(ty)
            }
        }
    }

    /// The type of projection `index` out of a structure value.
    fn v_proj_type(&mut self, name: Name, index: u32, structure: VId) -> R<VId> {
        let Some(info) = self.structures.get(&name) else {
            return Err(Bail(line!()));
        };
        let (ctor, params, fields) = (info.ctor, info.num_params, info.fields);
        if index as usize >= fields {
            return Err(Bail(line!()));
        }
        let ty = self.v_type(structure)?;
        let ty = self.v_whnf(ty)?;
        let Val::Neu(Head::Const(head, levels), start, len) = self.v_get(ty) else {
            return Err(Bail(line!()));
        };
        if head != name || len as usize != params {
            return Err(Bail(line!()));
        }
        let args = self.v_spine(start, len).to_vec();
        let mut ctor_ty = self.v_const_type(ctor, levels, false)?;
        for arg in args {
            let (_, clo) = self.v_ensure_pi(ctor_ty)?;
            ctor_ty = self.v_inst(clo, arg)?;
        }
        let is_prop = self.v_is_prop(ty)?;
        for field in 0..index {
            let (domain, clo) = self.v_ensure_pi(ctor_ty)?;
            // Out of a proposition, nothing may depend on a data field (left
            // to the kernel whenever there is one before).
            if is_prop && !self.v_is_prop(domain)? {
                return Err(Bail(line!()));
            }
            let projection = self.v_neu(Head::Proj(name, field, structure), &[]);
            ctor_ty = self.v_inst(clo, projection)?;
        }
        let (field_ty, _) = self.v_ensure_pi(ctor_ty)?;
        // Out of a proposition, only proofs may be projected.
        if is_prop && !self.v_is_prop(field_ty)? {
            return Err(Bail(line!()));
        }
        Ok(field_ty)
    }

    /// Whether a type is a proposition.
    fn v_is_prop(&mut self, ty: VId) -> R<bool> {
        if matches!(self.v_get(ty), Val::Sort(_) | Val::Nat(_) | Val::Str(_)) {
            return Ok(false);
        }
        let sort = self.v_type(ty)?;
        let sort = self.v_whnf(sort)?;
        match self.v_get(sort) {
            Val::Sort(univ) => {
                let level = (*univ).clone();
                self.level_eq(&level, &Level::Zero).map_err(|_| Bail(line!()))
            }
            _ => Ok(false),
        }
    }

    // ------------------------------------------------------------------
    // Type inference

    /// The type of `term` in `env` (whose values are well typed); `check`
    /// also checks it (arguments, binder domains, `let` values, universe
    /// parameters), as for terms of the declaration.
    fn v_infer(&mut self, term: ExprId, env: u32, sub: u32, check: bool) -> R<VId> {
        let closed = self.arena.highest_bvar(term).is_none();
        if closed {
            if let Some(ty) = self.nbe.checked_types.get(&term).filter(|_| sub == 0) {
                return Ok(ty);
            }
            if !check && let Some(ty) = self.nbe.closed_types.get(&(term, sub)) {
                return Ok(ty);
            }
        } else {
            if let Some(ty) = self.nbe.open_checked.get(&(term, env, sub)) {
                return Ok(ty);
            }
            if !check && let Some(ty) = self.nbe.open_types.get(&(term, env, sub)) {
                return Ok(ty);
            }
        }
        self.v_enter()?;
        let result = self.v_infer_uncached(term, if closed { 0 } else { env }, sub, check);
        self.v_leave();
        let ty = result?;
        if closed {
            if check && sub == 0 {
                self.nbe.checked_types.insert(term, ty);
            } else if !check {
                self.nbe.closed_types.insert((term, sub), ty);
            }
        } else if check {
            self.nbe.open_checked.insert((term, env, sub), ty);
        } else {
            self.nbe.open_types.insert((term, env, sub), ty);
        }
        Ok(ty)
    }

    fn v_infer_uncached(&mut self, term: ExprId, env: u32, sub: u32, check: bool) -> R<VId> {
        prof(4, 1);
        self.v_step()?;
        match self.arena.get(term).clone() {
            Node::Bvar(index) => {
                let value = self.v_lookup(env, index)?;
                self.v_type(value)
            }
            Node::Sort(univ) => {
                if check {
                    self.validate_level(&univ, 0).map_err(|_| Bail(line!()))?;
                }
                let univ = self.v_subst_univ(univ, sub);
                let univ = Univ::from(Level::Succ(Box::new((*univ).clone())));
                Ok(self.v_mk(Val::Sort(univ)))
            }
            Node::Const(name, levels) => {
                let levels = self.v_subst_levels(levels, sub);
                self.v_const_type(name, levels, check)
            }
            Node::App(..) => {
                let mut args = Vec::new();
                let mut head = term;
                while let Node::App(fun, arg) = *self.arena.get(head) {
                    args.push(arg);
                    head = fun;
                }
                let mut ty = self.v_infer(head, env, sub, check)?;
                for &arg in args.iter().rev() {
                    let (domain, clo) = self.v_ensure_pi(ty)?;
                    if check {
                        let actual = self.v_infer(arg, env, sub, true)?;
                        if !self.v_conv(actual, domain)? {
                            if std::env::var_os("AITP_NBE_DEBUG").is_some() {
                                let a = self.v_whnf(actual)?; let d = self.v_whnf(domain)?;
                                eprintln!("MISMATCH\n  actual {}\n  domain {}", self.v_show(a, 4), self.v_show(d, 4));
                            }
                            return Err(Bail(line!()));
                        }
                    }
                    let value = self.v_delay(arg, env, sub)?;
                    ty = self.v_inst(clo, value)?;
                }
                Ok(ty)
            }
            Node::Lam(domain, body) => {
                if check {
                    let sort = self.v_infer(domain, env, sub, true)?;
                    self.v_ensure_sort(sort)?;
                }
                let domain_value = self.v_delay(domain, env, sub)?;
                if check {
                    let local = self.v_fresh(domain_value);
                    let inner = self.v_push(env, local);
                    self.v_infer(body, inner, sub, true)?;
                }
                Ok(self.v_mk(Val::Pi(
                    domain_value,
                    Clo {
                        env,
                        body,
                        sub,
                        typed: true,
                    },
                )))
            }
            Node::Pi(domain, body) => {
                let a = self.v_infer(domain, env, sub, check)?;
                let a = self.v_ensure_sort(a)?;
                let domain_value = self.v_delay(domain, env, sub)?;
                let local = self.v_fresh(domain_value);
                let inner = self.v_push(env, local);
                let b = self.v_infer(body, inner, sub, check)?;
                let b = self.v_ensure_sort(b)?;
                let univ = Univ::from(Level::Imax(Box::new(a), Box::new(b)));
                Ok(self.v_mk(Val::Sort(univ)))
            }
            Node::Let(ty, value, body) => {
                if check {
                    let sort = self.v_infer(ty, env, sub, true)?;
                    self.v_ensure_sort(sort)?;
                    let expected = self.v_eval(ty, env, sub)?;
                    let actual = self.v_infer(value, env, sub, true)?;
                    if !self.v_conv(actual, expected)? {
                        return Err(Bail(line!()));
                    }
                }
                let value = self.v_delay(value, env, sub)?;
                let inner = self.v_push(env, value);
                self.v_infer(body, inner, sub, check)
            }
            Node::Proj(name, index, structure) => {
                if check {
                    self.v_infer(structure, env, sub, true)?;
                }
                let structure = self.v_delay(structure, env, sub)?;
                self.v_proj_type(name, index, structure)
            }
            Node::Nat(_) => self.v_literal_type(super::literal::NAT),
            Node::String(_) => self.v_literal_type(super::literal::STRING),
            Node::Local(_) | Node::ErasedProof => Err(Bail(line!())),
        }
    }

    // ------------------------------------------------------------------
    // Conversion

    fn v_conv(&mut self, a: VId, b: VId) -> R<bool> {
        prof(6, 1);
        if a == b || self.v_same(a, b, &mut 64) {
            return Ok(true);
        }
        if let Some(result) = self.nbe.conv_cache.get(&(a, b)) {
            return Ok(result);
        }
        self.v_enter()?;
        let result = self.v_conv_uncached(a, b);
        self.v_leave();
        let result = result?;
        self.nbe.conv_cache.insert((a, b), result);
        Ok(result)
    }

    fn v_conv_uncached(&mut self, a: VId, b: VId) -> R<bool> {
        let (a, b) = (self.v_force(a)?, self.v_force(b)?);
        if a == b {
            return Ok(true);
        }
        prof(10, 1);
        self.v_step()?;
        if let (Val::Sort(x), Val::Sort(y)) = (self.v_get(a), self.v_get(b)) {
            return self.v_level_eq(x, y);
        }
        let mut a = self.v_whnf_core(a)?;
        let mut b = self.v_whnf_core(b)?;
        if a == b {
            return Ok(true);
        }
        if let Some(result) = self.v_proof_irrelevance(a, b)? {
            return Ok(result);
        }
        loop {
            self.v_step()?;
            if let Some(result) = self.v_conv_structural(a, b)? {
                return Ok(result);
            }
            if let Some(next) = self.v_native(a)? {
                a = self.v_whnf_core(next)?;
                continue;
            }
            if let Some(next) = self.v_native(b)? {
                b = self.v_whnf_core(next)?;
                continue;
            }
            let (ha, hb) = (self.v_height(a), self.v_height(b));
            match (ha, hb) {
                (None, None) => return self.v_conv_stuck(a, b),
                (Some(x), Some(y)) if x == y => {
                    if self.v_same_head(a, b)? && self.v_args_eq(a, b)? {
                        return Ok(true);
                    }
                    a = self.v_unfold_core(a)?;
                    b = self.v_unfold_core(b)?;
                }
                (Some(x), Some(y)) if x > y => a = self.v_unfold_core(a)?,
                (Some(_), None) => a = self.v_unfold_core(a)?,
                _ => b = self.v_unfold_core(b)?,
            }
            if a == b {
                return Ok(true);
            }
        }
    }

    fn v_unfold_core(&mut self, value: VId) -> R<VId> {
        let unfolded = self.v_unfold(value)?.ok_or(Bail(line!()))?;
        self.v_whnf_core(unfolded)
    }

    fn v_level_eq(&mut self, a: Univ, b: Univ) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let (a, b) = ((*a).clone(), (*b).clone());
        self.level_eq(&a, &b).map_err(|_| Bail(line!()))
    }

    fn v_levels_eq(&mut self, a: Levels, b: Levels) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if a.len() != b.len() {
            return Ok(false);
        }
        for (x, y) in a.iter().zip(b.iter()) {
            if !self.level_eq(x, y).map_err(|_| Bail(line!()))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two neutral values have the same head (not comparing their
    /// arguments).
    fn v_same_head(&mut self, a: VId, b: VId) -> R<bool> {
        let (Val::Neu(x, _, n), Val::Neu(y, _, m)) = (self.v_get(a), self.v_get(b)) else {
            return Ok(false);
        };
        if n != m {
            return Ok(false);
        }
        match (x, y) {
            (Head::Local(i), Head::Local(j)) => Ok(i == j),
            (Head::Const(f, us), Head::Const(g, vs)) => Ok(f == g && self.v_levels_eq(us, vs)?),
            (Head::Proj(f, i, s), Head::Proj(g, j, t)) => {
                Ok(f == g && i == j && self.v_conv(s, t)?)
            }
            _ => Ok(false),
        }
    }

    fn v_args_eq(&mut self, a: VId, b: VId) -> R<bool> {
        let (Val::Neu(_, s, n), Val::Neu(_, t, m)) = (self.v_get(a), self.v_get(b)) else {
            return Ok(false);
        };
        if n != m {
            return Ok(false);
        }
        // Proofs are equal when their types are, which the arguments before
        // them (checked equal) determine: the heads are the same.
        let proofs = match self.v_get(a) {
            Val::Neu(Head::Const(name, _), _, len) => Some(self.proof_args(name, len)),
            _ => None,
        };
        let (xs, ys) = (self.v_spine(s, n), self.v_spine(t, m));
        for (i, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            if proofs.as_ref().is_some_and(|mask| mask[i]) {
                continue;
            }
            if !self.v_conv(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Bounded structural equality, without reduction: `false` when unknown.
    fn v_same(&self, a: VId, b: VId, fuel: &mut u32) -> bool {
        if a == b {
            return true;
        }
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        match (self.v_get(a), self.v_get(b)) {
            (Val::Sort(x), Val::Sort(y)) => x == y,
            (Val::Nat(x), Val::Nat(y)) => x == y,
            (Val::Str(x), Val::Str(y)) => x == y,
            (Val::Thunk(e, s, t), Val::Thunk(f, u, v)) => e == f && s == u && t == v,
            (Val::Pi(d, c), Val::Pi(e, k)) | (Val::Lam(d, c), Val::Lam(e, k)) => {
                c == k && self.v_same(d, e, fuel)
            }
            (Val::Neu(h, mut s, n), Val::Neu(g, mut t, m)) => {
                let heads = match (h, g) {
                    (Head::Local(i), Head::Local(j)) => i == j,
                    (Head::Const(f, us), Head::Const(g, vs)) => f == g && us == vs,
                    (Head::Proj(f, i, x), Head::Proj(g, j, y)) => {
                        f == g && i == j && self.v_same(x, y, fuel)
                    }
                    _ => false,
                };
                if n != m || !heads {
                    return false;
                }
                while s != t {
                    let (x, rest) = self.nbe.spines[s as usize - 1];
                    let (y, other) = self.nbe.spines[t as usize - 1];
                    if !self.v_same(x, y, fuel) {
                        return false;
                    }
                    (s, t) = (rest, other);
                }
                true
            }
            _ => false,
        }
    }

    /// The type of a constant's value after some arguments, syntactically.
    fn strip_pis(&self, mut ty: ExprId, count: usize) -> Option<ExprId> {
        for _ in 0..count {
            match *self.arena.get(ty) {
                Node::Pi(_, body) => ty = body,
                _ => return None,
            }
        }
        Some(ty)
    }

    /// Whether `name` applied to `count` arguments is a type of a sort
    /// that is never `Prop`.
    fn family_not_prop(&self, name: Name, count: usize) -> bool {
        fn positive(level: &Level) -> bool {
            match level {
                Level::Succ(_) => true,
                Level::Max(a, b) => positive(a) || positive(b),
                Level::Imax(_, b) => positive(b),
                _ => false,
            }
        }
        let Some(constant) = self.visible_constant(&name) else {
            return false;
        };
        self.strip_pis(constant.ty, count).is_some_and(|ty| {
            matches!(self.arena.get(ty), Node::Sort(level) if positive(level))
        })
    }

    /// Whether a value is never a proof, by the shape of its type.
    fn v_not_proof(&mut self, value: VId) -> bool {
        match self.v_get(value) {
            Val::Sort(_) | Val::Pi(..) | Val::Nat(_) | Val::Str(_) | Val::Lam(..) => {
                // A lambda may be a proof of a universally quantified
                // proposition.
                !matches!(self.v_get(value), Val::Lam(..))
            }
            Val::Neu(Head::Const(name, _), _, len) => {
                if let Some(&known) = self.nbe.not_proof.get(&(name, len)) {
                    return known;
                }
                let known = self.visible_constant(&name).is_some_and(|constant| {
                    self.strip_pis(constant.ty, len as usize).is_some_and(|ty| {
                        if matches!(self.arena.get(ty), Node::Sort(_)) {
                            return true;
                        }
                        let (head, count) = self.arena.application_shape(ty);
                        matches!(self.arena.get(head), Node::Const(family, _)
                            if self.family_not_prop(*family, count))
                    })
                });
                self.nbe.not_proof.insert((name, len), known);
                known
            }
            Val::Neu(Head::Local(index), _, 0) => {
                let ty = self.nbe.local_types[index as usize];
                match self.v_get(ty) {
                    Val::Sort(_) => true,
                    Val::Neu(Head::Const(family, _), _, count) => {
                        self.family_not_prop(family, count as usize)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Which of the first `count` arguments of `name` are proofs: those
    /// whose declared type is a proposition, by its shape.
    fn proof_args(&mut self, name: Name, count: u32) -> std::rc::Rc<[bool]> {
        if let Some(mask) = self.nbe.proof_args.get(&(name, count)) {
            return mask.clone();
        }
        let mut mask = vec![false; count as usize];
        if let Some(constant) = self.visible_constant(&name) {
            let mut ty = constant.ty;
            for slot in &mut mask {
                let Node::Pi(domain, body) = *self.arena.get(ty) else {
                    break;
                };
                *slot = self.is_prop_shape(domain);
                ty = body;
            }
        }
        let mask: std::rc::Rc<[bool]> = mask.into();
        self.nbe.proof_args.insert((name, count), mask.clone());
        mask
    }

    /// Whether a type is a proposition by its shape: a telescope ending in
    /// a constant family whose type ends in `Prop`.
    fn is_prop_shape(&self, mut ty: ExprId) -> bool {
        while let Node::Pi(_, body) = *self.arena.get(ty) {
            ty = body;
        }
        let (head, count) = self.arena.application_shape(ty);
        let Node::Const(family, _) = *self.arena.get(head) else {
            return false;
        };
        self.visible_constant(&family).is_some_and(|constant| {
            self.strip_pis(constant.ty, count)
                .is_some_and(|ty| matches!(self.arena.get(ty), Node::Sort(level) if **level == Level::Zero))
        })
    }

    /// Comparisons decided by the shapes of the values in weak head normal
    /// form (without unfolding): `Some` if decided.
    fn v_conv_structural(&mut self, a: VId, b: VId) -> R<Option<bool>> {
        match (self.v_get(a), self.v_get(b)) {
            (Val::Sort(x), Val::Sort(y)) => Ok(Some(self.v_level_eq(x, y)?)),
            (Val::Pi(da, ca), Val::Pi(db, cb)) | (Val::Lam(da, ca), Val::Lam(db, cb)) => {
                if !self.v_conv(da, db)? {
                    return Ok(Some(false));
                }
                let local = self.v_fresh(da);
                let (x, y) = (self.v_inst(ca, local)?, self.v_inst(cb, local)?);
                Ok(Some(self.v_conv(x, y)?))
            }
            (Val::Lam(domain, clo), _) => {
                let local = self.v_fresh(domain);
                let x = self.v_inst(clo, local)?;
                let y = self.v_apply(b, &[local])?;
                Ok(Some(self.v_conv(x, y)?))
            }
            (_, Val::Lam(domain, clo)) => {
                let local = self.v_fresh(domain);
                let x = self.v_apply(a, &[local])?;
                let y = self.v_inst(clo, local)?;
                Ok(Some(self.v_conv(x, y)?))
            }
            (Val::Nat(x), Val::Nat(y)) => Ok(Some(x == y)),
            (Val::Str(x), Val::Str(y)) => Ok(Some(x == y)),
            (Val::Neu(..), Val::Neu(..)) => {
                if self.v_same_head(a, b)? && self.v_args_eq(a, b)? {
                    return Ok(Some(true));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Neither side unfolds: literals against constructors, structure eta.
    fn v_conv_stuck(&mut self, a: VId, b: VId) -> R<bool> {
        let is_lit = |kernel: &Self, v: VId| {
            matches!(kernel.v_get(v), Val::Nat(_))
        };
        if is_lit(self, a) && !is_lit(self, b) {
            let a = self.v_nat_ctor(a)?;
            return self.v_conv(a, b);
        }
        if is_lit(self, b) && !is_lit(self, a) {
            let b = self.v_nat_ctor(b)?;
            return self.v_conv(a, b);
        }
        Ok(self.v_struct_eta(a, b)? || self.v_struct_eta(b, a)?)
    }

    /// Structure eta: `a` a constructor application of a structure, each of
    /// whose fields equals the projection of `b`.
    fn v_struct_eta(&mut self, a: VId, b: VId) -> R<bool> {
        let Val::Neu(Head::Const(ctor, _), start, len) = self.v_get(a) else {
            return Ok(false);
        };
        let Some((name, params, fields)) = self.structures.iter().find_map(|(name, info)| {
            (info.ctor == ctor && info.eta).then_some((*name, info.num_params, info.fields))
        }) else {
            return Ok(false);
        };
        if len as usize != params + fields {
            return Ok(false);
        }
        // Both sides must have the same type for eta to apply.
        let (ta, tb) = (self.v_type(a)?, self.v_type(b)?);
        if !self.v_conv(ta, tb)? {
            return Ok(false);
        }
        for field in 0..fields {
            let x = self.v_spine(start, len)[params + field];
            let y = self.v_neu(Head::Proj(name, field as u32, b), &[]);
            if !self.v_conv(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Proofs of the same proposition are equal: `Some` if `a` is a proof.
    fn v_proof_irrelevance(&mut self, a: VId, b: VId) -> R<Option<bool>> {
        if self.v_not_proof(a) || self.v_not_proof(b) {
            return Ok(None);
        }
        let ta = self.v_type(a)?;
        if !self.v_is_prop(ta)? {
            return Ok(None);
        }
        let tb = self.v_type(b)?;
        Ok(Some(self.v_conv(ta, tb)?))
    }
}

thread_local! {
    pub static PROF: std::cell::RefCell<[u64; 12]> = const { std::cell::RefCell::new([0; 12]) };
}
#[inline]
fn prof(i: usize, n: u64) {
    PROF.with(|p| p.borrow_mut()[i] += n);
}
pub fn print_prof() {
    PROF.with(|p| eprintln!("NBEPROF accept_ns/bail_ns/vals/eval/infer/whnf/conv/type/unfold/iota/conv_uncached/mk_hit {:?}", p.borrow()));
}

impl Kernel {
    fn v_show(&mut self, v: VId, depth: u32) -> String {
        if depth == 0 { return "…".into(); }
        let v = match self.v_whnf(v) { Ok(w) => w, Err(Bail(l)) => return format!("<bail {l}>") };
        match self.v_get(v) {
            Val::Sort(u) => format!("Sort({:?})", *u),
            Val::Nat(i) => format!("{}", self.nbe.nats[i as usize]),
            Val::Str(_) => "str".into(),
            Val::Thunk(e, s, t) => format!("thunk(e{e},s{s},#{:?})", t),
            Val::Pi(d, c) => format!("Pi({}, clo #{:?} e{})", self.v_show(d, depth-1), c.body, c.env),
            Val::Lam(d, c) => format!("Lam({}, clo #{:?} e{})", self.v_show(d, depth-1), c.body, c.env),
            Val::Neu(h, st, len) => {
                let head = match h { Head::Local(i) => format!("x{i}"), Head::Const(n, _) => n.as_str().to_string(), Head::Proj(n, i, s) => { let inner = self.v_show(s, depth-1); format!("{}.{i}[{}]", n.as_str(), inner) } };
                let args: Vec<String> = self.v_spine(st, len).into_iter().map(|a| self.v_show(a, depth-1)).collect::<Vec<_>>();
                format!("({head} {})", args.join(" "))
            }
        }
    }
}

thread_local! {
    static DEBUG_UNFOLDS: std::cell::RefCell<Option<std::collections::HashMap<String, u64>>> = const { std::cell::RefCell::new(None) };
}
