//! Hot-definition decision-tree derivation for NbE (`v_unfold` fast path).
//!
//! When a definition `f` is unfolded repeatedly, `derive_rule` symbolically
//! reduces its body into a compact, `VPtr`-free decision tree `DRule` for the
//! highest-frequency kernel patterns:
//! - Structure / typeclass projections (`HAdd.hAdd`, `OfNat.ofNat`, `BEq.beq`,
//!   `Ord.compare`, `LE.le`, `LT.lt`, `Prod.fst`, `Subtype.val`, `Fin.val`, ...)
//! - Recursor & `casesOn` / `ite` / `dite` / `decide` / `Bool.*` dispatches
//! - Direct variable/constant forwarding combinators (`id`, `const`, ...)
//!
//! Soundness & non-blowup invariants:
//! - Only consults constants, recursors, and structures strictly earlier than
//!   `f` (`order < f.order`), so rules are order-independent and survive
//!   routine session resets.
//! - Only inlines eliminator wrappers (a direct recursor call or a matcher
//!   calling such a wrapper, at most two levels) and never duplicates
//!   compound subexpressions via `Let`/β-substitution.
//! - Firing a rule only performs exact β, constructor-ι, and constructor-
//!   projection steps; any non-constructor scrutinee returns `None` and falls
//!   back to standard `v_unfold`.

use super::{FLAG_HAS_VALUE, FLAG_NATIVE, FLAG_PARTIAL, FLAG_UNSAFE, Kernel};
use crate::arena::{
    expr::{ExprId, Node},
    level::{LevelNode, Levels, Univ},
    name::{Name, Params},
};

pub(super) const HOT_THRESHOLD: u16 = 8;
const MAX_ARITY: usize = 24;
pub(super) const MAX_SLOTS: usize = 32;
const MAX_SPLITS: u8 = 2;
// Two binary matches can require four symbolic branch reductions.
const MAX_STEPS: usize = 4 * 96;
const MAX_UNFOLD_DEPTH: u8 = 2;
const MAX_CASES: usize = 8;
const MAX_OUT_NODES: usize = 16;

/// Compiled decision tree for a hot definition.
pub(super) struct DRule {
    pub(super) arity: u8,
    pub(super) needs_sub: bool,
    pub(super) tree: DTree,
}

pub(super) enum DTree {
    /// Extract field `field_idx` from constructor `ctor` of `struct_name`.
    Proj {
        var: u8,
        struct_name: Name,
        ctor: Name,
        num_params: u16,
        fields: u16,
        field_idx: u16,
        dst: u8,
        next: Box<DTree>,
    },
    /// Dispatch on the constructor of `vars[var]`.
    Switch {
        var: u8,
        is_nat: bool,
        cases: Box<[DCase]>,
    },
    /// Construct and return the resulting value.
    Return(DOut),
}

pub(super) struct DCase {
    pub(super) ctor: Name,
    pub(super) ctor_params: u16,
    pub(super) ctor_arity: u16,
    pub(super) field_base: u8,
    pub(super) next: DTree,
}

pub(super) enum DOut {
    Var(u8),
    Const(Name, Levels),
    Sort(Univ),
    Nat(u64),
    ConstApp(Name, Levels, Box<[DOut]>),
    Apply(Box<DOut>, Box<[DOut]>),
    Proj(Name, u32, Box<DOut>),
}

/// Per-constant derivation state stored in `Nbe` (survives routine resets).
pub(super) enum DeriveSlot {
    Counting(u16),
    Compiled(std::sync::Arc<DRule>),
    Rejected,
}

#[derive(Clone)]
enum SVal {
    Var(u8),
    Const(Name, Levels),
    Sort(Univ),
    Nat(u64),
    App(Box<SVal>, Vec<SVal>),
    Proj(Name, u32, Box<SVal>),
    Lam {
        body: ExprId,
        // Cloned branches share their captures. Deep-copying every closure's
        // environment can expand a chain of nested let-bound lambdas exponentially.
        env: std::rc::Rc<[SVal]>,
        sub: Option<(Params, Levels)>,
    },
    /// Unsupported subexpression (e.g. `Pi`, `String`, huge `Nat`); allowed in
    /// discarded positions like recursor motives, rejected if it reaches `DOut`.
    Opaque,
}

impl SVal {
    /// Values that can be substituted into multiple binder uses without
    /// duplicating compound evaluation work (a `Lam` closure is a value;
    /// compound `App`/`Proj` remain guarded against duplication).
    #[inline]
    fn is_cheap_to_copy(&self) -> bool {
        matches!(
            self,
            SVal::Var(_)
                | SVal::Const(..)
                | SVal::Sort(_)
                | SVal::Nat(_)
                | SVal::Lam { .. }
                | SVal::Opaque
        )
    }
}

struct DeriveCtx<'a> {
    kernel: &'a Kernel,
    root_order: u32,
    nat_rec: Name,
    nat_zero: Name,
    nat_succ: Name,
    steps: usize,
    needs_sub: bool,
    has_dispatch: bool,
}

impl<'a> DeriveCtx<'a> {
    fn step(&mut self) -> Option<()> {
        self.steps += 1;
        (self.steps <= MAX_STEPS).then_some(())
    }

    fn const_before(&self, name: Name) -> Option<&super::FastConst> {
        let table = self
            .kernel
            .fast_consts
            .as_deref()
            .unwrap_or(&self.kernel.local_fast);
        let fc = table.get(name.raw() as usize)?;
        (fc.ty.is_some() && fc.order < self.root_order).then_some(fc)
    }

    fn subst_univ(&self, univ: Univ, sub: Option<(Params, Levels)>) -> Univ {
        let Some((params, repl)) = sub else {
            return univ;
        };
        if !univ.has_param() {
            return univ;
        }
        let pslice = params.as_slice();
        let lslice = repl.as_slice();
        if pslice.len() != lslice.len() {
            return univ;
        }
        if let LevelNode::Param(name) = univ.node() {
            pslice
                .iter()
                .position(|&p| p == name)
                .map_or(univ, |i| lslice[i])
        } else {
            univ.substitute(&|name| {
                pslice
                    .iter()
                    .position(|&p| p == name)
                    .map_or_else(|| Univ::param(name), |i| lslice[i])
            })
        }
    }

    fn subst_levels(&self, levels: Levels, sub: Option<(Params, Levels)>) -> Levels {
        let Some((params, repl)) = sub else {
            return levels;
        };
        if !levels.has_param() {
            return levels;
        }
        let pslice = params.as_slice();
        let lslice = repl.as_slice();
        if pslice.len() != lslice.len() {
            return levels;
        }
        let mut out = Vec::with_capacity(levels.len());
        for &lv in levels.as_slice() {
            if !lv.has_param() {
                out.push(lv);
            } else if let LevelNode::Param(name) = lv.node() {
                let s = pslice
                    .iter()
                    .position(|&p| p == name)
                    .map_or(lv, |i| lslice[i]);
                out.push(s);
            } else {
                out.push(lv.substitute(&|name| {
                    pslice
                        .iter()
                        .position(|&p| p == name)
                        .map_or_else(|| Univ::param(name), |i| lslice[i])
                }));
            }
        }
        Levels::from_univs(&out)
    }

    /// Count occurrences of free `Bvar(target)` in `term` (capped at 2).
    fn count_bvar(&self, term: ExprId, target: usize, budget: &mut usize) -> usize {
        if *budget == 0 {
            return 2;
        }
        *budget -= 1;
        match *self.kernel.arena.get(term) {
            Node::Bvar(idx) => usize::from(idx == target),
            Node::App(f, a) => {
                let c = self.count_bvar(f, target, budget);
                if c >= 2 {
                    2
                } else {
                    (c + self.count_bvar(a, target, budget)).min(2)
                }
            }
            Node::Lam(d, b) | Node::Pi(d, b) => {
                let c = self.count_bvar(d, target, budget);
                if c >= 2 {
                    2
                } else {
                    (c + self.count_bvar(b, target + 1, budget)).min(2)
                }
            }
            Node::Let(t, v, b) => {
                let c = self.count_bvar(t, target, budget) + self.count_bvar(v, target, budget);
                if c >= 2 {
                    2
                } else {
                    (c + self.count_bvar(b, target + 1, budget)).min(2)
                }
            }
            Node::Proj(_, _, s) => self.count_bvar(s, target, budget),
            Node::Sort(_)
            | Node::Const(..)
            | Node::Nat(_)
            | Node::String(_)
            | Node::Local(_)
            | Node::ErasedProof => 0,
        }
    }

    fn eval(
        &mut self,
        term: ExprId,
        env: &[SVal],
        sub: Option<(Params, Levels)>,
        unfold_depth: u8,
    ) -> Option<SVal> {
        self.step()?;
        match *self.kernel.arena.get(term) {
            Node::Bvar(idx) => {
                if idx < env.len() {
                    Some(env[env.len() - 1 - idx].clone())
                } else {
                    None
                }
            }
            Node::Const(name, levels) => {
                if self.const_before(name).is_none() {
                    return Some(SVal::Opaque);
                }
                let levels = self.subst_levels(levels, sub);
                Some(SVal::Const(name, levels))
            }
            Node::Sort(u) => Some(SVal::Sort(self.subst_univ(u, sub))),
            Node::Nat(lit) => Some(lit.to_u64().map_or(SVal::Opaque, SVal::Nat)),
            Node::Lam(_, body) => Some(SVal::Lam {
                body,
                env: env.into(),
                sub,
            }),
            Node::Let(_, val, body) => {
                let v = self.eval(val, env, sub, unfold_depth)?;
                if !v.is_cheap_to_copy() {
                    let mut budget = 64;
                    if self.count_bvar(body, 0, &mut budget) > 1 {
                        return None;
                    }
                }
                let mut next_env = env.to_vec();
                next_env.push(v);
                self.eval(body, &next_env, sub, unfold_depth)
            }
            Node::Proj(name, index, s) => {
                if self.const_before(name).is_none() {
                    return Some(SVal::Opaque);
                }
                let sv = self.eval(s, env, sub, unfold_depth)?;
                if matches!(sv, SVal::Opaque) {
                    return Some(SVal::Opaque);
                }
                self.reduce_proj(name, index, sv)
            }
            Node::App(..) => {
                let mut args_rev = Vec::new();
                let mut head = term;
                while let Node::App(f, a) = *self.kernel.arena.get(head) {
                    args_rev.push(a);
                    head = f;
                }
                let head_val = self.eval(head, env, sub, unfold_depth)?;
                if matches!(head_val, SVal::Opaque) {
                    return Some(SVal::Opaque);
                }
                let mut arg_vals = Vec::with_capacity(args_rev.len());
                for &a in args_rev.iter().rev() {
                    arg_vals.push(self.eval(a, env, sub, unfold_depth)?);
                }
                self.apply(head_val, arg_vals, unfold_depth)
            }
            Node::Pi(..) | Node::String(_) | Node::Local(_) | Node::ErasedProof => {
                Some(SVal::Opaque)
            }
        }
    }

    fn reduce_proj(&mut self, name: Name, index: u32, sv: SVal) -> Option<SVal> {
        let info = self.kernel.structures.get(&name)?;
        if index as usize >= info.fields {
            return None;
        }
        if let SVal::App(ref head, ref args) = sv
            && let SVal::Const(cname, _) = **head
            && cname == info.ctor
            && args.len() == info.num_params + info.fields
        {
            return Some(args[info.num_params + index as usize].clone());
        }
        Some(SVal::Proj(name, index, Box::new(sv)))
    }

    fn apply(&mut self, mut fun: SVal, mut args: Vec<SVal>, unfold_depth: u8) -> Option<SVal> {
        self.step()?;
        if args.is_empty() {
            return Some(fun);
        }
        if let SVal::App(inner_fun, mut inner_args) = fun {
            inner_args.extend(args);
            fun = *inner_fun;
            args = inner_args;
        }
        if let SVal::Lam {
            mut body,
            env,
            sub,
        } = fun
        {
            let mut env = env.to_vec();
            let mut idx = 0usize;
            while idx < args.len() {
                if !args[idx].is_cheap_to_copy() {
                    let mut budget = 64;
                    if self.count_bvar(body, 0, &mut budget) > 1 {
                        return None;
                    }
                }
                env.push(args[idx].clone());
                idx += 1;
                if idx < args.len()
                    && let Node::Lam(_, next_body) = *self.kernel.arena.get(body)
                {
                    body = next_body;
                    continue;
                }
                let res = self.eval(body, &env, sub, unfold_depth)?;
                return if idx < args.len() {
                    self.apply(res, args.split_off(idx), unfold_depth)
                } else {
                    Some(res)
                };
            }
            return None;
        }
        // Reduce concrete recursor application on a concrete constructor or Nat.
        if let SVal::Const(rname, rlevels) = fun
            && let Some(rec) = self.kernel.recursors.get(&rname)
        {
            let before = rec.num_params + rec.num_motives + rec.num_minors;
            let major_at = before + rec.num_indices;
            if args.len() > major_at && !rec.rules.is_empty() {
                let ctor_params = rec.constructor_params;
                let major = &args[major_at];
                let matched = match major {
                    SVal::Const(cname, _) => rec
                        .rules
                        .iter()
                        .find(|(n, _, arity)| *n == *cname && *arity + ctor_params == 0)
                        .map(|&(_, rule, _)| (rule, Vec::new())),
                    SVal::App(mhead, margs) => {
                        if let SVal::Const(cname, _) = **mhead {
                            rec.rules
                                .iter()
                                .find(|(n, _, arity)| {
                                    *n == cname && *arity + ctor_params == margs.len()
                                })
                                .map(|&(_, rule, _)| (rule, margs[ctor_params..].to_vec()))
                        } else {
                            None
                        }
                    }
                    SVal::Nat(n) if rname == self.nat_rec => {
                        if *n == 0 {
                            rec.rules
                                .iter()
                                .find(|(cn, _, arity)| *cn == self.nat_zero && *arity == 0)
                                .map(|&(_, rule, _)| (rule, Vec::new()))
                        } else {
                            rec.rules
                                .iter()
                                .find(|(cn, _, arity)| *cn == self.nat_succ && *arity == 1)
                                .map(|&(_, rule, _)| (rule, vec![SVal::Nat(*n - 1)]))
                        }
                    }
                    _ => None,
                };
                if let Some((rule_expr, fields)) = matched {
                    let fc = self.const_before(rname)?;
                    if fc.params.len() != rlevels.len() {
                        return None;
                    }
                    let rsub = if rlevels.is_empty() {
                        None
                    } else {
                        Some((fc.params, rlevels))
                    };
                    let rule_val = self.eval(rule_expr, &[], rsub, unfold_depth)?;
                    let mut call_args = Vec::with_capacity(
                        before + fields.len() + args.len().saturating_sub(major_at + 1),
                    );
                    call_args.extend_from_slice(&args[..before]);
                    call_args.extend(fields);
                    call_args.extend_from_slice(&args[major_at + 1..]);
                    return self.apply(rule_val, call_args, unfold_depth);
                }
            }
        }
        // A generated matcher can call a casesOn wrapper rather than the
        // recursor itself. Do not follow arbitrary definition chains.
        if unfold_depth < MAX_UNFOLD_DEPTH
            && let SVal::Const(gname, glevels) = fun
            && let Some(fc) = self.const_before(gname)
            && (fc.flags & (FLAG_HAS_VALUE | FLAG_UNSAFE | FLAG_PARTIAL | FLAG_NATIVE))
                == FLAG_HAS_VALUE
            && fc.params.len() == glevels.len()
            && let Some(gbody) = fc.value
        {
            let mut peeled = 0usize;
            let mut inner = gbody;
            while let Node::Lam(_, b) = *self.kernel.arena.get(inner) {
                peeled += 1;
                inner = b;
                if peeled > MAX_ARITY {
                    break;
                }
            }
            if peeled > 0
                && peeled <= args.len()
                && self.is_eliminator_wrapper(inner, unfold_depth)
            {
                let gsub = if glevels.is_empty() {
                    None
                } else {
                    Some((fc.params, glevels))
                };
                let body_env = &args[..peeled];
                if let Some(res) = self.eval(inner, body_env, gsub, unfold_depth + 1) {
                    return if peeled < args.len() {
                        self.apply(res, args.split_off(peeled), unfold_depth + 1)
                    } else {
                        Some(res)
                    };
                }
            }
        }
        Some(SVal::App(Box::new(fun), args))
    }

    fn is_eliminator_wrapper(&self, expr: ExprId, depth: u8) -> bool {
        let (head, argc) = self.kernel.arena.application_shape(expr);
        let Node::Const(name, _) = *self.kernel.arena.get(head) else {
            return false;
        };
        if argc == 0 || self.kernel.recursors.contains_key(&name) {
            return argc != 0;
        }
        if depth + 1 >= MAX_UNFOLD_DEPTH {
            return false;
        }
        let Some(fc) = self.const_before(name) else {
            return false;
        };
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL | FLAG_NATIVE) != 0 {
            return false;
        }
        let Some(mut body) = fc.value else {
            return false;
        };
        let mut arity = 0;
        while let Node::Lam(_, next) = *self.kernel.arena.get(body) {
            arity += 1;
            if arity > argc || arity > MAX_ARITY {
                return false;
            }
            body = next;
        }
        arity > 0 && self.is_eliminator_wrapper(body, depth + 1)
    }

    fn compile(
        &mut self,
        val: SVal,
        next_slot: u8,
        splits_left: u8,
        unfold_depth: u8,
    ) -> Option<DTree> {
        self.step()?;
        match &val {
            SVal::Proj(sname, index, inner) if matches!(**inner, SVal::Var(_)) => {
                if splits_left > 0 && (next_slot as usize) < MAX_SLOTS {
                    let SVal::Var(v) = **inner else {
                        unreachable!();
                    };
                    if let Some(info) = self.kernel.structures.get(sname)
                        && self.const_before(*sname).is_some()
                        && (*index as usize) < info.fields
                    {
                        self.has_dispatch = true;
                        let dst = next_slot;
                        let next = self.compile(
                            SVal::Var(dst),
                            next_slot + 1,
                            splits_left - 1,
                            unfold_depth,
                        )?;
                        return Some(DTree::Proj {
                            var: v,
                            struct_name: *sname,
                            ctor: info.ctor,
                            num_params: u16::try_from(info.num_params).ok()?,
                            fields: u16::try_from(info.fields).ok()?,
                            field_idx: u16::try_from(*index).ok()?,
                            dst,
                            next: Box::new(next),
                        });
                    }
                }
            }
            SVal::App(head, args) => {
                if let SVal::Proj(sname, index, inner) = &**head
                    && let SVal::Var(v) = **inner
                    && splits_left > 0
                    && (next_slot as usize) < MAX_SLOTS
                    && let Some(info) = self.kernel.structures.get(sname)
                    && self.const_before(*sname).is_some()
                    && (*index as usize) < info.fields
                {
                    self.has_dispatch = true;
                    let dst = next_slot;
                    let applied = SVal::App(Box::new(SVal::Var(dst)), args.clone());
                    let next =
                        self.compile(applied, next_slot + 1, splits_left - 1, unfold_depth)?;
                    return Some(DTree::Proj {
                        var: v,
                        struct_name: *sname,
                        ctor: info.ctor,
                        num_params: u16::try_from(info.num_params).ok()?,
                        fields: u16::try_from(info.fields).ok()?,
                        field_idx: u16::try_from(*index).ok()?,
                        dst,
                        next: Box::new(next),
                    });
                }
                if let SVal::Const(rname, rlevels) = **head
                    && splits_left > 0
                    && let Some(rec) = self.kernel.recursors.get(&rname)
                    && self.const_before(rname).is_some()
                    && !rec.rules.is_empty()
                    && rec.rules.len() <= MAX_CASES
                {
                    let before = rec.num_params + rec.num_motives + rec.num_minors;
                    let major_at = before + rec.num_indices;
                    if args.len() > major_at {
                        if let SVal::Var(v) = args[major_at] {
                            let fc = self.const_before(rname)?;
                            if fc.params.len() != rlevels.len() {
                                return None;
                            }
                            let rsub = if rlevels.is_empty() {
                                None
                            } else {
                                Some((fc.params, rlevels))
                            };
                            let ctor_params = u16::try_from(rec.constructor_params).ok()?;
                            self.has_dispatch = true;
                            let mut cases = Vec::with_capacity(rec.rules.len());
                            for &(ctor, rule_expr, ctor_arity) in &rec.rules {
                                let arity_u8 = u8::try_from(ctor_arity).ok()?;
                                let slot_end = next_slot.checked_add(arity_u8)?;
                                if (slot_end as usize) > MAX_SLOTS {
                                    return None;
                                }
                                let rule_val = self.eval(rule_expr, &[], rsub, unfold_depth)?;
                                let mut call_args = Vec::with_capacity(
                                    before + ctor_arity + args.len().saturating_sub(major_at + 1),
                                );
                                call_args.extend_from_slice(&args[..before]);
                                for j in 0..arity_u8 {
                                    call_args.push(SVal::Var(next_slot + j));
                                }
                                call_args.extend_from_slice(&args[major_at + 1..]);
                                let branch_val = self.apply(rule_val, call_args, unfold_depth)?;
                                let branch_tree = self.compile(
                                    branch_val,
                                    slot_end,
                                    splits_left - 1,
                                    unfold_depth,
                                )?;
                                cases.push(DCase {
                                    ctor,
                                    ctor_params,
                                    ctor_arity: u16::try_from(ctor_arity).ok()?,
                                    field_base: next_slot,
                                    next: branch_tree,
                                });
                            }
                            return Some(DTree::Switch {
                                var: v,
                                is_nat: rname == self.nat_rec,
                                cases: cases.into_boxed_slice(),
                            });
                        }
                        if let SVal::Proj(sname, index, inner) = &args[major_at]
                            && let SVal::Var(v) = **inner
                            && (next_slot as usize) < MAX_SLOTS
                            && let Some(info) = self.kernel.structures.get(sname)
                            && self.const_before(*sname).is_some()
                            && (*index as usize) < info.fields
                        {
                            self.has_dispatch = true;
                            let dst = next_slot;
                            let mut new_args = args.clone();
                            new_args[major_at] = SVal::Var(dst);
                            let next = self.compile(
                                SVal::App(head.clone(), new_args),
                                next_slot + 1,
                                splits_left - 1,
                                unfold_depth,
                            )?;
                            return Some(DTree::Proj {
                                var: v,
                                struct_name: *sname,
                                ctor: info.ctor,
                                num_params: u16::try_from(info.num_params).ok()?,
                                fields: u16::try_from(info.fields).ok()?,
                                field_idx: u16::try_from(*index).ok()?,
                                dst,
                                next: Box::new(next),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
        let mut nodes = 0usize;
        let out = self.lower_out(val, &mut nodes)?;
        Some(DTree::Return(out))
    }

    fn lower_out(&mut self, val: SVal, nodes: &mut usize) -> Option<DOut> {
        *nodes += 1;
        if *nodes > MAX_OUT_NODES {
            return None;
        }
        match val {
            SVal::Var(v) => Some(DOut::Var(v)),
            SVal::Const(name, levels) => {
                if levels.has_param() {
                    self.needs_sub = true;
                }
                Some(DOut::Const(name, levels))
            }
            SVal::Sort(u) => {
                if u.has_param() {
                    self.needs_sub = true;
                }
                Some(DOut::Sort(u))
            }
            SVal::Nat(n) => Some(DOut::Nat(n)),
            SVal::Proj(name, idx, inner) => {
                let inner = self.lower_out(*inner, nodes)?;
                Some(DOut::Proj(name, idx, Box::new(inner)))
            }
            SVal::App(head, args) => {
                let mut lowered = Vec::with_capacity(args.len());
                for a in args {
                    lowered.push(self.lower_out(a, nodes)?);
                }
                match *head {
                    SVal::Const(name, levels) => {
                        if levels.has_param() {
                            self.needs_sub = true;
                        }
                        Some(DOut::ConstApp(name, levels, lowered.into_boxed_slice()))
                    }
                    other => {
                        let h = self.lower_out(other, nodes)?;
                        Some(DOut::Apply(Box::new(h), lowered.into_boxed_slice()))
                    }
                }
            }
            SVal::Lam { .. } | SVal::Opaque => None,
        }
    }
}

/// Attempt to derive a compiled decision-tree rule for a hot definition.
pub(super) fn derive_rule(
    kernel: &Kernel,
    body: ExprId,
    root_order: u32,
    nat_rec: Name,
    nat_zero: Name,
    nat_succ: Name,
) -> Option<DRule> {
    let mut arity = 0usize;
    let mut inner = body;
    while let Node::Lam(_, next) = *kernel.arena.get(inner) {
        if arity >= MAX_ARITY {
            return None;
        }
        arity += 1;
        inner = next;
    }
    if arity == 0 {
        return None;
    }
    let init_env: Vec<SVal> = (0..arity as u8).map(SVal::Var).collect();
    let mut ctx = DeriveCtx {
        kernel,
        root_order,
        nat_rec,
        nat_zero,
        nat_succ,
        steps: 0,
        needs_sub: false,
        has_dispatch: false,
    };
    let val = ctx.eval(inner, &init_env, None, 0)?;
    let tree = ctx.compile(val, arity as u8, MAX_SPLITS, 0)?;
    // Keep only rules that perform a dispatch (`Proj` / `Switch`) or collapse
    // directly to a trivial value/var/1-level app without hiding helper heights.
    let useful = ctx.has_dispatch
        || matches!(
            tree,
            DTree::Return(DOut::Var(_) | DOut::Const(..) | DOut::Nat(_))
        );
    if !useful {
        return None;
    }
    Some(DRule {
        arity: arity as u8,
        needs_sub: ctx.needs_sub,
        tree,
    })
}
