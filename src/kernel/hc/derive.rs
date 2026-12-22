//! Compiled templates for hot definitions.
//!
//! After a definition has been unfolded repeatedly, its body is evaluated on
//! fresh locals and compiled into a flat register program.  Later unfolds run
//! that program instead of evaluating the body again.  This follows
//! hyperlean's derived rules, initially without decision-tree splits.

use super::*;
use std::collections::{HashMap, HashSet};

const HOT_BITS: u32 = 11;
const HOT_SIZE: usize = 1 << HOT_BITS;
const HOT_SHIFT: u32 = 64 - HOT_BITS;
const HOT_NEVER: u32 = 1;
const HOT_THRESHOLD: u32 = 32;
const HOT_COUNT_LIMIT: u32 = HOT_THRESHOLD + 1;
const HOT_RULE_BASE: u32 = 1024;
const MAX_DERIVE_RULES: usize = 4096;
const MAX_ARITY: usize = 32;
const DERIVE_BUDGET: u64 = 1 << 15;
const MAX_VREGS: u16 = 255;
const MAX_EREGS: u16 = 64;
const MAX_OPS: usize = 4096;
const MAX_CLOSED_NODES: usize = 256;
const MAX_COMPILE_DEPTH: u16 = 64;
const FIRE_DERIVED: bool = true;
const CHECK_DERIVED: bool = false;

#[derive(Clone, Copy, Default)]
struct HotEntry {
    name: u32,
    levels: u32,
    state: u32,
}

pub(super) struct DeriveState {
    hot: Vec<HotEntry>,
    rules: Vec<Option<DeriveRule>>,
    generation: u64,
    pub(super) deriving: bool,
}

impl DeriveState {
    pub(super) fn new() -> Self {
        Self {
            hot: vec![HotEntry::default(); HOT_SIZE],
            rules: Vec::new(),
            generation: 0,
            deriving: false,
        }
    }

    pub(super) fn clear(&mut self) {
        self.hot.fill(HotEntry::default());
        self.rules.clear();
        self.generation = self.generation.wrapping_add(1);
        self.deriving = false;
    }
}

#[derive(Clone, Copy, Debug)]
enum TemplateOp {
    Const { dst: u8, val: V },
    Slot { dst: u8, slot: u8 },
    App {
        dst: u8,
        head: u8,
        args_start: u32,
        args_len: u16,
    },
    Proj {
        dst: u8,
        src: u8,
        name: Name,
        idx: u32,
    },
    Let {
        dst: u8,
        ty: u8,
        val: u8,
        body: u8,
    },
    Binder {
        dst: u8,
        pi: bool,
        dom: u8,
        expr: u32,
        env: u8,
    },
    ConstEnv {
        dst: u8,
        env: Env,
    },
    PushEnv {
        dst: u8,
        tail: u8,
        head: u8,
    },
}

#[derive(Debug)]
struct DeriveRule {
    arity: u8,
    ops: Vec<TemplateOp>,
    op_args: Vec<u8>,
    out: u8,
}

struct CompileCtx<'a> {
    val_map: HashMap<V, u8>,
    env_map: HashMap<Env, u8>,
    slots: &'a [u32],
    ops: Vec<TemplateOp>,
    op_args: Vec<u8>,
    nvregs: u16,
    neregs: u16,
}

impl CompileCtx<'_> {
    fn vreg(&mut self) -> Option<u8> {
        if self.nvregs >= MAX_VREGS {
            return None;
        }
        let dst = self.nvregs as u8;
        self.nvregs += 1;
        Some(dst)
    }

    fn ereg(&mut self) -> Option<u8> {
        if self.neregs >= MAX_EREGS {
            return None;
        }
        let dst = self.neregs as u8;
        self.neregs += 1;
        Some(dst)
    }
}

#[inline(always)]
fn hot_index(name: u32, levels: u32) -> usize {
    let key = (u64::from(name) << 32) | u64::from(levels);
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> HOT_SHIFT) as usize
}

impl Kernel {
    /// Fire a derived rule for `(name, levels)` or count toward deriving one.
    /// Returns `None` when the normal unfold path should run.
    pub(super) fn h_try_derived_delta(
        &mut self,
        name: Name,
        levels: Levels,
        value: ExprId,
        root: Env,
        xs: &[V],
    ) -> R<Option<V>> {
        let idx = hot_index(name.raw(), levels.raw());
        let entry = self.hc.derive.hot[idx];
        let state = if entry.state != 0
            && entry.name == name.raw()
            && entry.levels == levels.raw()
        {
            entry.state
        } else {
            0
        };
        if state >= HOT_RULE_BASE {
            let rule_idx = (state - HOT_RULE_BASE) as usize;
            if let Some(rule) = self
                .hc
                .derive
                .rules
                .get(rule_idx)
                .and_then(|r| r.as_ref())
                && xs.len() >= rule.arity as usize
            {
                return self.h_fire_derived_checked(
                    rule_idx, name, levels, value, root, xs,
                );
            }
            return Ok(None);
        }
        if state == HOT_NEVER {
            return Ok(None);
        }
        if state == 0 {
            self.hc.derive.hot[idx] = HotEntry {
                name: name.raw(),
                levels: levels.raw(),
                state: 2,
            };
            return Ok(None);
        }
        if state < HOT_COUNT_LIMIT {
            self.hc.derive.hot[idx].state = state + 1;
            return Ok(None);
        }
        if self.hc.derive.rules.len() >= MAX_DERIVE_RULES {
            self.hc.derive.hot[idx].state = HOT_NEVER;
            return Ok(None);
        }
        if let Some(rule_idx) = self.h_compile_derive_rule(value, root) {
            if !FIRE_DERIVED {
                self.hc.derive.hot[idx].state = HOT_NEVER;
                return Ok(None);
            }
            self.hc.derive.hot[idx].state = HOT_RULE_BASE + rule_idx as u32;
            let arity = self.hc.derive.rules[rule_idx]
                .as_ref()
                .map(|r| r.arity as usize)
                .unwrap_or(0);
            if xs.len() >= arity {
                return self.h_fire_derived_checked(
                    rule_idx, name, levels, value, root, xs,
                );
            }
        } else {
            hc_count!(Counter::DeriveFail);
            self.hc.derive.hot[idx].state = HOT_NEVER;
        }
        Ok(None)
    }

    fn h_fire_derived_checked(
        &mut self,
        rule_idx: usize,
        name: Name,
        levels: Levels,
        value: ExprId,
        root: Env,
        xs: &[V],
    ) -> R<Option<V>> {
        let fired = self.h_fire_derive_rule(rule_idx, xs)?;
        if !CHECK_DERIVED {
            return Ok(fired);
        }
        let Some(fired) = fired else {
            return Ok(None);
        };
        let saved_deriving = self.hc.derive.deriving;
        self.hc.derive.deriving = true;
        let normal = self.h_apply_source(value, root, xs);
        let normal = match normal {
            Ok(n) => self.h_whnf(n),
            Err(err) => Err(err),
        };
        let fired_whnf = self.h_whnf(fired);
        self.hc.derive.deriving = saved_deriving;
        let (fired_whnf, normal) = match (fired_whnf, normal) {
            (Ok(a), Ok(b)) => (a, b),
            _ => return Ok(Some(fired)),
        };
        if fired_whnf != normal {
            let saved_deriving = self.hc.derive.deriving;
            self.hc.derive.deriving = true;
            let eq = self.h_eq(fired_whnf, normal);
            self.hc.derive.deriving = saved_deriving;
            if let Ok(false) = eq {
                let rule = self.hc.derive.rules[rule_idx].as_ref();
                let fired_show = self.h_show(fired_whnf, 6);
                let normal_show = self.h_show(normal, 6);
                let expr_show = self.h_expr_show(value, 10);
                panic!(
                    "derive mismatch rule={} name={} levels={} value={} nargs={} fired={} normal={}\nrule={:?}\nexpr={}\nfired={}\nnormal={}",
                    rule_idx,
                    name.as_str(),
                    levels.raw(),
                    value.raw(),
                    xs.len(),
                    fired_whnf,
                    normal,
                    rule,
                    expr_show,
                    fired_show,
                    normal_show
                );
            }
        }
        Ok(Some(fired_whnf))
    }

    fn h_expr_show(&self, e: ExprId, depth: u8) -> String {
        if depth == 0 {
            return format!("#{}", e.raw());
        }
        match self.arena.get(e) {
            Node::Bvar(i) => format!("x{i}"),
            Node::Local(i) => format!("l{i}"),
            Node::Const(n, _) => n.as_str().to_string(),
            Node::App(f, a) => format!(
                "({} {})",
                self.h_expr_show(f, depth - 1),
                self.h_expr_show(a, depth - 1)
            ),
            Node::Lam(d, b) => format!(
                "(λ {} {})",
                self.h_expr_show(d, depth - 1),
                self.h_expr_show(b, depth - 1)
            ),
            Node::Pi(d, b) => format!(
                "(∀ {} {})",
                self.h_expr_show(d, depth - 1),
                self.h_expr_show(b, depth - 1)
            ),
            Node::Let(t, v, b) => format!(
                "(let {} {} {})",
                self.h_expr_show(t, depth - 1),
                self.h_expr_show(v, depth - 1),
                self.h_expr_show(b, depth - 1)
            ),
            Node::Proj(n, i, x) => format!(
                "{}.{} {}",
                n.as_str(),
                i,
                self.h_expr_show(x, depth - 1)
            ),
            Node::Sort(_) => "Sort".to_string(),
            Node::Nat(_) => "Nat".to_string(),
            Node::String(_) => "Str".to_string(),
            Node::ByteArray(_) => "BA".to_string(),
            Node::ErasedProof => "Erased".to_string(),
        }
    }

    /// Evaluate `value` (a definition body) on fresh locals and compile it.
    fn h_compile_derive_rule(&mut self, value: ExprId, root: Env) -> Option<usize> {
        let mut arity = 0usize;
        let mut body = value;
        while arity < MAX_ARITY {
            let Some((_, b)) = self.arena.lam(body) else {
                break;
            };
            body = b;
            arity += 1;
        }
        if arity == 0 {
            return None;
        }

        let saved_deriving = self.hc.derive.deriving;
        let saved_budget = self.hc.budget;
        let saved_spec = self.hc.speculating;
        let saved_tokens = self.hc.spec_tokens;
        let saved_threshold = self.hc.spec_threshold;
        let saved_last = self.hc.spec_last_step;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let saved_depth = self.hc.depth;

        let dummy_ty = self.h_v_sort(Univ::ZERO);
        let v1_mark = self.hc.heap.vals1;
        let a1_mark = self.hc.heap.args1_len;
        let r1_mark = self.hc.heap.rows1;

        let mut fresh = Vec::with_capacity(arity);
        let mut slot_ids = Vec::with_capacity(arity);
        for _ in 0..arity {
            let v = self.h_local(dummy_ty);
            if let Val::Local(id, _) = self.h_node(v) {
                slot_ids.push(id);
            } else {
                self.hc.rollback_tier1(v1_mark, a1_mark, r1_mark);
                return None;
            }
            fresh.push(v);
        }

        let limit = (self.hc.steps + DERIVE_BUDGET).min(saved_budget);
        self.hc.budget = limit;
        self.hc.derive.deriving = true;
        let res = match self.h_eval_with_args(root, &fresh, body) {
            Ok(v) => self.h_whnf(v),
            Err(err) => Err(err),
        };

        self.hc.budget = saved_budget;
        self.hc.derive.deriving = saved_deriving;
        self.hc.speculating = saved_spec;
        self.hc.spec_tokens = saved_tokens;
        self.hc.spec_threshold = saved_threshold;
        self.hc.spec_last_step = saved_last;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = saved_depth;
        }

        let rule = match res {
            Ok(v) => self.h_compile_rule_value(v, &slot_ids, arity),
            Err(_) => None,
        };
        self.hc.rollback_tier1(v1_mark, a1_mark, r1_mark);
        let rule = rule?;
        let rule_idx = self.hc.derive.rules.len();
        self.hc.derive.rules.push(Some(rule));
        hc_count!(Counter::DeriveRules);
        Some(rule_idx)
    }

    fn h_compile_rule_value(
        &mut self,
        v: V,
        slot_ids: &[u32],
        arity: usize,
    ) -> Option<DeriveRule> {
        let mut ctx = CompileCtx {
            val_map: HashMap::new(),
            env_map: HashMap::new(),
            slots: slot_ids,
            ops: Vec::new(),
            op_args: Vec::new(),
            nvregs: 0,
            neregs: 0,
        };
        let out = self.h_compile_val(v, &mut ctx, 0)?;
        if ctx.ops.len() > MAX_OPS {
            return None;
        }
        Some(DeriveRule {
            arity: arity as u8,
            ops: ctx.ops,
            op_args: ctx.op_args,
            out,
        })
    }

    fn h_compile_val(&mut self, v: V, ctx: &mut CompileCtx, depth: u16) -> Option<u8> {
        if depth > MAX_COMPILE_DEPTH {
            return None;
        }
        if let Some(&reg) = ctx.val_map.get(&v) {
            return Some(reg);
        }
        if let Val::Local(id, _) = self.h_node(v) {
            let slot = ctx.slots.iter().position(|&x| x == id)?;
            let dst = ctx.vreg()?;
            ctx.ops.push(TemplateOp::Slot {
                dst,
                slot: slot as u8,
            });
            ctx.val_map.insert(v, dst);
            return Some(dst);
        }
        if (v & heap::TIER1_VAL) == 0 && self.h_val_closed(v) {
            let dst = ctx.vreg()?;
            ctx.ops.push(TemplateOp::Const { dst, val: v });
            ctx.val_map.insert(v, dst);
            return Some(dst);
        }
        let node = self.h_node(v);
        let dst = match node {
            Val::App(f, _, len) => {
                let head = self.h_compile_val(f, ctx, depth + 1)?;
                let args: Vec<V> = self.h_slice(v).to_vec();
                let mut regs = Vec::with_capacity(args.len());
                for a in args {
                    regs.push(self.h_compile_val(a, ctx, depth + 1)?);
                }
                let dst = ctx.vreg()?;
                let args_start = ctx.op_args.len() as u32;
                for r in regs {
                    ctx.op_args.push(r);
                }
                ctx.ops.push(TemplateOp::App {
                    dst,
                    head,
                    args_start,
                    args_len: len as u16,
                });
                dst
            }
            Val::Proj(name, idx, x) => {
                let src = self.h_compile_val(x, ctx, depth + 1)?;
                let dst = ctx.vreg()?;
                ctx.ops.push(TemplateOp::Proj { dst, src, name, idx });
                dst
            }
            Val::Let(ty, val, body) => {
                let ty_r = self.h_compile_val(ty, ctx, depth + 1)?;
                let val_r = self.h_compile_val(val, ctx, depth + 1)?;
                let body_r = self.h_compile_val(body, ctx, depth + 1)?;
                let dst = ctx.vreg()?;
                ctx.ops.push(TemplateOp::Let {
                    dst,
                    ty: ty_r,
                    val: val_r,
                    body: body_r,
                });
                dst
            }
            Val::Pi(d, s) | Val::Lam(d, s) => {
                let pi = matches!(node, Val::Pi(..));
                if s.0 & ABS != 0 {
                    return None;
                }
                let dom = self.h_compile_val(d, ctx, depth + 1)?;
                let env = self.h_compile_env(s.1, ctx, depth + 1)?;
                let dst = ctx.vreg()?;
                ctx.ops.push(TemplateOp::Binder {
                    dst,
                    pi,
                    dom,
                    expr: s.0,
                    env,
                });
                dst
            }
            _ => return None,
        };
        ctx.val_map.insert(v, dst);
        Some(dst)
    }

    fn h_compile_env(&mut self, env: Env, ctx: &mut CompileCtx, depth: u16) -> Option<u8> {
        if depth > MAX_COMPILE_DEPTH {
            return None;
        }
        if let Some(&reg) = ctx.env_map.get(&env) {
            return Some(reg);
        }
        let row = *self.h_row(env);
        if row.slot() == 0 {
            if (env & heap::TIER1_ROW) != 0 {
                return None;
            }
            let dst = ctx.ereg()?;
            ctx.ops.push(TemplateOp::ConstEnv { dst, env });
            ctx.env_map.insert(env, dst);
            return Some(dst);
        }
        let tail = row.parent();
        let slot = row.slot();
        let tail_reg = self.h_compile_env(tail, ctx, depth + 1)?;
        let head_reg = self.h_compile_val(slot, ctx, depth + 1)?;
        let dst = ctx.ereg()?;
        ctx.ops.push(TemplateOp::PushEnv {
            dst,
            tail: tail_reg,
            head: head_reg,
        });
        ctx.env_map.insert(env, dst);
        Some(dst)
    }

    /// Whether `v` contains no local variables or binder scopes.  Closed
    /// values can be precomputed once in the template.
    fn h_val_closed(&self, v: V) -> bool {
        let mut stack = vec![v];
        let mut seen = HashSet::new();
        let mut count = 0usize;
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            count += 1;
            if count > MAX_CLOSED_NODES {
                return false;
            }
            match self.h_node(x) {
                Val::Local(..) => return false,
                Val::Const(..)
                | Val::Sort(..)
                | Val::Nat(..)
                | Val::Str(..)
                | Val::ByteArray(..) => {}
                Val::App(f, _, _) => {
                    stack.push(f);
                    for &a in self.h_slice(x) {
                        stack.push(a);
                    }
                }
                Val::Proj(_, _, y) => stack.push(y),
                Val::Let(a, b, c) => {
                    stack.push(a);
                    stack.push(b);
                    stack.push(c);
                }
                Val::Pi(..) | Val::Lam(..) => return false,
            }
        }
        true
    }

    fn h_fire_derive_rule(&mut self, rule_idx: usize, xs: &[V]) -> R<Option<V>> {
        let Some(rule) = self
            .hc
            .derive
            .rules
            .get_mut(rule_idx)
            .and_then(|r| r.take())
        else {
            return Ok(None);
        };
        let generation = self.hc.derive.generation;
        let arity = rule.arity as usize;
        if xs.len() < arity {
            if let Some(slot) = self.hc.derive.rules.get_mut(rule_idx) {
                *slot = Some(rule);
            }
            return Ok(None);
        }
        if let Err(err) = self.h_start() {
            if let Some(slot) = self.hc.derive.rules.get_mut(rule_idx) {
                *slot = Some(rule);
            }
            return Err(err);
        }
        hc_count!(Counter::DeriveFires);
        let mut vregs = [0u32; 256];
        let mut eregs = [0u32; 64];
        let ops_result = (|| -> R<()> {
            for &op in &rule.ops {
                match op {
                    TemplateOp::Const { dst, val } => vregs[dst as usize] = val,
                    TemplateOp::Slot { dst, slot } => vregs[dst as usize] = xs[slot as usize],
                    TemplateOp::App {
                        dst,
                        head,
                        args_start,
                        args_len,
                    } => {
                        let mut args = Args::new();
                        for i in 0..args_len as usize {
                            let r = rule.op_args[args_start as usize + i] as usize;
                            args.push(vregs[r]);
                        }
                        vregs[dst as usize] = self.h_apps(vregs[head as usize], args.as_slice());
                    }
                    TemplateOp::Proj { dst, src, name, idx } => {
                        let v = self.h_v(Val::Proj(name, idx, vregs[src as usize]));
                        vregs[dst as usize] = self.h_core(v)?;
                    }
                    TemplateOp::Let {
                        dst,
                        ty,
                        val,
                        body,
                    } => {
                        vregs[dst as usize] = self.h_v(Val::Let(
                            vregs[ty as usize],
                            vregs[val as usize],
                            vregs[body as usize],
                        ));
                    }
                    TemplateOp::Binder {
                        dst,
                        pi,
                        dom,
                        expr,
                        env,
                    } => {
                        let scope = Scope(expr, eregs[env as usize]);
                        let dom_v = vregs[dom as usize];
                        vregs[dst as usize] = self.h_v(if pi {
                            Val::Pi(dom_v, scope)
                        } else {
                            Val::Lam(dom_v, scope)
                        });
                    }
                    TemplateOp::ConstEnv { dst, env } => eregs[dst as usize] = env,
                    TemplateOp::PushEnv { dst, tail, head } => {
                        eregs[dst as usize] =
                            self.h_push(eregs[tail as usize], vregs[head as usize]);
                    }
                }
            }
            Ok(())
        })();
        if let Err(err) = ops_result {
            if self.hc.derive.generation == generation
                && let Some(slot) = self.hc.derive.rules.get_mut(rule_idx)
            {
                *slot = Some(rule);
            }
            return Err(err);
        }
        let out = vregs[rule.out as usize];
        let result = if xs.len() > arity {
            self.h_apps(out, &xs[arity..])
        } else {
            out
        };
        if self.hc.derive.generation == generation
            && let Some(slot) = self.hc.derive.rules.get_mut(rule_idx)
        {
            *slot = Some(rule);
        }
        self.h_finish();
        Ok(Some(result))
    }
}
