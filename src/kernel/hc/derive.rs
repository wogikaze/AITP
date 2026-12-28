//! Compiled decision trees for hot definitions.
//!
//! After a definition has been unfolded repeatedly, its body is evaluated on
//! fresh locals.  Stuck recursor applications on those locals become splits;
//! each constructor branch is evaluated separately and compiled into a flat
//! register program.  Later unfolds walk the tree instead of evaluating the
//! body again.  This follows hyperlean's derived rules.

use super::*;
use crate::kernel::literal::{NAT_SUCC, NAT_ZERO};
use crate::hash::HashMap;

const HOT_NEVER: u32 = 1;
const HOT_THRESHOLD: u32 = 32;
const HOT_COUNT_LIMIT: u32 = HOT_THRESHOLD + 1;
const HOT_RULE_BASE: u32 = 1024;
const MAX_DERIVE_RULES: usize = 4096;
const MAX_ARITY: usize = 16;
const MAX_SPLITS: u32 = 4;
const MAX_NODES: usize = 64;
const MAX_CTORS: usize = 32;
const MAX_SLOTS: usize = 60;
const DERIVE_BUDGET: u64 = 1 << 15;
const MAX_VREGS: u16 = 255;
const MAX_EREGS: u16 = 128;
const MAX_OPS: usize = 256;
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
    /// `64 - log2(hot.len())`.
    hot_shift: u32,
    rules: Vec<Option<DeriveRule>>,
    generation: u64,
    pub(super) deriving: bool,
}

impl DeriveState {
    /// The state for a heap that keeps `limit` closed values.
    pub(super) fn new(limit: u32) -> Self {
        let bits = match limit {
            ..=64_000 => 10,
            ..=super::SMALL_TABLES => 12,
            _ => 14,
        };
        Self {
            hot: vec![HotEntry::default(); 1 << bits],
            hot_shift: 64 - bits,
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
    ConstApp {
        dst: u8,
        head: V,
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

#[derive(Clone, Copy, Debug)]
enum DeriveNode {
    Leaf {
        ops_start: u32,
        ops_len: u16,
        out: u8,
    },
    Split {
        slot: u16,
        branch_start: u32,
        branch_len: u16,
    },
}

#[derive(Clone, Copy, Debug)]
struct DeriveBranch {
    ctor: Name,
    levels: Levels,
    nargs: u16,
    node: u32,
}

#[derive(Debug)]
struct DeriveRule {
    arity: u8,
    root: u32,
    nodes: Vec<DeriveNode>,
    branches: Vec<DeriveBranch>,
    ops: Vec<TemplateOp>,
    op_args: Vec<u8>,
}

#[derive(Clone, Copy)]
struct DSlot {
    local: V,
    local_id: u32,
    head: V,
    first_child: usize,
    nchildren: usize,
}

enum Blocker {
    Rec { rec_name: Name, rec_levels: Levels },
}

struct RuleBuilder {
    nodes: Vec<DeriveNode>,
    branches: Vec<DeriveBranch>,
    ops: Vec<TemplateOp>,
    op_args: Vec<u8>,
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
fn hot_index(name: u32, levels: u32, shift: u32) -> usize {
    let key = (u64::from(name) << 32) | u64::from(levels);
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift) as usize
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
        jump: bool,
    ) -> R<Option<V>> {
        let idx = hot_index(name.raw(), levels.raw(), self.hc.derive.hot_shift);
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
                    rule_idx, name, levels, value, root, xs, jump,
                );
            }
            return Ok(None);
        }
        if state == HOT_NEVER {
            return Ok(None);
        }
        if state == 0 && self.h_inside_native(name) {
            self.hc.derive.hot[idx] = HotEntry {
                name: name.raw(),
                levels: levels.raw(),
                state: HOT_NEVER,
            };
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
                    rule_idx, name, levels, value, root, xs, jump,
                );
            }
        } else {
            hc_count!(Counter::DeriveFail);
            self.hc.derive.hot[idx].state = HOT_NEVER;
        }
        Ok(None)
    }

    /// Whether `name` is an auxiliary definition of a native `Nat` operation
    /// (`Nat.add._f`, `Nat.ble.match_1`): these count in unary, and rules let
    /// a speculation count much further before its steps run out.
    fn h_inside_native(&self, name: Name) -> bool {
        const NAT: &str = "s3:Nats";
        let full = name.as_str();
        let Some((digits, rest)) = full.strip_prefix(NAT).and_then(|r| r.split_once(':')) else {
            return false;
        };
        let Ok(len) = digits.parse::<usize>() else {
            return false;
        };
        let end = full.len() - rest.len() + len;
        rest.len() > len
            && full.is_char_boundary(end)
            && self
                .fast_const(Name::new(&full[..end]))
                .is_some_and(|fc| fc.native_op.is_some())
    }

    fn h_fire_derived_checked(
        &mut self,
        rule_idx: usize,
        name: Name,
        levels: Levels,
        value: ExprId,
        root: Env,
        xs: &[V],
        jump: bool,
    ) -> R<Option<V>> {
        let fired = self.h_fire_derive_rule(rule_idx, xs, jump)?;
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

    /// Evaluate `value` (a definition body) on fresh locals and compile it
    /// into a decision tree.
    fn h_compile_derive_rule(&mut self, value: ExprId, root: Env) -> Option<usize> {
        let mut arity = 0usize;
        let mut cur = value;
        while arity < MAX_ARITY {
            let Some((_, b)) = self.arena.lam(cur) else {
                break;
            };
            cur = b;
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

        // Parameters have an opaque type of which nothing can be inferred: it is
        // a local whose own type is a literal. A real type here (`Prop`, say)
        // makes terms proofs that are none, and equal by proof irrelevance.
        let not_a_sort = self.h_v(Val::Nat(NatLit::from_u64(0)));
        let dummy_ty = self.h_local(not_a_sort);

        let mut slots = Vec::with_capacity(arity + 16);
        let mut slot_ids = Vec::with_capacity(arity + 16);
        for _ in 0..arity {
            let v = self.h_local(dummy_ty);
            let Val::Local(id, _) = self.h_node(v) else {
                return None;
            };
            slot_ids.push(id);
            slots.push(DSlot {
                local: v,
                local_id: id,
                head: 0,
                first_child: 0,
                nchildren: 0,
            });
        }

        let mut builder = RuleBuilder {
            nodes: Vec::new(),
            branches: Vec::new(),
            ops: Vec::new(),
            op_args: Vec::new(),
        };
        // Not charged to a speculation that happens to be running: it would
        // stop short, and the failure is remembered. Each rule is tried once.
        let saved_steps = self.hc.steps;
        self.hc.budget = (saved_steps + DERIVE_BUDGET).min(STEP_LIMIT);
        // No nested speculation: it would lift the budget.
        self.hc.speculating = true;
        self.hc.derive.deriving = true;
        let res = self.h_explore_derive(
            value,
            root,
            arity,
            dummy_ty,
            &mut slots,
            &mut slot_ids,
            &mut builder,
            0,
        );

        // Zero marks the heap as full (`h_hit_hard_limit`).
        if self.hc.budget != 0 {
            self.hc.budget = saved_budget;
            self.hc.steps = saved_steps;
        }
        self.hc.derive.deriving = saved_deriving;
        self.hc.speculating = saved_spec;
        self.hc.spec_tokens = saved_tokens;
        self.hc.spec_threshold = saved_threshold;
        self.hc.spec_last_step = saved_last;
        #[cfg(any(feature = "profile", feature = "attribution"))]
        {
            self.hc.depth = saved_depth;
        }

        let root_node = match res {
            Ok(Some(n)) => Some(n),
            _ => None,
        };
        let root_node = root_node?;
        if matches!(
            builder.nodes.get(root_node as usize),
            Some(DeriveNode::Leaf { ops_len: 0, .. })
        ) {
            return None;
        }
        let rule = DeriveRule {
            arity: arity as u8,
            root: root_node,
            nodes: builder.nodes,
            branches: builder.branches,
            ops: builder.ops,
            op_args: builder.op_args,
        };
        let rule_idx = self.hc.derive.rules.len();
        self.hc.derive.rules.push(Some(rule));
        hc_count!(Counter::DeriveRules);
        Some(rule_idx)
    }

    fn h_push_leaf(&mut self, r: V, slot_ids: &[u32], builder: &mut RuleBuilder) -> u32 {
        let leaf = self.h_compile_leaf(r, slot_ids, builder);
        let idx = builder.nodes.len() as u32;
        builder.nodes.push(leaf);
        idx
    }

    fn h_compile_leaf(
        &mut self,
        v: V,
        slot_ids: &[u32],
        builder: &mut RuleBuilder,
    ) -> DeriveNode {
        let ops_start = builder.ops.len() as u32;
        let args_base = builder.op_args.len() as u32;
        let mut ctx = CompileCtx {
            val_map: HashMap::default(),
            env_map: HashMap::default(),
            slots: slot_ids,
            ops: Vec::new(),
            op_args: Vec::new(),
            nvregs: 0,
            neregs: 0,
        };
        let Some(out) = self.h_compile_val(v, &mut ctx, 0) else {
            return DeriveNode::Leaf {
                ops_start: 0,
                ops_len: 0,
                out: 0,
            };
        };
        let ops_len = ctx.ops.len();
        if ops_len > MAX_OPS {
            return DeriveNode::Leaf {
                ops_start: 0,
                ops_len: 0,
                out: 0,
            };
        }
        for op in ctx.ops {
            let op = match op {
                TemplateOp::App {
                    dst,
                    head,
                    args_start,
                    args_len,
                } => TemplateOp::App {
                    dst,
                    head,
                    args_start: args_start + args_base,
                    args_len,
                },
                TemplateOp::ConstApp {
                    dst,
                    head,
                    args_start,
                    args_len,
                } => TemplateOp::ConstApp {
                    dst,
                    head,
                    args_start: args_start + args_base,
                    args_len,
                },
                other => other,
            };
            builder.ops.push(op);
        }
        builder.op_args.extend_from_slice(&ctx.op_args);
        DeriveNode::Leaf {
            ops_start,
            ops_len: ops_len as u16,
            out,
        }
    }

    fn h_slot_of_local(slots: &[DSlot], id: u32) -> Option<usize> {
        slots.iter().position(|s| s.local_id == id)
    }

    fn h_resolve_slot(&mut self, slots: &[DSlot], idx: usize, depth: u32) -> R<V> {
        if depth > MAX_SPLITS + 1 {
            stop!();
        }
        let s = slots[idx];
        if s.head == 0 {
            return Ok(s.local);
        }
        let mut args = Vec::with_capacity(s.nchildren);
        for j in 0..s.nchildren {
            args.push(self.h_resolve_slot(slots, s.first_child + j, depth + 1)?);
        }
        Ok(self.h_apps(s.head, &args))
    }

    fn h_find_blocker(&self, mut v: V, slots: &[DSlot]) -> Option<(usize, Blocker)> {
        for _ in 0..8 {
            match self.h_node(v) {
                Val::App(..) => {
                    let head = self.h_head(v);
                    match self.h_node(head) {
                        Val::Const(n, us) => {
                            if self
                                .fast_const(n)
                                .is_some_and(|fc| fc.flags & FLAG_RECURSOR != 0)
                            {
                                let rec = self.recursors.get(&n)?;
                                let major_idx = rec.num_params
                                    + rec.num_motives
                                    + rec.num_minors
                                    + rec.num_indices;
                                let args = self.h_slice(v);
                                if args.len() <= major_idx {
                                    return None;
                                }
                                let major = args[major_idx];
                                if let Val::Local(id, _) = self.h_node(major)
                                    && let Some(slot) = Self::h_slot_of_local(slots, id)
                                {
                                    return Some((
                                        slot,
                                        Blocker::Rec {
                                            rec_name: n,
                                            rec_levels: us,
                                        },
                                    ));
                                }
                                v = major;
                                continue;
                            }
                            return None;
                        }
                        Val::Proj(..) => {
                            v = head;
                            continue;
                        }
                        _ => return None,
                    }
                }
                Val::Proj(_, _, x) => {
                    v = x;
                    continue;
                }
                _ => return None,
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn h_explore_derive(
        &mut self,
        value: ExprId,
        root: Env,
        arity: usize,
        dummy_ty: V,
        slots: &mut Vec<DSlot>,
        slot_ids: &mut Vec<u32>,
        builder: &mut RuleBuilder,
        depth: u32,
    ) -> R<Option<u32>> {
        if builder.nodes.len() >= MAX_NODES {
            return Ok(None);
        }
        let mut args = Vec::with_capacity(arity);
        for i in 0..arity {
            args.push(self.h_resolve_slot(slots, i, 0)?);
        }
        let v = self.h_apply_source(value, root, &args)?;
        let r = self.h_whnf(v)?;

        let split = if depth < MAX_SPLITS {
            self.h_find_blocker(r, slots)
        } else {
            None
        };
        let Some((slot_idx, Blocker::Rec { rec_name, rec_levels })) = split else {
            return Ok(Some(self.h_push_leaf(r, slot_ids, builder)));
        };

        let ctor_names: Vec<Name> = match self.recursors.get(&rec_name) {
            Some(rec) if !rec.rules.is_empty() && rec.rules.len() <= MAX_CTORS => {
                rec.rules.iter().map(|&(name, _, _)| name).collect()
            }
            _ => return Ok(Some(self.h_push_leaf(r, slot_ids, builder))),
        };
        let mut ctors = Vec::with_capacity(ctor_names.len());
        let mut induct = None;
        for ctor_name in ctor_names {
            let Some(c) = self.h_ctor(ctor_name) else {
                return Ok(Some(self.h_push_leaf(r, slot_ids, builder)));
            };
            if induct.is_none() {
                induct = Some(c.induct);
            }
            ctors.push((ctor_name, c.params as usize + c.fields as usize));
        }
        let Some(induct) = induct else {
            return Ok(Some(self.h_push_leaf(r, slot_ids, builder)));
        };
        let ind_nlevels = self
            .fast_const(induct)
            .map(|fc| fc.params.len())
            .unwrap_or(0);
        let rec_ls = rec_levels.as_slice();
        let (ctor_levels, branch_levels) = if rec_ls.len() == ind_nlevels {
            (rec_levels, rec_levels)
        } else if rec_ls.len() == ind_nlevels + 1 {
            let cl = Levels::from_univs(&rec_ls[1..]);
            (cl, cl)
        } else {
            return Ok(Some(self.h_push_leaf(r, slot_ids, builder)));
        };

        let mut local_branches = Vec::with_capacity(ctors.len());
        for (ctor_name, nargs) in ctors {
            if slots.len() + nargs > MAX_SLOTS {
                return Ok(None);
            }
            let k = slots.len();
            for _ in 0..nargs {
                let v = self.h_local(dummy_ty);
                let Val::Local(id, _) = self.h_node(v) else {
                    return Ok(None);
                };
                slot_ids.push(id);
                slots.push(DSlot {
                    local: v,
                    local_id: id,
                    head: 0,
                    first_child: 0,
                    nchildren: 0,
                });
            }
            let ctor_head = self.h_v_const(ctor_name, ctor_levels);
            slots[slot_idx].head = ctor_head;
            slots[slot_idx].first_child = k;
            slots[slot_idx].nchildren = nargs;

            let child = self.h_explore_derive(
                value,
                root,
                arity,
                dummy_ty,
                slots,
                slot_ids,
                builder,
                depth + 1,
            )?;

            slots[slot_idx].head = 0;
            slots[slot_idx].first_child = 0;
            slots[slot_idx].nchildren = 0;
            slots.truncate(k);
            slot_ids.truncate(k);

            let Some(child) = child else {
                return Ok(None);
            };
            local_branches.push(DeriveBranch {
                ctor: ctor_name,
                levels: branch_levels,
                nargs: nargs as u16,
                node: child,
            });
        }
        let branch_start = builder.branches.len() as u32;
        let branch_len = local_branches.len() as u16;
        builder.branches.extend(local_branches);
        let idx = builder.nodes.len() as u32;
        builder.nodes.push(DeriveNode::Split {
            slot: slot_idx as u16,
            branch_start,
            branch_len,
        });
        Ok(Some(idx))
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
                let head_is_const =
                    matches!(self.h_node(f), Val::Const(..)) && (f & heap::TIER1_VAL) == 0;
                let head = if head_is_const {
                    0
                } else {
                    self.h_compile_val(f, ctx, depth + 1)?
                };
                let len = len as usize;
                let mut inline = [0u8; 16];
                let mut spill = Vec::new();
                let regs: &mut [u8] = if len <= inline.len() {
                    &mut inline[..len]
                } else {
                    spill.resize(len, 0);
                    &mut spill
                };
                for i in 0..len {
                    let a = self.h_slice(v)[i];
                    regs[i] = self.h_compile_val(a, ctx, depth + 1)?;
                }
                let dst = ctx.vreg()?;
                let args_start = ctx.op_args.len() as u32;
                for &r in regs.iter() {
                    ctx.op_args.push(r);
                }
                if head_is_const {
                    ctx.ops.push(TemplateOp::ConstApp {
                        dst,
                        head: f,
                        args_start,
                        args_len: len as u16,
                    });
                } else {
                    ctx.ops.push(TemplateOp::App {
                        dst,
                        head,
                        args_start,
                        args_len: len as u16,
                    });
                }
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
                // Rules outlive a worker's arena overlay.
                if s.0 & ABS != 0 || s.0 > self.hc.overlay_floor {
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
        let mut stack = [0u32; MAX_CLOSED_NODES];
        let mut seen = [0u32; MAX_CLOSED_NODES];
        let mut sp = 1usize;
        let mut sn = 0usize;
        stack[0] = v;
        while sp > 0 {
            sp -= 1;
            let x = stack[sp];
            if seen[..sn].contains(&x) {
                continue;
            }
            if sn >= MAX_CLOSED_NODES {
                return false;
            }
            seen[sn] = x;
            sn += 1;
            match self.h_node(x) {
                Val::Local(..) => return false,
                Val::Const(..)
                | Val::Sort(..)
                | Val::Nat(..)
                | Val::Str(..)
                | Val::ByteArray(..) => {}
                Val::App(f, _, _) => {
                    if sp >= MAX_CLOSED_NODES {
                        return false;
                    }
                    stack[sp] = f;
                    sp += 1;
                    for &a in self.h_slice(x) {
                        if sp >= MAX_CLOSED_NODES {
                            return false;
                        }
                        stack[sp] = a;
                        sp += 1;
                    }
                }
                Val::Proj(_, _, y) => {
                    if sp >= MAX_CLOSED_NODES {
                        return false;
                    }
                    stack[sp] = y;
                    sp += 1;
                }
                Val::Let(a, b, c) => {
                    if sp + 3 > MAX_CLOSED_NODES {
                        return false;
                    }
                    stack[sp] = a;
                    stack[sp + 1] = b;
                    stack[sp + 2] = c;
                    sp += 3;
                }
                Val::Pi(..) | Val::Lam(..) => return false,
            }
        }
        true
    }

    /// Reduce a template projection when its source is already a constructor.
    fn h_template_proj(&mut self, name: Name, idx: u32, src: V) -> V {
        let field = if let Val::App(..) = self.h_node(src) {
            let head = self.h_head(src);
            if let Val::Const(k, _) = self.h_node(head) {
                if let Some(c) = self.h_ctor(k) {
                    let total = (c.params + c.fields) as usize;
                    let at = (c.params + idx) as usize;
                    if c.induct == name
                        && self.h_slice(src).len() == total
                        && at < total
                    {
                        Some(self.h_slice(src)[at])
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        match field {
            Some(f) => f,
            None => self.h_v(Val::Proj(name, idx, src)),
        }
    }

    fn h_fire_derive_rule(&mut self, rule_idx: usize, xs: &[V], jump: bool) -> R<Option<V>> {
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
        let result = (|| -> R<Option<V>> {
            let mut env_slots = [0u32; MAX_SLOTS];
            let mut slot_len = arity;
            env_slots[..arity].copy_from_slice(&xs[..arity]);
            let mut node_idx = rule.root;
            loop {
                let node = *rule.nodes.get(node_idx as usize).ok_or(Stop)?;
                match node {
                    DeriveNode::Leaf {
                        ops_start,
                        ops_len,
                        out,
                    } => {
                        if ops_len == 0 {
                            return Ok(None);
                        }
                        // Conversion does not take a jump into a recursor
                        // (`h_delta_inner`): do not build one for it.
                        if !jump
                            && let Some(&TemplateOp::ConstApp { head, .. }) =
                                rule.ops.get(ops_start as usize + ops_len as usize - 1)
                            && let Val::Const(n, _) = self.h_node(head)
                            && self.recursors.contains_key(&n)
                        {
                            return Ok(None);
                        }
                        let mut vregs = [0u32; 256];
                        let mut eregs = [0u32; 128];
                        for &op in &rule.ops
                            [ops_start as usize..ops_start as usize + ops_len as usize]
                        {
                            match op {
                                TemplateOp::Const { dst, val } => vregs[dst as usize] = val,
                                TemplateOp::Slot { dst, slot } => {
                                    vregs[dst as usize] = env_slots[slot as usize];
                                }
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
                                    vregs[dst as usize] =
                                        self.h_apps(vregs[head as usize], args.as_slice());
                                }
                                TemplateOp::ConstApp {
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
                                    vregs[dst as usize] = self.h_apps(head, args.as_slice());
                                }
                                TemplateOp::Proj { dst, src, name, idx } => {
                                    vregs[dst as usize] =
                                        self.h_template_proj(name, idx, vregs[src as usize]);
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
                        let out = vregs[out as usize];
                        let result = if xs.len() > arity {
                            self.h_apps(out, &xs[arity..])
                        } else {
                            out
                        };
                        return Ok(Some(result));
                    }
                    DeriveNode::Split {
                        slot,
                        branch_start,
                        branch_len,
                    } => {
                        let w = self.h_whnf(env_slots[slot as usize])?;
                        let branches = &rule.branches[branch_start as usize
                            ..branch_start as usize + branch_len as usize];
                        let mut chosen: Option<DeriveBranch> = None;
                        let mut nat_succ = false;
                        let mut nat_pred = 0u32;
                        let mut app_args_len = 0usize;
                        match self.h_node(w) {
                            Val::Nat(n) => {
                                let (target, nargs) = if n.is_zero() {
                                    (NAT_ZERO, 0usize)
                                } else {
                                    (NAT_SUCC, 1usize)
                                };
                                for &br in branches {
                                    if br.ctor.as_str() == target
                                        && br.nargs as usize == nargs
                                    {
                                        chosen = Some(br);
                                        if nargs == 1 {
                                            nat_succ = true;
                                            nat_pred = self.h_v(Val::Nat(n.pred()));
                                        }
                                        break;
                                    }
                                }
                            }
                            Val::App(..) => {
                                let head = self.h_head(w);
                                if let Val::Const(ctor, levels) = self.h_node(head) {
                                    let nargs = self.h_slice(w).len();
                                    for &br in branches {
                                        if br.ctor == ctor
                                            && br.nargs as usize == nargs
                                            && br.levels.raw() == levels.raw()
                                        {
                                            chosen = Some(br);
                                            app_args_len = nargs;
                                            break;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        let Some(br) = chosen else {
                            return Ok(None);
                        };
                        if nat_succ {
                            if slot_len >= MAX_SLOTS {
                                return Ok(None);
                            }
                            env_slots[slot_len] = nat_pred;
                            slot_len += 1;
                        } else if app_args_len != 0 {
                            let args = self.h_slice(w);
                            if slot_len + args.len() > MAX_SLOTS {
                                return Ok(None);
                            }
                            env_slots[slot_len..slot_len + args.len()].copy_from_slice(args);
                            slot_len += args.len();
                        }
                        node_idx = br.node;
                    }
                }
            }
        })();
        if self.hc.derive.generation == generation
            && let Some(slot) = self.hc.derive.rules.get_mut(rule_idx)
        {
            *slot = Some(rule);
        }
        self.h_finish();
        result
    }
}
