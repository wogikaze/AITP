//! The kernel's side of runtime diagnostics (see `crate::diag`): state the
//! monitor cannot read itself (expressions, caches, repeated work), gathered
//! on the kernel thread when the monitor asks for a snapshot.

use super::Kernel;
use crate::{
    arena::expr::{ExprId, Node},
    diag::{self, Phase},
    hash::HashMap,
};

/// Distinct (phase, expression, expression) keys counted per declaration.
const REPEAT_KEYS: usize = 1 << 16;
/// Frames shown from the bottom (`AITP_DIAG_FRAMES`, default 16) and the
/// top of the phase stack.
fn outer_frames() -> usize {
    static FRAMES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *FRAMES.get_or_init(|| {
        std::env::var("AITP_DIAG_FRAMES")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(16)
    })
}
const INNER_FRAMES: usize = 6;
/// Nodes visited when measuring an expression for a snapshot.
const MEASURE_LIMIT: usize = 20_000;

#[derive(Default)]
pub(crate) struct Repeats(HashMap<(u8, u32, u32), u32>);

impl Kernel {
    /// Called from `tick` while diagnostics poll the kernel.
    #[cold]
    pub(super) fn diag_tick(&mut self, depth: usize) {
        // Publishing on every tick would cost more than the work it reports.
        self.diag_ticks = self.diag_ticks.wrapping_add(1);
        if !self.diag_ticks.is_multiple_of(256) {
            return;
        }
        if diag::publish_tick(depth, self.arena.checkpoint()) {
            self.diag_snapshot(depth);
        }
    }

    /// Count work on the same expressions within a declaration.
    #[inline]
    pub(super) fn diag_repeat(&mut self, phase: Phase, a: ExprId, b: Option<ExprId>) {
        if !diag::detailed() {
            return;
        }
        let key = (phase as u8, a.raw(), b.map_or(0, ExprId::raw));
        let repeats = &mut self.diag_repeats.0;
        if let Some(count) = repeats.get_mut(&key) {
            *count += 1;
        } else if repeats.len() < REPEAT_KEYS {
            repeats.insert(key, 1);
        }
    }

    /// A snapshot where the recursion limit is hit, before the stack unwinds
    /// (once per declaration).
    #[cold]
    pub(super) fn diag_limit_snapshot(&mut self, depth: usize) {
        if !self.diag_limit_reported {
            self.diag_limit_reported = true;
            eprintln!("[aitp] recursion limit reached at depth {depth}");
            self.diag_snapshot(depth);
        }
    }

    pub(super) fn diag_reset(&mut self) {
        self.diag_limit_reported = false;
        if !self.diag_repeats.0.is_empty() {
            self.diag_repeats.0 = HashMap::default();
        }
    }

    fn diag_snapshot(&mut self, depth: usize) {
        diag::snapshot_taken();
        let (stack_depth, frames) = diag::frames();
        let mut stack = Vec::new();
        let mut lines = Vec::new();
        // The outermost frames show where the work started, the innermost
        // where it is now.
        let kept = frames.iter().flatten().copied().collect::<Vec<_>>();
        let outer = kept.len().min(outer_frames());
        let inner = kept.len().saturating_sub(outer).min(INNER_FRAMES);
        let mut selected = kept[..outer].to_vec();
        selected.extend_from_slice(&kept[kept.len() - inner..]);
        let describe = |kernel: &Self, raw: u32| {
            ExprId::from_raw(raw)
                .filter(|id| id.raw() as usize <= kernel.arena.checkpoint())
                .map(|id| kernel.describe(id))
        };
        let mut innermost = Vec::new();
        for (d, phase, expr, other) in selected {
            innermost.push((d, phase, describe(self, expr), describe(self, other)));
        }
        let mut previous = None;
        for (d, phase, expr, other) in innermost.iter() {
            if previous.is_some_and(|p: usize| *d > p + 1) {
                lines.push("    …".to_string());
            }
            previous = Some(*d);
            let name = diag::PHASE_NAMES[*phase as usize];
            let mut line = format!("    #{d} {name}");
            if let Some(expr) = expr {
                line += &format!(" {}", expr.0);
            }
            if let Some(other) = other {
                line += &format!(" =?= {}", other.0);
            }
            // `AITP_DIAG_SHOW=<depth>` renders the expressions of that frame.
            if show_frame() == Some(*d) {
                for value in [expr, other].into_iter().flatten() {
                    if let Some(id) = value.1["id"].as_u64().and_then(|raw| ExprId::from_raw(raw as u32)) {
                        line += &format!("\n      #{} = {}", id.raw(), self.render(id, &mut render_budget()));
                    }
                }
            }
            lines.push(line);
            stack.push(serde_json::json!({
                "depth": d, "phase": name,
                "expr": expr.as_ref().map(|e| e.1.clone()),
                "other": other.as_ref().map(|e| e.1.clone()),
            }));
        }
        let mut repeats = self
            .diag_repeats
            .0
            .iter()
            .filter(|(_, count)| **count > 1)
            .map(|(key, count)| (*count, *key))
            .collect::<Vec<_>>();
        repeats.sort_by(|a, b| b.0.cmp(&a.0));
        repeats.truncate(5);
        let mut repeat_lines = Vec::new();
        let repeats = repeats
            .into_iter()
            .map(|(count, (phase, a, b))| {
                let phase = diag::PHASE_NAMES[phase as usize];
                let a = ExprId::from_raw(a).map(|id| self.describe(id));
                let b = ExprId::from_raw(b).filter(|_| b != 0).map(|id| self.describe(id));
                let mut line = format!("    repeated {phase} ×{count}:");
                if let Some(a) = &a {
                    line += &format!(" {}", a.0);
                }
                if let Some(b) = &b {
                    line += &format!(" =?= {}", b.0);
                }
                for raw in [a.as_ref().map(|e| e.1["id"].as_u64()), b.as_ref().map(|e| e.1["id"].as_u64())]
                    .into_iter()
                    .flatten()
                    .flatten()
                {
                    if let Some(id) = ExprId::from_raw(raw as u32) {
                        line += &format!("\n      #{raw} = {}", self.render(id, &mut render_budget()));
                    }
                }
                repeat_lines.push(line);
                serde_json::json!({"phase": phase, "count": count,
                    "expr": a.map(|e| e.1), "other": b.map(|e| e.1)})
            })
            .collect::<Vec<_>>();
        let caches = serde_json::json!({
            "whnf": self.whnf_cache.len(), "whnf_core": self.cheap_whnf_cache.len(),
            "whnf_core_major": self.core_whnf_cache.len(), "defeq": self.defeq_cache.len(),
            "infer": self.infer_cache.len(),
            "instantiate": self.instantiate_cache.len(), "lift": self.lift_cache.len(),
            "materialize": self.materialize_cache.len(), "native": self.native_cache.len(),
            "locals": self.locals.len(), "repeat_keys": self.diag_repeats.0.len(),
        });
        eprintln!(
            "[aitp kernel] recursion depth {depth}, phase depth {stack_depth}, fuel left {}, arena {} nodes",
            self.fuel,
            self.arena.checkpoint()
        );
        for line in &lines {
            eprintln!("{line}");
        }
        for line in &repeat_lines {
            eprintln!("{line}");
        }
        eprintln!("    caches: {caches}");
        diag::log(serde_json::json!({
            "event": "snapshot", "recursion_depth": depth, "stack_depth": stack_depth,
            "fuel": self.fuel, "arena_nodes": self.arena.checkpoint(), "innermost": stack,
            "repeats": repeats, "caches": caches,
        }));
    }

    /// A short description of an expression, computed with bounded work:
    /// kind, head constant, number of distinct nodes and depth.
    fn describe(&self, id: ExprId) -> (String, serde_json::Value) {
        let kind = match &self.arena.get(id) {
            Node::Bvar(_) => "bvar",
            Node::Local(_) => "local",
            Node::ErasedProof => "erased_proof",
            Node::Nat(_) => "nat",
            Node::String(_) => "string",
            Node::ByteArray(_) => "byte_array",
            Node::Sort(_) => "sort",
            Node::Const(..) => "const",
            Node::App(..) => "app",
            Node::Lam(..) => "lam",
            Node::Pi(..) => "pi",
            Node::Let(..) => "let",
            Node::Proj(..) => "proj",
        };
        let (head, arity) = self.arena.application_shape(id);
        let head = match &self.arena.get(head) {
            Node::Const(name, _) => diag::demangle(name.as_str()),
            Node::Proj(name, index, _) => format!("{}.{index}", diag::demangle(name.as_str())),
            Node::Local(index) => format!("local {index}"),
            Node::Bvar(index) => format!("#{index}"),
            _ => kind.to_string(),
        };
        let (size, depth, complete) = self.measure(id);
        let bound = if complete { "" } else { ">=" };
        let text = format!(
            "#{} {kind} {head}/{arity} (size {bound}{size}, depth {bound}{depth})",
            id.raw()
        );
        let json = serde_json::json!({
            "id": id.raw(), "kind": kind, "head": head, "args": arity,
            "size": size, "depth": depth, "complete": complete,
        });
        (text, json)
    }

    /// A rendering of at most `budget` nodes, for error messages.
    pub(super) fn render_bounded(&self, id: ExprId, budget: usize) -> String {
        self.render(id, &mut { budget })
    }

    /// A bounded rendering of an expression: at most `budget` nodes are
    /// printed, the rest elided as `…`.
    fn render(&self, id: ExprId, budget: &mut usize) -> String {
        if *budget == 0 {
            return "…".into();
        }
        *budget -= 1;
        match &self.arena.get(id) {
            Node::Bvar(i) => format!("#{i}"),
            Node::Local(i) => format!("x{i}"),
            Node::ErasedProof => "⟨proof⟩".into(),
            Node::Nat(n) => n.to_string(),
            Node::String(s) => format!("{:?}", s.chars().take(20).collect::<String>()),
            Node::ByteArray(b) => format!("b\"[{} bytes]\"", b.as_bytes().len()),
            Node::Sort(_) => "Sort".into(),
            Node::Const(name, _) => diag::demangle(name.as_str()),
            Node::App(..) => {
                let mut args = Vec::new();
                let mut head = id;
                while let Node::App(fun, arg) = self.arena.get(head) {
                    args.push(arg);
                    head = fun;
                }
                args.reverse();
                let mut out = format!("({}", self.render(head, budget));
                for arg in args {
                    out += " ";
                    out += &self.render(arg, budget);
                }
                out + ")"
            }
            Node::Lam(ty, body) => format!(
                "(fun {} => {})",
                self.render(*ty, budget),
                self.render(*body, budget)
            ),
            Node::Pi(ty, body) => format!(
                "({} → {})",
                self.render(*ty, budget),
                self.render(*body, budget)
            ),
            Node::Let(ty, value, body) => format!(
                "(let {} := {}; {})",
                self.render(*ty, budget),
                self.render(*value, budget),
                self.render(*body, budget)
            ),
            Node::Proj(name, index, value) => format!(
                "{}.{}#{index}",
                self.render(*value, budget),
                diag::demangle(name.as_str())
            ),
        }
    }

    /// Distinct nodes and depth of an expression's DAG, visiting at most
    /// `MEASURE_LIMIT` nodes.
    fn measure(&self, root: ExprId) -> (usize, usize, bool) {
        let mut depth_of: HashMap<ExprId, usize> = HashMap::default();
        let mut pending = vec![(root, false)];
        let mut complete = true;
        while let Some((id, expanded)) = pending.pop() {
            if depth_of.contains_key(&id) {
                continue;
            }
            let children = match self.arena.get(id) {
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => vec![a, b],
                Node::Let(a, b, c) => vec![a, b, c],
                Node::Proj(_, _, v) => vec![v],
                _ => Vec::new(),
            };
            if expanded {
                let depth = 1 + children
                    .iter()
                    .map(|c| depth_of.get(c).copied().unwrap_or(0))
                    .max()
                    .unwrap_or(0);
                depth_of.insert(id, depth);
                continue;
            }
            if depth_of.len() + pending.len() >= MEASURE_LIMIT {
                complete = false;
                depth_of.insert(id, 1);
                continue;
            }
            pending.push((id, true));
            for child in children {
                if !depth_of.contains_key(&child) {
                    pending.push((child, false));
                }
            }
        }
        (
            depth_of.len(),
            depth_of.get(&root).copied().unwrap_or(1),
            complete,
        )
    }
}

/// Nodes printed per expression in snapshots (`AITP_DIAG_RENDER`, default 60).
fn render_budget() -> usize {
    static BUDGET: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BUDGET.get_or_init(|| {
        std::env::var("AITP_DIAG_RENDER")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(60)
    })
}

fn show_frame() -> Option<usize> {
    static SHOW: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *SHOW.get_or_init(|| std::env::var("AITP_DIAG_SHOW").ok().and_then(|value| value.parse().ok()))
}
