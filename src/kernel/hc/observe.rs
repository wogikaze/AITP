//! Hooks only compiled into the attribution build.
use super::*;
use serde_json::{Value, json};

fn tag(v: Val) -> &'static str {
    match v {
        Sort(_) => "sort", Local(..) => "local", Const(..) => "const",
        App(..) => "app", Pi(..) => "pi", Lam(..) => "lam",
        Let(..) => "let", Proj(..) => "proj", Nat(_) => "nat", Str(_) => "str",
    }
}

pub(super) fn created(v: Val) {
    attr::hist("val", || tag(v));
}

fn table<T>(len: usize, slots: &[T]) -> Value {
    let bytes = std::mem::size_of_val(slots);
    let mut row = json!({"len":len, "capacity":slots.len(), "payload_bytes":bytes});
    row["load_factor"] = json!((!slots.is_empty()).then(|| len as f64 / slots.len() as f64));
    crate::residency::describe(&mut row, slots.as_ptr() as usize, bytes);
    row
}

use crate::attribution::vector as vec_table;

fn map<K, T>(m: &HashMap<K, T>) -> Value {
    let mut row = json!({"len":m.len(), "capacity":m.capacity(),
                         "payload_bytes":m.capacity() * size_of::<(K,T)>()});
    row["load_factor"] = json!((m.capacity() != 0).then(|| m.len() as f64 / m.capacity() as f64));
    if m.buckets.address != 0 {
        crate::residency::describe(&mut row, m.buckets.address, m.buckets.bytes);
    }
    row
}

impl Hc {
    pub(super) fn tables(&self) -> Value {
        let h = &*self.heap;
        let n = h.values() as usize;
        let rows = h.row_count() as usize;
        let raw = |len: usize, size: usize, ptr: usize| {
            let mut row = json!({"len":len, "payload_bytes":len * size});
            crate::residency::describe(&mut row, ptr, len * size);
            row
        };
        let mut tables = json!({
            "generation":h.generation, "shared":self.shared,
            "val":raw(n, size_of::<PackedVal>(), self.val as usize),
            "memo":raw(n, size_of::<Memo>(), self.memo as usize),
            "args":raw(h.args_count() as usize, 4, self.args as usize),
            "env":raw(rows, size_of::<Binding>(), self.env as usize),
            "eval":table::<(u64,V,u32)>(self.eval.used, &self.eval.slots),
            "free":vec_table(&self.free),
            "replaced":table::<ReplaceSlot>(self.replaced.used, &self.replaced.slots),
            "equal":table::<EqSet>(self.equal.used, &self.equal.sets),
            "checked_binders":table::<(V,V,u32)>(self.checked_binders.used, &self.checked_binders.slots),
            "univ":table::<(u64,u32,u32)>(self.univ_done.used, &self.univ_done.slots),
            "levels":table::<(u64,u32,u32)>(self.levels_done.used, &self.levels_done.slots),
            "univ_eq":table::<(u64,u32,u32)>(self.univ_eq.used, &self.univ_eq.slots),
            "subs":table::<(u64,u32,u32)>(self.subs.used, &self.subs.slots),
            "ctors":map(&self.ctors), "canon":vec_table(&self.canon)
        });
        if attr::detailed() && crate::residency::sampling() {
            let mut c = [0usize; 4];
            // SAFETY: the first `n` entries were written (or are zero).
            for m in unsafe { std::slice::from_raw_parts(self.memo, n) } {
                let words = [m.ty.load(Relaxed), m.core.load(Relaxed) & !SIDE,
                             m.delta.load(Relaxed) & !SIDE, m.top.load(Relaxed)];
                for (i, v) in words.into_iter().enumerate() {
                    c[i] += usize::from(v != 0);
                }
            }
            tables["memo"]["nonzero"] = json!({"ty":c[0], "core":c[1], "delta":c[2], "top":c[3]});
        }
        tables
    }
}

impl Kernel {
    pub(crate) fn profile_tables(&self) -> Value {
        let mut tables = self.hc.tables();
        tables["arena"] = self.arena.profile_memory();
        tables
    }

    pub(crate) fn profile_reader(&self) {
        if !attr::enabled() { return; }
        crate::residency::at_boundary(true, || attr::memory(json!({
            "event":"loaded", "arena":self.arena.profile_memory(), "slabs":self.arena.profile_slabs(),
            "susz":self.susz_ctx.as_ref().map(|ctx| ctx.profile_memory()),
            "ndjson":self.ndjson_ctx.as_ref().map(|ctx| ctx.profile_memory()),
        })));
    }

    pub(super) fn head_label(&self, v: V) -> &'static str {
        match self.h_node(self.h_head(v)) {
            Const(n, _) => n.as_str(),
            t => tag(t),
        }
    }

    pub(super) fn decision(&self, a: V, b: Option<V>, side: &str, reason: &str, result: &str) {
        attr::trace(|| json!({
            "event":if b.is_some() {"conv"} else {"whnf"},
            "step":self.hc.steps, "depth":self.hc.depth, "budget":self.hc.budget,
            "a_head":self.head_label(a), "b_head":b.map(|v| self.head_label(v)),
            "height":[self.h_delta_height(a), b.and_then(|v| self.h_delta_height(v))],
            "unfold_side":side, "reason":reason, "result":result,
        }));
    }
}
