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
        let mut tables = json!({
            "val":vec_table(&self.val.0), "memo":vec_table(&self.memo.0),
            "args":vec_table(&self.args), "env":vec_table(&self.env.0),
            "ids":table::<u64>(self.val.len().saturating_sub(1), &self.ids.entries),
            "eids":table::<u32>(self.eids.used, &self.eids.entries),
            "eval":table::<(u64,V)>(self.eval.used, &self.eval.slots),
            "wh":table::<u64>(self.wh.len, &self.wh.entries),
            "origin":table::<u64>(self.origin.len, &self.origin.entries),
            "free":vec_table(&self.free), "replaced":map(&self.replaced),
            "equal":map(&self.equal), "checked_binders":map(&self.checked_binders),
            "univ":map(&self.univ_done), "levels":map(&self.levels_done),
            "univ_eq":map(&self.univ_eq), "subs":vec_table(&self.subs),
            "subs_map":map(&self.subs_map), "roots":vec_table(&self.roots),
            "ctors":map(&self.ctors), "canon":vec_table(&self.canon)
        });
        if attr::detailed() && crate::residency::sampling() {
            let mut n = [0usize; 4];
            for m in self.memo.iter() {
                for (i, v) in [m.ty, m.core & !SIDE, m.delta & !SIDE, m.top].into_iter().enumerate() {
                    n[i] += usize::from(v != 0);
                }
            }
            tables["memo"]["nonzero"] = json!({"ty":n[0], "core":n[1], "delta":n[2],
                "top":n[3], "wh":self.wh.len, "origin":self.origin.len});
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
