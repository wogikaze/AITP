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

fn table<T>(len: usize, capacity: usize) -> Value {
    json!({"len":len, "capacity":capacity, "payload_bytes":capacity * size_of::<T>()})
}

use crate::attribution::vector as vec_table;

fn map<K, T>(m: &HashMap<K, T>) -> Value {
    // std exposes usable capacity, not bucket count or probe length.
    table::<(K, T)>(m.len(), m.capacity())
}

impl Hc {
    pub(super) fn tables(&self) -> Value {
        json!({
            "val":vec_table(&self.val.0), "memo":vec_table(&self.memo.0),
            "args":vec_table(&self.args), "env":vec_table(&self.env.0),
            "ids":table::<u64>(self.val.len().saturating_sub(1), self.ids.entries.len()),
            "eids":table::<u32>(self.eids.used, self.eids.entries.len()),
            "eval":table::<(u64,V)>(self.eval.used, self.eval.slots.len()),
            "wh":table::<u64>(self.wh.len, self.wh.entries.len()),
            "origin":table::<u64>(self.origin.len, self.origin.entries.len()),
            "free":vec_table(&self.free), "replaced":map(&self.replaced),
            "equal":map(&self.equal), "checked_binders":map(&self.checked_binders),
            "univ":map(&self.univ_done), "levels":map(&self.levels_done),
            "univ_eq":map(&self.univ_eq), "subs":vec_table(&self.subs),
            "subs_map":map(&self.subs_map), "roots":vec_table(&self.roots),
            "ctors":map(&self.ctors), "canon":vec_table(&self.canon)
        })
    }
}

impl Kernel {
    pub(crate) fn profile_tables(&self) -> Value {
        let mut tables = self.hc.tables();
        tables["arena"] = self.arena.profile_memory();
        tables
    }

    pub(crate) fn profile_reader(&self) {
        attr::memory(json!({
            "event":"loaded", "arena":self.arena.profile_memory(),
            "susz":self.susz_ctx.as_ref().map(|ctx| ctx.profile_memory()),
            "ndjson":self.ndjson_ctx.as_ref().map(|ctx| ctx.profile_memory()),
        }));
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
