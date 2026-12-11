//! Susz 1 binary input: decode with the reference `susz` reader and replay
//! each record into the kernel through the lean4export NDJSON handler
//! (`Export::record`), so both formats share one checking path.

use crate::{
    error::{Error, Result},
    kernel::Kernel,
    reader::export::Export,
};
use serde_json::{json, Value};
use susz::read::{decode, BlockRef, Component, Decl, Expr, Head, Hints, Level, Ref, Stop, Visit};

/// Little-endian base-256 bytes (minimal, as in a Susz `nat`) to decimal.
fn nat_decimal(bytes: &[u8]) -> String {
    // Limbs are base 1e9, little-endian.
    let mut limbs: Vec<u32> = vec![0];
    for &b in bytes.iter().rev() {
        let mut carry = b as u64;
        for limb in limbs.iter_mut() {
            let v = *limb as u64 * 256 + carry;
            *limb = (v % 1_000_000_000) as u32;
            carry = v / 1_000_000_000;
        }
        while carry > 0 {
            limbs.push((carry % 1_000_000_000) as u32);
            carry /= 1_000_000_000;
        }
    }
    let mut out = limbs.last().unwrap_or(&0).to_string();
    for limb in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{limb:09}"));
    }
    out
}

fn binder_name(binder: u8) -> Result<&'static str> {
    match binder {
        0 => Ok("default"),
        1 => Ok("implicit"),
        2 => Ok("strictImplicit"),
        3 => Ok("instImplicit"),
        _ => Err(Error::new("invalid binder info in Susz record".into())),
    }
}

struct SuszVisit<'k> {
    export: Export,
    kernel: &'k mut Kernel,
    threads: usize,
    skip_checks: bool,
    /// Next NDJSON expression id for block expressions (after all MAIN ids).
    next_expr_id: u32,
    block_base: u32,
    last_block_value: Option<u32>,
    count: usize,
}

impl SuszVisit<'_> {
    fn record(&mut self, value: Value) -> Result<bool> {
        match self.export.record(self.kernel, value) {
            Ok(added) => Ok(added),
            Err(err) => Err(self.fail_deferred(err)),
        }
    }

    /// Mirror the NDJSON scheduler: a deferred declaration read earlier may
    /// fail first, so check the queued tasks before reporting this error.
    fn fail_deferred(&mut self, err: Error) -> Error {
        if self.skip_checks {
            return err;
        }
        let tasks = self.kernel.take_tasks();
        crate::scheduler::check_parallel(self.kernel, tasks, self.threads).unwrap_or(err)
    }

    fn ref_id(&self, r: Ref) -> u32 {
        match r {
            Ref::Main(id) => id,
            Ref::Block(k) => self.block_base + k,
        }
    }

    fn expr_json(&self, id: u32, expr: &Expr) -> Result<Value> {
        Ok(match expr {
            Expr::BVar(n) => json!({"ie": id, "bvar": n}),
            Expr::Sort(l) => json!({"ie": id, "sort": l}),
            Expr::Const(n, us) => {
                json!({"ie": id, "const": {"name": n, "us": us.to_vec()}})
            }
            Expr::App(f, a) => {
                json!({"ie": id, "app": {"fn": self.ref_id(*f), "arg": self.ref_id(*a)}})
            }
            Expr::Lam(binder, n, t, b) => json!({"ie": id, "lam": {
                "name": n, "type": self.ref_id(*t), "body": self.ref_id(*b),
                "binderInfo": binder_name(*binder)?}}),
            Expr::Pi(binder, n, t, b) => json!({"ie": id, "forallE": {
                "name": n, "type": self.ref_id(*t), "body": self.ref_id(*b),
                "binderInfo": binder_name(*binder)?}}),
            Expr::Let(n, t, v, b) => json!({"ie": id, "letE": {
                "name": n, "type": self.ref_id(*t), "value": self.ref_id(*v),
                "body": self.ref_id(*b), "nondep": false}}),
            Expr::Nat(bytes) => json!({"ie": id, "natVal": nat_decimal(bytes)}),
            Expr::Str(s) => json!({"ie": id, "strVal": s}),
            Expr::Proj(n, idx, r) => json!({"ie": id, "proj": {
                "typeName": n, "idx": idx, "struct": self.ref_id(*r)}}),
        })
    }

    fn head_fields(&self, head: &Head) -> (u32, Vec<u32>, u32) {
        (head.name, head.params.to_vec(), head.ty)
    }

    fn decl_json(&self, decl: &Decl) -> Result<Value> {
        Ok(match decl {
            Decl::Axiom { head, is_unsafe } => {
                let (name, params, ty) = self.head_fields(head);
                json!({"axiom": {"name": name, "levelParams": params, "type": ty,
                    "isUnsafe": is_unsafe}})
            }
            Decl::Defn {
                head,
                value,
                hints,
                safety,
                all,
            } => {
                let (name, params, ty) = self.head_fields(head);
                let hints = match hints {
                    Hints::Opaque => json!("opaque"),
                    Hints::Abbrev => json!("abbrev"),
                    Hints::Regular(h) => json!({"regular": h}),
                };
                let safety = match safety {
                    0 => "safe",
                    1 => "unsafe",
                    2 => "partial",
                    other => {
                        return Err(Error::new(format!("invalid definition safety {other}")));
                    }
                };
                json!({"def": {"name": name, "levelParams": params, "type": ty,
                    "value": value, "hints": hints, "safety": safety, "all": all.to_vec()}})
            }
            Decl::Thm { head, value, all } => {
                let (name, params, ty) = self.head_fields(head);
                json!({"thm": {"name": name, "levelParams": params, "type": ty,
                    "value": value, "all": all.to_vec()}})
            }
            Decl::ThmBlock { head, all, .. } => {
                let (name, params, ty) = self.head_fields(head);
                let value = self
                    .last_block_value
                    .ok_or_else(|| Error::new("proof block without a value".into()))?;
                json!({"thm": {"name": name, "levelParams": params, "type": ty,
                    "value": value, "all": all.to_vec()}})
            }
            Decl::Opaque {
                head,
                value,
                is_unsafe,
                all,
            } => {
                let (name, params, ty) = self.head_fields(head);
                json!({"opaque": {"name": name, "levelParams": params, "type": ty,
                    "value": value, "isUnsafe": is_unsafe, "all": all.to_vec()}})
            }
            Decl::Quot { head, kind } => {
                let (name, params, ty) = self.head_fields(head);
                let kind = match kind {
                    0 => "type",
                    1 => "ctor",
                    2 => "lift",
                    3 => "ind",
                    other => return Err(Error::new(format!("invalid quotient kind {other}"))),
                };
                json!({"quot": {"kind": kind, "name": name,
                    "levelParams": params, "type": ty}})
            }
            Decl::Inductive(ind) => {
                let mut types = Vec::new();
                for t in &ind.types {
                    let (name, params, ty) = self.head_fields(&t.head);
                    let mut obj = serde_json::Map::new();
                    obj.insert("name".into(), json!(name));
                    obj.insert("levelParams".into(), json!(params));
                    obj.insert("type".into(), json!(ty));
                    obj.insert("numParams".into(), json!(t.num_params));
                    obj.insert("numIndices".into(), json!(t.num_indices));
                    obj.insert("all".into(), json!(t.all.to_vec()));
                    obj.insert("ctors".into(), json!(t.ctors.to_vec()));
                    obj.insert("numNested".into(), json!(t.num_nested));
                    obj.insert("isRec".into(), json!(t.is_rec));
                    if let Some(r) = t.is_reflexive {
                        obj.insert("isReflexive".into(), json!(r));
                    }
                    if let Some(f) = t.flags {
                        obj.insert("isImpredicative".into(), json!(f.is_impredicative));
                        obj.insert("isK".into(), json!(f.is_k));
                        obj.insert("hasProjections".into(), json!(f.has_projections));
                        obj.insert("hasEta".into(), json!(f.has_eta));
                        obj.insert("hasLargeElim".into(), json!(f.has_large_elim));
                    }
                    obj.insert("isUnsafe".into(), json!(t.is_unsafe));
                    types.push(Value::Object(obj));
                }
                let mut ctors = Vec::new();
                for c in &ind.ctors {
                    let (name, params, ty) = self.head_fields(&c.head);
                    ctors.push(json!({"name": name, "levelParams": params, "type": ty,
                        "induct": c.induct, "cidx": c.cidx, "numParams": c.num_params,
                        "numFields": c.num_fields, "isUnsafe": c.is_unsafe}));
                }
                let mut recs = Vec::new();
                for r in &ind.recs {
                    let (name, params, ty) = self.head_fields(&r.head);
                    let rules: Vec<Value> = r
                        .rules
                        .iter()
                        .map(|rule| {
                            json!({"ctor": rule.ctor, "nfields": rule.nfields,
                                "rhs": rule.rhs})
                        })
                        .collect();
                    recs.push(json!({"name": name, "levelParams": params, "type": ty,
                        "all": r.all.to_vec(), "numParams": r.num_params,
                        "numIndices": r.num_indices, "numMotives": r.num_motives,
                        "numMinors": r.num_minors, "rules": rules, "k": r.k,
                        "isUnsafe": r.is_unsafe}));
                }
                json!({"inductive": {"types": types, "ctors": ctors, "recs": recs}})
            }
        })
    }
}

impl<'a> Visit<'a> for SuszVisit<'_> {
    type Error = Error;

    fn name(&mut self, id: u32, prefix: u32, part: Component<'a>) -> Result<()> {
        let value = match part {
            Component::Str(s) => json!({"in": id, "str": {"pre": prefix, "str": s}}),
            Component::Num(n) => json!({"in": id, "num": {"pre": prefix, "i": n}}),
        };
        self.record(value)?;
        Ok(())
    }

    fn level(&mut self, id: u32, level: Level) -> Result<()> {
        let value = match level {
            Level::Succ(a) => json!({"il": id, "succ": a}),
            Level::Max(a, b) => json!({"il": id, "max": [a, b]}),
            Level::IMax(a, b) => json!({"il": id, "imax": [a, b]}),
            Level::Param(n) => json!({"il": id, "param": n}),
        };
        self.record(value)?;
        Ok(())
    }

    fn expr(&mut self, id: u32, expr: &Expr<'a>) -> Result<()> {
        let value = self.expr_json(id, expr)?;
        self.record(value)?;
        Ok(())
    }

    fn open_block(&mut self, block: &BlockRef) -> bool {
        self.block_base = self.next_expr_id;
        self.next_expr_id += block.exprs as u32;
        self.last_block_value = None;
        true
    }

    fn block_expr(&mut self, k: u32, expr: &Expr<'_>) -> Result<()> {
        let id = self.block_base + k;
        let value = self.expr_json(id, expr)?;
        self.record(value)?;
        self.last_block_value = Some(id);
        Ok(())
    }

    fn decl(&mut self, index: u32, _offset: u64, decl: &Decl<'a>) -> Result<()> {
        let value = self.decl_json(decl)?;
        self.kernel.set_line(index as usize + 1);
        let checkpoint = self.kernel.checkpoint();
        match self.export.record(self.kernel, value) {
            Ok(true) => {
                self.count += 1;
                crate::diag::declaration_end(
                    self.export.take_declaration(),
                    self.kernel.checkpoint(),
                );
                self.kernel.discard_temporary(checkpoint);
                Ok(())
            }
            Ok(false) => Ok(()),
            Err(err) => Err(self.fail_deferred(err)),
        }
    }
}

/// Checks a whole Susz 1 file and returns the number of declarations added.
/// `kernel` is deferred to `threads` checker threads by the caller unless
/// `skip_checks` (load-only measurements); queued tasks are flushed here.
pub fn check_susz(
    bytes: &[u8],
    kernel: &mut Kernel,
    threads: usize,
    skip_checks: bool,
) -> Result<usize> {
    let file = susz::read::File::open(bytes).map_err(|failure| {
        if failure.class.declines() {
            Error::new(format!("susz: unsupported: {failure}"))
        } else {
            Error::new(failure.to_string())
        }
    })?;
    // The NDJSON handler's version gate accepts 3.1.0 and 3.2.0; flagged
    // Susz blocks carry their flags in the records themselves, so either
    // header value replays identically.
    let meta = json!({"format": {"version": "3.2.0"}});
    let export = Export::new(&meta)?;
    let mut visit = SuszVisit {
        export,
        kernel,
        threads,
        skip_checks,
        next_expr_id: file.counts[2],
        block_base: 0,
        last_block_value: None,
        count: 0,
    };
    match decode(&file, &mut visit) {
        Ok(_) => {
            if !skip_checks {
                let tasks = visit.kernel.take_tasks();
                if let Some(failure) =
                    crate::scheduler::check_parallel(visit.kernel, tasks, threads)
                {
                    return Err(failure);
                }
            }
            Ok(visit.count)
        }
        Err(Stop::File(failure)) => {
            if failure.class.declines() {
                Err(Error::new(format!("susz: unsupported: {failure}")))
            } else {
                Err(Error::new(failure.to_string()))
            }
        }
        Err(Stop::Visitor(err)) => Err(err),
    }
}
