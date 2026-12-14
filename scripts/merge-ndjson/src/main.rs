//! Merge shard NDJSON exports (from parallel batch-elab shards) into one
//! deduplicated NDJSON export.
//!
//! Each shard is a self-contained lean4export-format file with local
//! name/level/expr indices. This tool hash-conses names, levels and
//! expressions across shards (structural dedup, binder names/info and
//! let nondep ignored for expr identity, matching lean4export's eqv),
//! deduplicates declarations by global name, topologically sorts
//! declarations by constant dependencies, and emits one NDJSON file.
//!
//! Usage: merge-ndjson OUT.ndjson SHARD1.ndjson [SHARD2...]

use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader, BufWriter, Write};

#[derive(Clone, PartialEq, Eq, Hash)]
enum NameRec {
    Str(u32, String),
    Num(u32, u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum LevelRec {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum ExprRec {
    Bvar(u32),
    Nat(String),
    Str(String),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32, u32, u8),    // name, type, body, binderInfo
    Forall(u32, u32, u32, u8), // name, type, body, binderInfo
    Let(u32, u32, u32, u32, bool), // name, type, value, body, nondep
    Proj(u32, u32, u32),       // typeName, idx, struct
    Mdata(String, u32),        // data-json, expr
}

/// Dedup key: like ExprRec but binder name/info and let nondep excluded.
#[derive(Clone, PartialEq, Eq, Hash)]
enum ExprKey {
    Bvar(u32),
    Nat(String),
    Str(String),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32),
    Forall(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    Mdata(String, u32),
}

fn expr_key(r: &ExprRec) -> ExprKey {
    match r {
        ExprRec::Bvar(i) => ExprKey::Bvar(*i),
        ExprRec::Nat(s) => ExprKey::Nat(s.clone()),
        ExprRec::Str(s) => ExprKey::Str(s.clone()),
        ExprRec::Sort(l) => ExprKey::Sort(*l),
        ExprRec::Const(n, us) => ExprKey::Const(*n, us.clone()),
        ExprRec::App(f, a) => ExprKey::App(*f, *a),
        ExprRec::Lam(_, t, b, _) => ExprKey::Lam(*t, *b),
        ExprRec::Forall(_, t, b, _) => ExprKey::Forall(*t, *b),
        ExprRec::Let(_, t, v, b, _) => ExprKey::Let(*t, *v, *b),
        ExprRec::Proj(n, i, s) => ExprKey::Proj(*n, *i, *s),
        ExprRec::Mdata(d, e) => ExprKey::Mdata(d.clone(), *e),
    }
}

fn binder_code(s: &str) -> u8 {
    match s {
        "default" => 0,
        "implicit" => 1,
        "strictImplicit" => 2,
        _ => 3,
    }
}
fn binder_str(c: u8) -> &'static str {
    match c {
        0 => "default",
        1 => "implicit",
        2 => "strictImplicit",
        _ => "instImplicit",
    }
}

#[derive(Clone)]
enum DeclRec {
    Axiom { name: u32, levels: Vec<u32>, ty: u32, is_unsafe: bool },
    Def { name: u32, levels: Vec<u32>, ty: u32, value: u32, hints: String, safety: String, all: Vec<u32> },
    Thm { name: u32, levels: Vec<u32>, ty: u32, value: u32, all: Vec<u32> },
    Opaque { name: u32, levels: Vec<u32>, ty: u32, value: u32, all: Vec<u32>, is_unsafe: bool },
    Quot { name: u32, levels: Vec<u32>, ty: u32, kind: String },
    Inductive {
        types: Vec<IndType>,
        ctors: Vec<IndCtor>,
        recs: Vec<IndRec>,
    },
}

#[derive(Clone)]
struct IndType {
    name: u32,
    levels: Vec<u32>,
    ty: u32,
    num_params: u64,
    num_indices: u64,
    all: Vec<u32>,
    ctors: Vec<u32>,
    num_nested: u64,
    is_rec: bool,
    is_reflexive: bool,
    is_unsafe: bool,
}
#[derive(Clone)]
struct IndCtor {
    name: u32,
    levels: Vec<u32>,
    ty: u32,
    induct: u32,
    cidx: u64,
    num_params: u64,
    num_fields: u64,
    is_unsafe: bool,
}
#[derive(Clone)]
struct IndRec {
    name: u32,
    levels: Vec<u32>,
    ty: u32,
    all: Vec<u32>,
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    rules: Vec<(u32, u64, u32)>, // ctor name, nfields, rhs expr
    k: bool,
    is_unsafe: bool,
}

impl DeclRec {
    fn name(&self) -> u32 {
        match self {
            DeclRec::Axiom { name, .. } => *name,
            DeclRec::Def { name, .. } => *name,
            DeclRec::Thm { name, .. } => *name,
            DeclRec::Opaque { name, .. } => *name,
            DeclRec::Quot { name, .. } => *name,
            DeclRec::Inductive { types, .. } => types[0].name,
        }
    }
    fn defined_names(&self, out: &mut Vec<u32>) {
        match self {
            DeclRec::Inductive { types, ctors, recs } => {
                for t in types { out.push(t.name); }
                for c in ctors { out.push(c.name); }
                for r in recs { out.push(r.name); }
            }
            d => out.push(d.name()),
        }
    }
    fn expr_roots(&self, out: &mut Vec<u32>) {
        match self {
            DeclRec::Axiom { ty, .. } => out.push(*ty),
            DeclRec::Def { ty, value, .. } => { out.push(*ty); out.push(*value); }
            DeclRec::Thm { ty, value, .. } => { out.push(*ty); out.push(*value); }
            DeclRec::Opaque { ty, value, .. } => { out.push(*ty); out.push(*value); }
            DeclRec::Quot { ty, .. } => out.push(*ty),
            DeclRec::Inductive { types, ctors, recs } => {
                for t in types { out.push(t.ty); }
                for c in ctors { out.push(c.ty); }
                for r in recs {
                    out.push(r.ty);
                    for (_, _, rhs) in &r.rules { out.push(*rhs); }
                }
            }
        }
    }
}

struct Tables {
    names: Vec<NameRec>,
    name_map: HashMap<NameRec, u32>,
    levels: Vec<LevelRec>,
    level_map: HashMap<LevelRec, u32>,
    exprs: Vec<ExprRec>,
    expr_map: HashMap<ExprKey, u32>,
    decls: Vec<DeclRec>,
    decl_by_name: HashMap<u32, u32>,
}

impl Tables {
    fn new() -> Tables {
        let mut t = Tables {
            names: Vec::new(),
            name_map: HashMap::new(),
            levels: Vec::new(),
            level_map: HashMap::new(),
            exprs: Vec::new(),
            expr_map: HashMap::new(),
            decls: Vec::new(),
            decl_by_name: HashMap::new(),
        };
        // index 0 is anonymous name / zero level, matching lean4export.
        t.names.push(NameRec::Str(u32::MAX, String::new()));
        t.name_map.insert(NameRec::Str(u32::MAX, String::new()), 0);
        t.levels.push(LevelRec::Zero);
        t.level_map.insert(LevelRec::Zero, 0);
        t
    }

    fn intern_name(&mut self, rec: NameRec) -> u32 {
        if let Some(&i) = self.name_map.get(&rec) {
            return i;
        }
        let i = self.names.len() as u32;
        self.name_map.insert(rec.clone(), i);
        self.names.push(rec);
        i
    }
    fn intern_level(&mut self, rec: LevelRec) -> u32 {
        if let Some(&i) = self.level_map.get(&rec) {
            return i;
        }
        let i = self.levels.len() as u32;
        self.level_map.insert(rec, i);
        self.levels.push(rec);
        i
    }
    fn intern_expr(&mut self, rec: ExprRec) -> u32 {
        let key = expr_key(&rec);
        if let Some(&i) = self.expr_map.get(&key) {
            return i;
        }
        let i = self.exprs.len() as u32;
        self.expr_map.insert(key, i);
        self.exprs.push(rec);
        i
    }
}

fn u32_of(v: &Value) -> u32 {
    v.as_u64().expect("index not u64") as u32
}
fn u64_of(v: &Value) -> u64 {
    v.as_u64().expect("not u64")
}
fn bool_of(v: &Value) -> bool {
    v.as_bool().expect("not bool")
}
fn remap_idx(remap: &[u32], local: u32) -> u32 {
    remap[local as usize]
}
fn remap_vec(remap: &[u32], v: &Value) -> Vec<u32> {
    v.as_array().expect("array").iter().map(|x| remap_idx(remap, u32_of(x))).collect()
}

fn json_escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: merge-ndjson OUT.ndjson SHARD1.ndjson [SHARD2...]");
        std::process::exit(2);
    }
    let out_path = &args[1];
    let shard_paths = &args[2..];
    let mut tables = Tables::new();
    let mut meta_line: Option<String> = None;

    for shard_path in shard_paths {
        let file = std::fs::File::open(shard_path).unwrap_or_else(|e| {
            eprintln!("cannot open {shard_path}: {e}");
            std::process::exit(1);
        });
        let mut name_remap: Vec<u32> = vec![0];
        let mut level_remap: Vec<u32> = vec![0];
        let mut expr_remap: Vec<u32> = Vec::new();
        let reader = BufReader::new(file);
        for line in reader.lines() {
            let line = line.expect("read shard");
            if line.trim().is_empty() {
                continue;
            }
            let v: Value = serde_json::from_str(&line).expect("invalid json line");
            let obj = v.as_object().expect("record not object");
            if obj.contains_key("meta") {
                if meta_line.is_none() {
                    meta_line = Some(line.clone());
                }
                continue;
            }
            if let Some(in_v) = obj.get("in") {
                let local = u32_of(in_v);
                let grec = if let Some(s) = obj.get("str") {
                    let pre_local = u32_of(&s["pre"]);
                    let pre = remap_idx(&name_remap, pre_local);
                    let st = s["str"].as_str().expect("str").to_owned();
                    NameRec::Str(pre, st)
                } else if let Some(n) = obj.get("num") {
                    let pre_local = u32_of(&n["pre"]);
                    let pre = remap_idx(&name_remap, pre_local);
                    NameRec::Num(pre, u64_of(&n["i"]))
                } else {
                    panic!("unknown name record");
                };
                debug_assert!((local as usize) <= name_remap.len());
                let g = tables.intern_name(grec);
                if (local as usize) == name_remap.len() {
                    name_remap.push(g);
                } else {
                    name_remap[local as usize] = g;
                }
                continue;
            }
            if let Some(il_v) = obj.get("il") {
                let local = u32_of(il_v);
                let grec = if let Some(s) = obj.get("succ") {
                    LevelRec::Succ(remap_idx(&level_remap, u32_of(s)))
                } else if let Some(s) = obj.get("max") {
                    let a = s.as_array().unwrap();
                    LevelRec::Max(remap_idx(&level_remap, u32_of(&a[0])), remap_idx(&level_remap, u32_of(&a[1])))
                } else if let Some(s) = obj.get("imax") {
                    let a = s.as_array().unwrap();
                    LevelRec::IMax(remap_idx(&level_remap, u32_of(&a[0])), remap_idx(&level_remap, u32_of(&a[1])))
                } else if let Some(s) = obj.get("param") {
                    LevelRec::Param(remap_idx(&name_remap, u32_of(s)))
                } else {
                    panic!("unknown level record");
                };
                let g = tables.intern_level(grec);
                if (local as usize) == level_remap.len() {
                    level_remap.push(g);
                } else {
                    level_remap[local as usize] = g;
                }
                continue;
            }
            if let Some(ie_v) = obj.get("ie") {
                let local = u32_of(ie_v);
                let grec = parse_expr(obj, &name_remap, &level_remap, &expr_remap);
                let g = tables.intern_expr(grec);
                if (local as usize) == expr_remap.len() {
                    expr_remap.push(g);
                } else {
                    expr_remap[local as usize] = g;
                }
                continue;
            }
            // declaration record
            let decl = parse_decl(obj, &name_remap, &level_remap, &expr_remap);
            let dname = decl.name();
            if !tables.decl_by_name.contains_key(&dname) {
                let idx = tables.decls.len() as u32;
                tables.decl_by_name.insert(dname, idx);
                tables.decls.push(decl);
            }
        }
    }

    // Topological order of declarations by constant dependencies.
    let order = topo_order(&tables);

    // Emit output.
    let out_file = std::fs::File::create(out_path).expect("create output");
    let mut w = BufWriter::with_capacity(1 << 20, out_file);
    if let Some(m) = &meta_line {
        writeln!(w, "{m}").unwrap();
    }
    let mut buf = String::with_capacity(1024);
    // names (skip index 0 = anonymous)
    for (i, rec) in tables.names.iter().enumerate().skip(1) {
        buf.clear();
        match rec {
            NameRec::Str(pre, s) => {
                buf.push_str(&format!("{{\"in\":{i},\"str\":{{\"pre\":{pre},\"str\":"));
                json_escape(s, &mut buf);
                buf.push_str("}}");
            }
            NameRec::Num(pre, n) => {
                buf.push_str("{\"in\":");
                buf.push_str(&i.to_string());
                buf.push_str(",\"num\":{\"i\":");
                buf.push_str(&n.to_string());
                buf.push_str(",\"pre\":");
                buf.push_str(&pre.to_string());
                buf.push_str("}}");
            }
        }
        writeln!(w, "{buf}").unwrap();
    }
    // levels (index 0 = zero, emitted implicitly by omission in lean4export:
    // zero level has no record; level indices start at 1. Our table[0] is a
    // placeholder and must not be emitted.)
    for (i, rec) in tables.levels.iter().enumerate().skip(1) {
        buf.clear();
        match rec {
            LevelRec::Zero => unreachable!(),
            LevelRec::Succ(a) => buf.push_str(&format!("{{\"il\":{i},\"succ\":{a}}}")),
            LevelRec::Max(a, b) => buf.push_str(&format!("{{\"il\":{i},\"max\":[{a},{b}]}}")),
            LevelRec::IMax(a, b) => buf.push_str(&format!("{{\"il\":{i},\"imax\":[{a},{b}]}}")),
            LevelRec::Param(n) => buf.push_str(&format!("{{\"il\":{i},\"param\":{n}}}")),
        }
        writeln!(w, "{buf}").unwrap();
    }
    // exprs
    for (i, rec) in tables.exprs.iter().enumerate() {
        buf.clear();
        write_expr(&mut buf, i as u32, rec);
        writeln!(w, "{buf}").unwrap();
    }
    // decls in topo order
    for &di in &order {
        buf.clear();
        write_decl(&mut buf, &tables.decls[di as usize]);
        writeln!(w, "{buf}").unwrap();
    }
    w.flush().unwrap();
    eprintln!(
        "merged {} shard(s): {} names, {} levels, {} exprs, {} decls -> {}",
        shard_paths.len(),
        tables.names.len(),
        tables.levels.len(),
        tables.exprs.len(),
        tables.decls.len(),
        out_path
    );
}

fn parse_expr(obj: &serde_json::Map<String, Value>, nrm: &[u32], lrm: &[u32], erm: &[u32]) -> ExprRec {
    if let Some(v) = obj.get("bvar") {
        return ExprRec::Bvar(u32_of(v));
    }
    if let Some(v) = obj.get("natVal") {
        return ExprRec::Nat(v.as_str().expect("natVal").to_owned());
    }
    if let Some(v) = obj.get("strVal") {
        return ExprRec::Str(v.as_str().expect("strVal").to_owned());
    }
    if let Some(v) = obj.get("sort") {
        return ExprRec::Sort(remap_idx(lrm, u32_of(v)));
    }
    if let Some(v) = obj.get("const") {
        let name = remap_idx(nrm, u32_of(&v["name"]));
        let us: Vec<u32> = v["us"].as_array().expect("us").iter().map(|x| remap_idx(lrm, u32_of(x))).collect();
        return ExprRec::Const(name, us);
    }
    if let Some(v) = obj.get("app") {
        return ExprRec::App(remap_idx(erm, u32_of(&v["fn"])), remap_idx(erm, u32_of(&v["arg"])));
    }
    if let Some(v) = obj.get("lam") {
        return ExprRec::Lam(
            remap_idx(nrm, u32_of(&v["name"])),
            remap_idx(erm, u32_of(&v["type"])),
            remap_idx(erm, u32_of(&v["body"])),
            binder_code(v["binderInfo"].as_str().expect("binderInfo")),
        );
    }
    if let Some(v) = obj.get("forallE") {
        return ExprRec::Forall(
            remap_idx(nrm, u32_of(&v["name"])),
            remap_idx(erm, u32_of(&v["type"])),
            remap_idx(erm, u32_of(&v["body"])),
            binder_code(v["binderInfo"].as_str().expect("binderInfo")),
        );
    }
    if let Some(v) = obj.get("letE") {
        return ExprRec::Let(
            remap_idx(nrm, u32_of(&v["name"])),
            remap_idx(erm, u32_of(&v["type"])),
            remap_idx(erm, u32_of(&v["value"])),
            remap_idx(erm, u32_of(&v["body"])),
            bool_of(&v["nondep"]),
        );
    }
    if let Some(v) = obj.get("proj") {
        return ExprRec::Proj(
            remap_idx(nrm, u32_of(&v["typeName"])),
            u32_of(&v["idx"]),
            remap_idx(erm, u32_of(&v["struct"])),
        );
    }
    if let Some(v) = obj.get("mdata") {
        return ExprRec::Mdata(v["data"].to_string(), remap_idx(erm, u32_of(&v["expr"])));
    }
    panic!("unknown expr record: {obj:?}");
}

fn parse_decl(obj: &serde_json::Map<String, Value>, nrm: &[u32], _lrm: &[u32], erm: &[u32]) -> DeclRec {
    let nm = |v: &Value| remap_idx(nrm, u32_of(v));
    // levelParams are NAME indices in lean4export format (dumpUparams)
    let lv = |v: &Value| remap_vec(nrm, v);
    let ex = |v: &Value| remap_idx(erm, u32_of(v));
    if let Some(v) = obj.get("axiom") {
        return DeclRec::Axiom {
            name: nm(&v["name"]),
            levels: lv(&v["levelParams"]),
            ty: ex(&v["type"]),
            is_unsafe: bool_of(&v["isUnsafe"]),
        };
    }
    if let Some(v) = obj.get("def") {
        return DeclRec::Def {
            name: nm(&v["name"]),
            levels: lv(&v["levelParams"]),
            ty: ex(&v["type"]),
            value: ex(&v["value"]),
            hints: v["hints"].to_string(),
            safety: v["safety"].as_str().expect("safety").to_owned(),
            all: remap_vec(nrm, &v["all"]),
        };
    }
    if let Some(v) = obj.get("thm") {
        return DeclRec::Thm {
            name: nm(&v["name"]),
            levels: lv(&v["levelParams"]),
            ty: ex(&v["type"]),
            value: ex(&v["value"]),
            all: remap_vec(nrm, &v["all"]),
        };
    }
    if let Some(v) = obj.get("opaque") {
        return DeclRec::Opaque {
            name: nm(&v["name"]),
            levels: lv(&v["levelParams"]),
            ty: ex(&v["type"]),
            value: ex(&v["value"]),
            all: remap_vec(nrm, &v["all"]),
            is_unsafe: bool_of(&v["isUnsafe"]),
        };
    }
    if let Some(v) = obj.get("quot") {
        return DeclRec::Quot {
            name: nm(&v["name"]),
            levels: lv(&v["levelParams"]),
            ty: ex(&v["type"]),
            kind: v["kind"].as_str().expect("kind").to_owned(),
        };
    }
    if let Some(v) = obj.get("inductive") {
        let types = v["types"].as_array().expect("types").iter().map(|t| IndType {
            name: nm(&t["name"]),
            levels: lv(&t["levelParams"]),
            ty: ex(&t["type"]),
            num_params: u64_of(&t["numParams"]),
            num_indices: u64_of(&t["numIndices"]),
            all: remap_vec(nrm, &t["all"]),
            ctors: remap_vec(nrm, &t["ctors"]),
            num_nested: u64_of(&t["numNested"]),
            is_rec: bool_of(&t["isRec"]),
            is_reflexive: bool_of(&t["isReflexive"]),
            is_unsafe: bool_of(&t["isUnsafe"]),
        }).collect();
        let ctors = v["ctors"].as_array().expect("ctors").iter().map(|c| IndCtor {
            name: nm(&c["name"]),
            levels: lv(&c["levelParams"]),
            ty: ex(&c["type"]),
            induct: nm(&c["induct"]),
            cidx: u64_of(&c["cidx"]),
            num_params: u64_of(&c["numParams"]),
            num_fields: u64_of(&c["numFields"]),
            is_unsafe: bool_of(&c["isUnsafe"]),
        }).collect();
        let recs = v["recs"].as_array().expect("recs").iter().map(|r| IndRec {
            name: nm(&r["name"]),
            levels: lv(&r["levelParams"]),
            ty: ex(&r["type"]),
            all: remap_vec(nrm, &r["all"]),
            num_params: u64_of(&r["numParams"]),
            num_indices: u64_of(&r["numIndices"]),
            num_motives: u64_of(&r["numMotives"]),
            num_minors: u64_of(&r["numMinors"]),
            rules: r["rules"].as_array().expect("rules").iter().map(|rule| {
                (nm(&rule["ctor"]), u64_of(&rule["nfields"]), ex(&rule["rhs"]))
            }).collect(),
            k: bool_of(&r["k"]),
            is_unsafe: bool_of(&r["isUnsafe"]),
        }).collect();
        return DeclRec::Inductive { types, ctors, recs };
    }
    panic!("unknown decl record: {obj:?}");
}

fn topo_order(t: &Tables) -> Vec<u32> {
    // deps per decl: global const names referenced in its exprs, mapped to decl indices
    let mut order: Vec<u32> = Vec::with_capacity(t.decls.len());
    let mut state: Vec<u8> = vec![0; t.decls.len()]; // 0 unvisited, 1 in stack, 2 done
    for di in 0..t.decls.len() as u32 {
        if state[di as usize] != 0 {
            continue;
        }
        // iterative DFS
        let mut stack: Vec<(u32, Vec<u32>, usize)> = Vec::new();
        stack.push((di, collect_dep_names(t, di), 0));
        state[di as usize] = 1;
        while let Some((cur, deps, idx)) = stack.last_mut() {
            let cur = *cur;
            if *idx < deps.len() {
                let dn = deps[*idx];
                *idx += 1;
                if let Some(&target) = t.decl_by_name.get(&dn) {
                    if state[target as usize] == 0 {
                        state[target as usize] = 1;
                        let nd = collect_dep_names(t, target);
                        stack.push((target, nd, 0));
                    }
                }
            } else {
                stack.pop();
                state[cur as usize] = 2;
                order.push(cur);
            }
        }
    }
    order
}

fn collect_dep_names(t: &Tables, di: u32) -> Vec<u32> {
    let decl = &t.decls[di as usize];
    let mut defined: Vec<u32> = Vec::new();
    decl.defined_names(&mut defined);
    let defined_set: HashSet<u32> = defined.iter().copied().collect();
    let mut roots: Vec<u32> = Vec::new();
    decl.expr_roots(&mut roots);
    let mut out: Vec<u32> = Vec::new();
    let mut seen_names: HashSet<u32> = HashSet::new();
    let mut visited_exprs: HashSet<u32> = HashSet::new();
    let mut stack: Vec<u32> = roots;
    while let Some(e) = stack.pop() {
        if !visited_exprs.insert(e) {
            continue;
        }
        match &t.exprs[e as usize] {
            ExprRec::Const(n, _) => {
                if seen_names.insert(*n) && !defined_set.contains(n) {
                    out.push(*n);
                }
            }
            ExprRec::Proj(n, _, s) => {
                if seen_names.insert(*n) && !defined_set.contains(n) {
                    out.push(*n);
                }
                stack.push(*s);
            }
            ExprRec::App(f, a) => { stack.push(*f); stack.push(*a); }
            ExprRec::Lam(_, ty, b, _) | ExprRec::Forall(_, ty, b, _) => { stack.push(*ty); stack.push(*b); }
            ExprRec::Let(_, ty, v, b, _) => { stack.push(*ty); stack.push(*v); stack.push(*b); }
            ExprRec::Mdata(_, e2) => stack.push(*e2),
            _ => {}
        }
    }
    out
}

fn write_arr(buf: &mut String, v: &[u32]) {
    buf.push('[');
    for (i, x) in v.iter().enumerate() {
        if i > 0 { buf.push(','); }
        buf.push_str(&x.to_string());
    }
    buf.push(']');
}

fn write_expr(buf: &mut String, idx: u32, rec: &ExprRec) {
    match rec {
        ExprRec::Bvar(i) => buf.push_str(&format!("{{\"bvar\":{i},\"ie\":{idx}}}")),
        ExprRec::Nat(s) => {
            buf.push_str(&format!("{{\"ie\":{idx},\"natVal\":"));
            json_escape(s, buf);
            buf.push('}');
        }
        ExprRec::Str(s) => {
            buf.push_str(&format!("{{\"ie\":{idx},\"strVal\":"));
            json_escape(s, buf);
            buf.push('}');
        }
        ExprRec::Sort(l) => buf.push_str(&format!("{{\"ie\":{idx},\"sort\":{l}}}")),
        ExprRec::Const(n, us) => {
            buf.push_str(&format!("{{\"const\":{{\"name\":{n},\"us\":"));
            write_arr(buf, us);
            buf.push_str(&format!("}},\"ie\":{idx}}}"));
        }
        ExprRec::App(f, a) => buf.push_str(&format!("{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{idx}}}")),
        ExprRec::Lam(n, t, b, bi) => {
            buf.push_str("{\"ie\":");
            buf.push_str(&idx.to_string());
            buf.push_str(",\"lam\":{\"binderInfo\":\"");
            buf.push_str(binder_str(*bi));
            buf.push_str(&format!("\",\"body\":{b},\"name\":{n},\"type\":{t}}}}}"));
        }
        ExprRec::Forall(n, t, b, bi) => buf.push_str(&format!(
            "{{\"forallE\":{{\"binderInfo\":\"{}\",\"body\":{b},\"name\":{n},\"type\":{t}}},\"ie\":{idx}}}",
            binder_str(*bi)
        )),
        ExprRec::Let(n, t, v, b, nd) => buf.push_str(&format!(
            "{{\"ie\":{idx},\"letE\":{{\"body\":{b},\"name\":{n},\"nondep\":{},\"type\":{t},\"value\":{v}}}}}",
            if *nd { "true" } else { "false" }
        )),
        ExprRec::Proj(n, i, s) => buf.push_str(&format!(
            "{{\"ie\":{idx},\"proj\":{{\"idx\":{i},\"struct\":{s},\"typeName\":{n}}}}}"
        )),
        ExprRec::Mdata(d, e) => buf.push_str(&format!("{{\"ie\":{idx},\"mdata\":{{\"data\":{d},\"expr\":{e}}}}}")),
    }
}

fn write_decl(buf: &mut String, d: &DeclRec) {
    match d {
        DeclRec::Axiom { name, levels, ty, is_unsafe } => {
            buf.push_str(&format!("{{\"axiom\":{{\"isUnsafe\":{},\"levelParams\":", if *is_unsafe { "true" } else { "false" }));
            write_arr(buf, levels);
            buf.push_str(&format!(",\"name\":{name},\"type\":{ty}}}}}"));
        }
        DeclRec::Def { name, levels, ty, value, hints, safety, all } => {
            buf.push_str("{\"def\":{\"all\":");
            write_arr(buf, all);
            buf.push_str(&format!(",\"hints\":{hints},\"levelParams\":"));
            write_arr(buf, levels);
            buf.push_str(&format!(",\"name\":{name},\"safety\":\"{safety}\",\"type\":{ty},\"value\":{value}}}}}"));
        }
        DeclRec::Thm { name, levels, ty, value, all } => {
            buf.push_str("{\"thm\":{\"all\":");
            write_arr(buf, all);
            buf.push_str(",\"levelParams\":");
            write_arr(buf, levels);
            buf.push_str(&format!(",\"name\":{name},\"type\":{ty},\"value\":{value}}}}}"));
        }
        DeclRec::Opaque { name, levels, ty, value, all, is_unsafe } => {
            buf.push_str("{\"opaque\":{\"all\":");
            write_arr(buf, all);
            buf.push_str(&format!(",\"isUnsafe\":{},\"levelParams\":", if *is_unsafe { "true" } else { "false" }));
            write_arr(buf, levels);
            buf.push_str(&format!(",\"name\":{name},\"type\":{ty},\"value\":{value}}}}}"));
        }
        DeclRec::Quot { name, levels, ty, kind } => {
            buf.push_str(&format!("{{\"quot\":{{\"kind\":\"{kind}\",\"levelParams\":"));
            write_arr(buf, levels);
            buf.push_str(&format!(",\"name\":{name},\"type\":{ty}}}}}"));
        }
        DeclRec::Inductive { types, ctors, recs } => {
            buf.push_str("{\"inductive\":{\"ctors\":[");
            for (i, c) in ctors.iter().enumerate() {
                if i > 0 { buf.push(','); }
                buf.push_str(&format!("{{\"cidx\":{},\"induct\":{},\"isUnsafe\":{},\"levelParams\":", c.cidx, c.induct, if c.is_unsafe { "true" } else { "false" }));
                write_arr(buf, &c.levels);
                buf.push_str(&format!(",\"name\":{},\"numFields\":{},\"numParams\":{},\"type\":{}}}", c.name, c.num_fields, c.num_params, c.ty));
            }
            buf.push_str("],\"recs\":[");
            for (i, r) in recs.iter().enumerate() {
                if i > 0 { buf.push(','); }
                buf.push_str(&format!("{{\"all\":"));
                write_arr(buf, &r.all);
                buf.push_str(&format!(",\"isUnsafe\":{},\"k\":{},\"levelParams\":", if r.is_unsafe { "true" } else { "false" }, if r.k { "true" } else { "false" }));
                write_arr(buf, &r.levels);
                buf.push_str(&format!(",\"name\":{},\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":[", r.name, r.num_indices, r.num_minors, r.num_motives, r.num_params));
                for (j, (ctor, nf, rhs)) in r.rules.iter().enumerate() {
                    if j > 0 { buf.push(','); }
                    buf.push_str(&format!("{{\"ctor\":{ctor},\"nfields\":{nf},\"rhs\":{rhs}}}"));
                }
                buf.push_str(&format!("],\"type\":{}}}", r.ty));
            }
            buf.push_str("],\"types\":[");
            for (i, t) in types.iter().enumerate() {
                if i > 0 { buf.push(','); }
                buf.push_str("{\"all\":");
                write_arr(buf, &t.all);
                buf.push_str(",\"ctors\":");
                write_arr(buf, &t.ctors);
                buf.push_str(&format!(",\"isRec\":{},\"isReflexive\":{},\"isUnsafe\":{},\"levelParams\":", if t.is_rec { "true" } else { "false" }, if t.is_reflexive { "true" } else { "false" }, if t.is_unsafe { "true" } else { "false" }));
                write_arr(buf, &t.levels);
                buf.push_str(&format!(",\"name\":{},\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{}}}", t.name, t.num_indices, t.num_nested, t.num_params, t.ty));
            }
            buf.push_str("]}}");
        }
    }
}
