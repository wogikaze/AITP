use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Level,
        name::Name,
    },
    error::{Error, Result},
    kernel::{
        Kernel,
        inductive::{SimpleInductive, SimpleRecursor},
    },
};
use serde_json::Value;
use std::collections::HashMap;

/// Values by export index. lean4export numbers records consecutively, so a
/// vector holds them compactly; indices far beyond the current end (which a
/// handcrafted file may use) go to a map instead of a huge allocation.
struct Table<T> {
    dense: Vec<Option<T>>,
    sparse: HashMap<usize, T>,
}

const DENSE_SLACK: usize = 1 << 20;

impl<T: Clone> Table<T> {
    fn with(index: usize, value: T) -> Self {
        let mut table = Self {
            dense: Vec::new(),
            sparse: HashMap::new(),
        };
        table
            .put(index, value)
            .expect("a fresh table has no duplicates");
        table
    }

    fn get(&self, index: usize) -> Option<&T> {
        match self.dense.get(index) {
            Some(slot) => slot.as_ref(),
            None => self.sparse.get(&index),
        }
    }

    fn put(&mut self, index: usize, value: T) -> Result<()> {
        if self.get(index).is_some() {
            return Err(invalid("duplicate export index"));
        }
        if index < self.dense.len() + DENSE_SLACK {
            if index >= self.dense.len() {
                self.dense.resize(index + 1, None);
            }
            self.dense[index] = Some(value);
        } else {
            self.sparse.insert(index, value);
        }
        Ok(())
    }
}

pub(crate) struct Export {
    names: Table<Name>,
    levels: Table<Level>,
    exprs: Table<ExprId>,
    /// Diagnostics for the declaration being checked.
    declaration: Option<crate::diag::DeclarationStart>,
}

fn invalid(message: impl Into<String>) -> Error {
    Error(message.into())
}

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| invalid("expected an unsigned export index"))
}

fn lookup<T: Clone>(table: &Table<T>, value: &Value) -> Result<T> {
    let id = index(value)?;
    table
        .get(id)
        .cloned()
        .ok_or_else(|| invalid(format!("unknown export index {id}")))
}

fn insert<T: Clone>(table: &mut Table<T>, key: &Value, value: T) -> Result<()> {
    table.put(index(key)?, value)
}

fn indices<T: Clone>(table: &Table<T>, value: &Value) -> Result<Vec<T>> {
    value
        .as_array()
        .ok_or_else(|| invalid("expected an array of export indices"))?
        .iter()
        .map(|key| lookup(table, key))
        .collect()
}

impl Export {
    pub(crate) fn take_declaration(&mut self) -> Option<crate::diag::DeclarationStart> {
        self.declaration.take()
    }

    pub(crate) fn new(meta: &Value) -> Result<Self> {
        if !matches!(meta["format"]["version"].as_str(), Some("3.1.0" | "3.2.0")) {
            return Err(invalid("unsupported: lean4export version"));
        }
        Ok(Self {
            names: Table::with(0, Name::new("")),
            levels: Table::with(0, Level::Zero),
            exprs: Table {
                dense: Vec::new(),
                sparse: HashMap::new(),
            },
            declaration: None,
        })
    }

    /// A name, level or expression record read without `serde_json`
    /// (`fast`): `None` if the line is anything else or anything about it is
    /// unusual, to be decided by `record`. Nothing but interning happens
    /// before the record is known to be valid.
    /// Add a scanned record to the tables: `None` if it needs the general
    /// path (which then reports any error).
    pub(crate) fn apply(&mut self, kernel: &mut Kernel, record: Scanned) -> Option<()> {
        let index = |n: u64| usize::try_from(n).ok();
        let expr = |exprs: &Table<ExprId>, n: u64| exprs.get(index(n)?).copied();
        let (id, node) = match record {
            Scanned::Name(id, parent, part) => {
                let id = index(id)?;
                if self.names.get(id).is_some() {
                    return None;
                }
                let parent = self.names.get(index(parent)?)?.as_str();
                let name = match part {
                    Part::Str(part) => format!("{parent}s{}:{part}", part.len()),
                    Part::Num(i) => format!("{parent}n{}:", index(i)?),
                };
                self.names.put(id, Name::new(&name)).ok()?;
                return Some(());
            }
            Scanned::Level(id, item) => {
                let id = index(id)?;
                if self.levels.get(id).is_some() {
                    return None;
                }
                let level = |n: u64| self.levels.get(index(n)?).cloned();
                let item = match item {
                    ScannedLevel::Succ(a) => Level::Succ(Box::new(level(a)?)),
                    ScannedLevel::Param(n) => Level::Param(*self.names.get(index(n)?)?),
                    ScannedLevel::Max(a, b) => Level::Max(Box::new(level(a)?), Box::new(level(b)?)),
                    ScannedLevel::Imax(a, b) => {
                        Level::Imax(Box::new(level(a)?), Box::new(level(b)?))
                    }
                };
                self.levels.put(id, item).ok()?;
                return Some(());
            }
            Scanned::Expr(id, node) => (index(id)?, node),
        };
        if self.exprs.get(id).is_some() {
            return None;
        }
        let exprs = &self.exprs;
        let node = match node {
            ScannedExpr::App(f, a) => Node::App(expr(exprs, f)?, expr(exprs, a)?),
            ScannedExpr::Lam(t, b) => Node::Lam(expr(exprs, t)?, expr(exprs, b)?),
            ScannedExpr::Pi(t, b) => Node::Pi(expr(exprs, t)?, expr(exprs, b)?),
            ScannedExpr::Bvar(n) => Node::Bvar(index(n)?),
            ScannedExpr::Sort(l) => {
                Node::Sort(crate::arena::level::Univ::from(self.levels.get(index(l)?)?.clone()))
            }
            ScannedExpr::Const(name, us) => {
                let name = *self.names.get(index(name)?)?;
                let levels = us
                    .iter()
                    .map(|&u| self.levels.get(index(u)?).cloned())
                    .collect::<Option<Vec<_>>>()?;
                Node::Const(name, crate::arena::level::Levels::from(levels))
            }
            ScannedExpr::Let(t, v, b) => {
                Node::Let(expr(exprs, t)?, expr(exprs, v)?, expr(exprs, b)?)
            }
            ScannedExpr::Proj(name, idx, e) => Node::Proj(
                *self.names.get(index(name)?)?,
                u32::try_from(idx).ok()?,
                expr(exprs, e)?,
            ),
            ScannedExpr::Nat(digits) => {
                let term = kernel.lower_nat_literal(&digits).ok()?;
                self.exprs.put(id, term).ok()?;
                return Some(());
            }
            ScannedExpr::Str(text) => Node::String(Box::new(text)),
        };
        let term = kernel.intern(node);
        self.exprs.put(id, term).ok()?;
        Some(())
    }

    pub(crate) fn record(&mut self, kernel: &mut Kernel, value: Value) -> Result<bool> {
        let fields = value
            .as_object()
            .ok_or_else(|| invalid("expected an export record"))?;
        let mut payloads = fields
            .iter()
            .filter(|(key, _)| !matches!(key.as_str(), "in" | "il" | "ie"));
        let (tag, data) = payloads
            .next()
            .ok_or_else(|| invalid("missing export record payload"))?;
        if payloads.next().is_some() {
            return Err(invalid("multiple export record payloads"));
        }
        let expr = |key: &Value| lookup(&self.exprs, key);
        let name = |key: &Value| lookup(&self.names, key);
        let level = |key: &Value| lookup(&self.levels, key);

        let _build =
            (fields.contains_key("ie") || fields.contains_key("in") || fields.contains_key("il"))
                .then(|| crate::diag::enter(crate::diag::Phase::Build, 0, 0));
        if let Some(id) = fields.get("in") {
            let mut parent = name(&data["pre"])?.as_str().to_owned();
            // Preserve the distinction between string and numeral components.
            match tag.as_str() {
                "str" => {
                    let part = data["str"]
                        .as_str()
                        .ok_or_else(|| invalid("invalid string name component"))?;
                    parent.push_str(&format!("s{}:{part}", part.len()));
                }
                "num" => {
                    let part = index(&data["i"])?;
                    parent.push_str(&format!("n{part}:"));
                }
                _ => return Err(invalid(format!("unsupported: name record {tag}"))),
            }
            insert(&mut self.names, id, Name::new(&parent))?;
        } else if let Some(id) = fields.get("il") {
            let item = match tag.as_str() {
                "succ" => Level::Succ(Box::new(level(data)?)),
                "param" => Level::Param(name(data)?),
                "max" => Level::Max(Box::new(level(&data[0])?), Box::new(level(&data[1])?)),
                "imax" => Level::Imax(Box::new(level(&data[0])?), Box::new(level(&data[1])?)),
                _ => return Err(invalid(format!("unsupported: level record {tag}"))),
            };
            insert(&mut self.levels, id, item)?;
        } else if let Some(id) = fields.get("ie") {
            let node = match tag.as_str() {
                "proj" => Node::Proj(
                    name(&data["typeName"])?,
                    u32::try_from(index(&data["idx"])?)
                        .map_err(|_| invalid("projection index out of range"))?,
                    expr(&data["struct"])?,
                ),
                "bvar" => Node::Bvar(index(data)?),
                "natVal" => {
                    let value = data
                        .as_str()
                        .ok_or_else(|| invalid("expected a natural literal string"))?;
                    let term = kernel.lower_nat_literal(value)?;
                    insert(&mut self.exprs, id, term)?;
                    return Ok(false);
                }
                "strVal" => Node::String(Box::new(
                    data.as_str()
                        .ok_or_else(|| invalid("expected string literal"))?
                        .to_owned(),
                )),
                "sort" => Node::Sort(crate::arena::level::Univ::from(level(data)?)),
                "const" => Node::Const(
                    name(&data["name"])?,
                    crate::arena::level::Levels::from(indices(&self.levels, &data["us"])?),
                ),
                "app" => Node::App(expr(&data["fn"])?, expr(&data["arg"])?),
                "lam" => Node::Lam(expr(&data["type"])?, expr(&data["body"])?),
                "forallE" => Node::Pi(expr(&data["type"])?, expr(&data["body"])?),
                "letE" => Node::Let(
                    expr(&data["type"])?,
                    expr(&data["value"])?,
                    expr(&data["body"])?,
                ),
                _ => return Err(invalid(format!("unsupported: expression record {tag}"))),
            };
            let intern = crate::diag::enter(crate::diag::Phase::Intern, 0, 0);
            let term = kernel.intern(node);
            drop(intern);
            insert(&mut self.exprs, id, term)?;
        } else {
            if crate::diag::level() >= crate::diag::BASIC {
                let kind = match tag.as_str() {
                    "thm" => "theorem",
                    "def" => "definition",
                    "axiom" => "axiom",
                    "opaque" => "opaque",
                    "quot" => "quotient",
                    "inductive" => "inductive",
                    _ => "declaration",
                };
                let key = if tag == "inductive" {
                    &data["types"][0]["name"]
                } else {
                    &data["name"]
                };
                let decl_name = name(key).map_or("", |name| name.as_str());
                self.declaration = crate::diag::declaration_start(decl_name, kind);
            }
            let _declaration = crate::diag::enter(crate::diag::Phase::Declaration, 0, 0);
            match tag.as_str() {
                "quot" => {
                    let kind = data["kind"]
                        .as_str()
                        .ok_or_else(|| invalid("missing quotient kind"))?;
                    kernel.add_quotient(
                        kind,
                        name(&data["name"])?,
                        indices(&self.names, &data["levelParams"])?,
                        expr(&data["type"])?,
                    )?;
                    return Ok(true);
                }
                "inductive" => {
                    self.simple_inductive(kernel, data)?;
                    return Ok(true);
                }
                "axiom" | "def" | "thm" | "opaque" => {
                    let value = if tag == "axiom" {
                        None
                    } else {
                        Some(expr(&data["value"])?)
                    };
                    let name = name(&data["name"])?;
                    let params = indices(&self.names, &data["levelParams"])?;
                    let ty = expr(&data["type"])?;
                    match (
                        tag.as_str(),
                        data["safety"].as_str(),
                        data["isUnsafe"].as_bool(),
                    ) {
                        ("def", Some("unsafe"), _) | ("axiom", _, Some(true)) => {
                            kernel.add_untrusted(name, params, ty, value, true)?;
                        }
                        ("def", Some("partial"), _) => {
                            kernel.add_untrusted(name, params, ty, value, false)?;
                        }
                        ("def", Some("safe"), _) | ("axiom" | "opaque" | "thm", _, _) => {
                            kernel.add_declaration(
                                name,
                                params,
                                ty,
                                value,
                                tag == "def",
                                tag == "thm",
                            )?;
                        }
                        _ => return Err(invalid("invalid declaration safety")),
                    }
                    if tag == "def" {
                        let height = if data["hints"].as_str() == Some("abbrev") {
                            u64::MAX
                        } else {
                            data["hints"]["regular"].as_u64().unwrap_or(0)
                        };
                        kernel.set_height(name, height);
                    }
                    return Ok(true);
                }
                _ => return Err(invalid(format!("unsupported: declaration record {tag}"))),
            }
        }
        Ok(false)
    }
    fn simple_inductive(&self, kernel: &mut Kernel, data: &Value) -> Result<()> {
        fn array<'a>(data: &'a Value, key: &str) -> Result<&'a [Value]> {
            data[key]
                .as_array()
                .map(Vec::as_slice)
                .ok_or_else(|| invalid(format!("expected inductive {key} array")))
        }
        let types = array(data, "types")?;
        if types.len() != 1 || index(&types[0]["numNested"])? != 0 {
            return self.grouped_inductive(kernel, data);
        }
        let ty = &types[0];
        let ctors = array(data, "ctors")?;
        let num_params = index(&ty["numParams"])?;
        let num_indices = index(&ty["numIndices"])?;
        let name = |value: &Value| lookup(&self.names, value);
        let expr = |value: &Value| lookup(&self.exprs, value);
        let params = |decl: &Value| indices(&self.names, &decl["levelParams"]);
        let type_name = name(&ty["name"])?;
        let type_params = params(ty)?;
        if ty["isUnsafe"].as_bool() != Some(false)
            || indices(&self.names, &ty["all"])? != [type_name]
        {
            return Err(invalid("invalid enumeration metadata"));
        }
        let mut constructors = Vec::new();
        for (i, ctor) in ctors.iter().enumerate() {
            if ctor["isUnsafe"].as_bool() != Some(false)
                || index(&ctor["numParams"])? != num_params
                || index(&ctor["cidx"])? != i
                || name(&ctor["induct"])? != type_name
                || params(ctor)? != type_params
            {
                return Err(invalid("invalid enumeration constructor metadata"));
            }
            let fields = index(&ctor["numFields"])?;
            if fields > 512 {
                return Err(invalid("unsupported: more than 512 constructor fields"));
            }
            constructors.push((name(&ctor["name"])?, expr(&ctor["type"])?, fields));
        }
        if indices(&self.names, &ty["ctors"])?
            .iter()
            .ne(constructors.iter().map(|(name, _, _)| name))
        {
            return Err(invalid("invalid enumeration constructor list"));
        }
        let mut recursors = Vec::new();
        for rec in array(data, "recs")? {
            if rec["isUnsafe"].as_bool() != Some(false)
                || index(&rec["numParams"])? != num_params
                || index(&rec["numIndices"])? != num_indices
                || rec["numMotives"].as_u64() != Some(1)
                || index(&rec["numMinors"])? != ctors.len()
                || indices(&self.names, &rec["all"])? != [type_name]
            {
                return Err(invalid("invalid enumeration recursor metadata"));
            }
            let mut rules = Vec::new();
            for rule in array(rec, "rules")? {
                rules.push((
                    name(&rule["ctor"])?,
                    expr(&rule["rhs"])?,
                    index(&rule["nfields"])?,
                ));
            }
            recursors.push(SimpleRecursor {
                name: name(&rec["name"])?,
                params: params(rec)?,
                ty: expr(&rec["type"])?,
                k: rec["k"]
                    .as_bool()
                    .ok_or_else(|| invalid("invalid enumeration recursor K flag"))?,
                rules,
            });
        }
        kernel.add_simple_inductive(SimpleInductive {
            name: type_name,
            num_params,
            num_indices,
            params: type_params,
            ty: expr(&ty["type"])?,
            constructors,
            recursors,
        })
    }
    fn grouped_inductive(&self, kernel: &mut Kernel, data: &Value) -> Result<()> {
        let array = |key: &str| {
            data[key]
                .as_array()
                .ok_or_else(|| invalid(format!("expected {key} array")))
        };
        let name = |value: &Value| lookup(&self.names, value);
        let expr = |value: &Value| lookup(&self.exprs, value);
        let params = |decl: &Value| indices(&self.names, &decl["levelParams"]);
        let types = array("types")?;
        let ctors = array("ctors")?;
        let recs = array("recs")?;
        let members = types
            .iter()
            .map(|ty| name(&ty["name"]))
            .collect::<Result<Vec<_>>>()?;
        let mut block = Vec::new();
        let mut total = 0;
        for ty in types {
            let type_name = name(&ty["name"])?;
            if ty["isUnsafe"].as_bool() != Some(false)
                || indices(&self.names, &ty["all"])? != members
            {
                return Err(invalid("invalid inductive block membership"));
            }
            let type_params = params(ty)?;
            let num_params = index(&ty["numParams"])?;
            let mut constructors = Vec::new();
            for ctor in ctors {
                if name(&ctor["induct"])? != type_name {
                    continue;
                }
                if ctor["isUnsafe"].as_bool() != Some(false)
                    || index(&ctor["numParams"])? != num_params
                    || index(&ctor["cidx"])? != constructors.len()
                    || params(ctor)? != type_params
                {
                    return Err(invalid("invalid grouped constructor metadata"));
                }
                constructors.push((
                    name(&ctor["name"])?,
                    expr(&ctor["type"])?,
                    index(&ctor["numFields"])?,
                ));
            }
            let names = indices(&self.names, &ty["ctors"])?;
            if names
                .iter()
                .ne(constructors.iter().map(|(name, _, _)| name))
            {
                return Err(invalid("invalid grouped constructor membership"));
            }
            total += constructors.len();
            block.push((
                SimpleInductive {
                    name: type_name,
                    params: type_params,
                    ty: expr(&ty["type"])?,
                    num_params,
                    num_indices: index(&ty["numIndices"])?,
                    constructors,
                    recursors: Vec::new(),
                },
                index(&ty["numNested"])?,
            ));
        }
        if total != ctors.len() {
            return Err(invalid("orphan constructor in inductive block"));
        }
        let mut recursors = Vec::new();
        for rec in recs {
            if rec["isUnsafe"].as_bool() != Some(false)
                || indices(&self.names, &rec["all"])? != members
                || index(&rec["numMotives"])? != recs.len()
                || index(&rec["numParams"])? != block[0].0.num_params
            {
                return Err(invalid("invalid grouped recursor metadata"));
            }
            let rules = rec["rules"]
                .as_array()
                .ok_or_else(|| invalid("invalid grouped recursor rules"))?
                .iter()
                .map(|r| Ok((name(&r["ctor"])?, expr(&r["rhs"])?, index(&r["nfields"])?)))
                .collect::<Result<Vec<_>>>()?;
            recursors.push(SimpleRecursor {
                name: name(&rec["name"])?,
                params: params(rec)?,
                ty: expr(&rec["type"])?,
                k: rec["k"]
                    .as_bool()
                    .ok_or_else(|| invalid("invalid grouped recursor K flag"))?,
                rules,
            });
        }
        let total_rules = recursors.iter().map(|rec| rec.rules.len()).sum::<usize>();
        if recs
            .iter()
            .any(|rec| rec["numMinors"].as_u64() != Some(total_rules as u64))
        {
            return Err(invalid("invalid grouped recursor minor count"));
        }
        kernel.check_inductive_block(block, recursors)
    }
}

/// A name, level or expression record, read without the tables: scanning
/// lines can run on other threads, ahead of adding them in order.
pub(crate) enum Scanned {
    Name(u64, u64, Part),
    Level(u64, ScannedLevel),
    Expr(u64, ScannedExpr),
}

pub(crate) enum Part {
    Str(String),
    Num(u64),
}

pub(crate) enum ScannedLevel {
    Succ(u64),
    Param(u64),
    Max(u64, u64),
    Imax(u64, u64),
}

pub(crate) enum ScannedExpr {
    App(u64, u64),
    Lam(u64, u64),
    Pi(u64, u64),
    Bvar(u64),
    Sort(u64),
    Const(u64, Box<[u64]>),
    Let(u64, u64, u64),
    Proj(u64, u64, u64),
    Nat(String),
    Str(String),
}

/// Read a name, level or expression record: `None` for anything else or
/// anything unusual, left to the general path.
pub(crate) fn scan(line: &[u8]) -> Option<Scanned> {
    use super::fast::{Json, Scanner};
    let fields = Scanner::new(line).object::<2>()?;
    if let Some(id) = fields.number("ie") {
        let (tag, data) = fields.other("ie")?;
        let node = match tag {
            "app" => {
                let data = data.object::<2>()?;
                ScannedExpr::App(data.number("fn")?, data.number("arg")?)
            }
            "lam" | "forallE" => {
                let data = data.object::<4>()?;
                let (ty, body) = (data.number("type")?, data.number("body")?);
                if tag == "lam" {
                    ScannedExpr::Lam(ty, body)
                } else {
                    ScannedExpr::Pi(ty, body)
                }
            }
            "bvar" => ScannedExpr::Bvar(data.number()?),
            "sort" => ScannedExpr::Sort(data.number()?),
            "const" => {
                let data = data.object::<2>()?;
                let name = data.number("name")?;
                let mut us = Vec::new();
                data.get("us")?.numbers(&mut us)?;
                ScannedExpr::Const(name, us.into_boxed_slice())
            }
            "letE" => {
                let data = data.object::<5>()?;
                ScannedExpr::Let(data.number("type")?, data.number("value")?, data.number("body")?)
            }
            "proj" => {
                let data = data.object::<3>()?;
                ScannedExpr::Proj(data.number("typeName")?, data.number("idx")?, data.number("struct")?)
            }
            "natVal" => {
                let Json::Str(digits) = data else {
                    return None;
                };
                ScannedExpr::Nat(digits.to_owned())
            }
            "strVal" => {
                let Json::Str(text) = data else {
                    return None;
                };
                ScannedExpr::Str(text.to_owned())
            }
            _ => return None,
        };
        return Some(Scanned::Expr(id, node));
    }
    if let Some(id) = fields.number("in") {
        let (tag, data) = fields.other("in")?;
        let data = data.object::<2>()?;
        let parent = data.number("pre")?;
        let part = match tag {
            "str" => {
                let Json::Str(part) = data.get("str")? else {
                    return None;
                };
                Part::Str(part.to_owned())
            }
            "num" => Part::Num(data.number("i")?),
            _ => return None,
        };
        return Some(Scanned::Name(id, parent, part));
    }
    if let Some(id) = fields.number("il") {
        let (tag, data) = fields.other("il")?;
        let item = match tag {
            "succ" => ScannedLevel::Succ(data.number()?),
            "param" => ScannedLevel::Param(data.number()?),
            "max" | "imax" => {
                let mut pair = Vec::new();
                data.numbers(&mut pair)?;
                let [a, b] = pair[..] else {
                    return None;
                };
                if tag == "max" {
                    ScannedLevel::Max(a, b)
                } else {
                    ScannedLevel::Imax(a, b)
                }
            }
            _ => return None,
        };
        return Some(Scanned::Level(id, item));
    }
    None
}
