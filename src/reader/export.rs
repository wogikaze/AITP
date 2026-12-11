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

    fn reserve(&mut self, cap: usize) {
        self.dense.reserve(cap);
    }

    fn get(&self, index: usize) -> Option<&T> {
        if let Some(Some(value)) = self.dense.get(index) {
            return Some(value);
        }
        if self.sparse.is_empty() {
            None
        } else {
            self.sparse.get(&index)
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
    /// Reusable scratch buffers for zero-allocation fast-path loading.
    name_buf: String,
    u64_buf: Vec<u64>,
    level_buf: Vec<Level>,
    empty_levels: crate::arena::level::Levels,
    /// Diagnostics for the declaration being checked.
    declaration: Option<crate::diag::DeclarationStart>,
}

fn invalid(message: impl Into<String>) -> Error {
    Error::new(message.into())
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

    pub(crate) fn reserve(&mut self, file_bytes: u64) {
        let est_exprs = usize::try_from(file_bytes / 56).unwrap_or(0).min(1 << 25);
        self.exprs.reserve(est_exprs);
        self.names.reserve((est_exprs / 8).max(64));
        self.levels.reserve((est_exprs / 64).max(32));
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
            name_buf: String::with_capacity(128),
            u64_buf: Vec::with_capacity(8),
            level_buf: Vec::with_capacity(8),
            empty_levels: crate::arena::level::Levels::empty(),
            declaration: None,
        })
    }

    /// Single-pass, zero-allocation fast path for name, level, and expression
    /// records on `&[u8]`. Returns `None` for declarations or anything unusual,
    /// leaving `Export` and `Kernel` untouched so `serde_json` handles it.
    pub(crate) fn scan_and_apply(&mut self, kernel: &mut Kernel, line: &[u8]) -> Option<()> {
        use super::fast::Scanner;
        use std::fmt::Write as _;

        enum Parsed<'a> {
            App(u64, u64),
            Lam(u64, u64),
            Pi(u64, u64),
            Bvar(u64),
            Sort(u64),
            Const(u64), // level indices stored in `u64_buf`
            Let(u64, u64, u64),
            Proj(u64, u64, u64),
            Nat(&'a str),
            Str(&'a str),
            NameStr(u64, &'a str),
            NameNum(u64, u64),
            Level(ScannedLevel),
        }

        fn parse_payload<'a>(
            tag: &[u8],
            s: &mut Scanner<'a>,
            u64_buf: &mut Vec<u64>,
        ) -> Option<(&'static [u8], Parsed<'a>)> {
            match tag {
                b"app" => {
                    s.eat(b'{')?;
                    let (mut seen, mut f, mut a) = (0u8, 0u64, 0u64);
                    for _ in 0..2 {
                        match s.string_bytes()? {
                            b"fn" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                f = s.number()?;
                                seen |= 1;
                            }
                            b"arg" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                a = s.number()?;
                                seen |= 2;
                            }
                            _ => return None,
                        }
                        if seen != 3 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"ie", Parsed::App(f, a)))
                }
                b"lam" | b"forallE" => {
                    s.eat(b'{')?;
                    let (mut seen, mut ty, mut body) = (0u8, 0u64, 0u64);
                    for _ in 0..4 {
                        match s.string_bytes()? {
                            b"type" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                ty = s.number()?;
                                seen |= 1;
                            }
                            b"body" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                body = s.number()?;
                                seen |= 2;
                            }
                            b"name" if seen & 4 == 0 => {
                                s.eat(b':')?;
                                s.number()?;
                                seen |= 4;
                            }
                            b"binderInfo" if seen & 8 == 0 => {
                                s.eat(b':')?;
                                // Validate UTF-8 only if non-ASCII; standard values are ASCII.
                                let bi = s.string_bytes()?;
                                if !bi.is_ascii() {
                                    std::str::from_utf8(bi).ok()?;
                                }
                                seen |= 8;
                            }
                            _ => return None,
                        }
                        if seen != 15 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    let p = if tag == b"lam" {
                        Parsed::Lam(ty, body)
                    } else {
                        Parsed::Pi(ty, body)
                    };
                    Some((b"ie", p))
                }
                b"bvar" => Some((b"ie", Parsed::Bvar(s.number()?))),
                b"sort" => Some((b"ie", Parsed::Sort(s.number()?))),
                b"const" => {
                    s.eat(b'{')?;
                    let (mut seen, mut name) = (0u8, 0u64);
                    for _ in 0..2 {
                        match s.string_bytes()? {
                            b"name" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                name = s.number()?;
                                seen |= 1;
                            }
                            b"us" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                s.number_array(u64_buf)?;
                                seen |= 2;
                            }
                            _ => return None,
                        }
                        if seen != 3 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"ie", Parsed::Const(name)))
                }
                b"letE" => {
                    s.eat(b'{')?;
                    let (mut seen, mut ty, mut val, mut body) = (0u8, 0u64, 0u64, 0u64);
                    for _ in 0..5 {
                        match s.string_bytes()? {
                            b"type" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                ty = s.number()?;
                                seen |= 1;
                            }
                            b"value" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                val = s.number()?;
                                seen |= 2;
                            }
                            b"body" if seen & 4 == 0 => {
                                s.eat(b':')?;
                                body = s.number()?;
                                seen |= 4;
                            }
                            b"name" if seen & 8 == 0 => {
                                s.eat(b':')?;
                                s.number()?;
                                seen |= 8;
                            }
                            b"nondep" if seen & 16 == 0 => {
                                s.eat(b':')?;
                                s.bool_val()?;
                                seen |= 16;
                            }
                            _ => return None,
                        }
                        if seen != 31 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"ie", Parsed::Let(ty, val, body)))
                }
                b"proj" => {
                    s.eat(b'{')?;
                    let (mut seen, mut tn, mut idx, mut st) = (0u8, 0u64, 0u64, 0u64);
                    for _ in 0..3 {
                        match s.string_bytes()? {
                            b"typeName" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                tn = s.number()?;
                                seen |= 1;
                            }
                            b"idx" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                idx = s.number()?;
                                seen |= 2;
                            }
                            b"struct" if seen & 4 == 0 => {
                                s.eat(b':')?;
                                st = s.number()?;
                                seen |= 4;
                            }
                            _ => return None,
                        }
                        if seen != 7 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"ie", Parsed::Proj(tn, idx, st)))
                }
                b"natVal" => Some((b"ie", Parsed::Nat(s.string()?))),
                b"strVal" => Some((b"ie", Parsed::Str(s.string()?))),
                b"str" => {
                    s.eat(b'{')?;
                    let (mut seen, mut pre, mut part) = (0u8, 0u64, "");
                    for _ in 0..2 {
                        match s.string_bytes()? {
                            b"pre" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                pre = s.number()?;
                                seen |= 1;
                            }
                            b"str" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                part = s.string()?;
                                seen |= 2;
                            }
                            _ => return None,
                        }
                        if seen != 3 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"in", Parsed::NameStr(pre, part)))
                }
                b"num" => {
                    s.eat(b'{')?;
                    let (mut seen, mut pre, mut i) = (0u8, 0u64, 0u64);
                    for _ in 0..2 {
                        match s.string_bytes()? {
                            b"pre" if seen & 1 == 0 => {
                                s.eat(b':')?;
                                pre = s.number()?;
                                seen |= 1;
                            }
                            b"i" if seen & 2 == 0 => {
                                s.eat(b':')?;
                                i = s.number()?;
                                seen |= 2;
                            }
                            _ => return None,
                        }
                        if seen != 3 {
                            s.eat(b',')?;
                        }
                    }
                    s.eat(b'}')?;
                    Some((b"in", Parsed::NameNum(pre, i)))
                }
                b"succ" => Some((b"il", Parsed::Level(ScannedLevel::Succ(s.number()?)))),
                b"param" => Some((b"il", Parsed::Level(ScannedLevel::Param(s.number()?)))),
                b"max" | b"imax" => {
                    s.number_array(u64_buf)?;
                    let [a, b] = u64_buf[..] else {
                        return None;
                    };
                    let l = if tag == b"max" {
                        ScannedLevel::Max(a, b)
                    } else {
                        ScannedLevel::Imax(a, b)
                    };
                    Some((b"il", Parsed::Level(l)))
                }
                _ => None,
            }
        }

        let mut s = Scanner::new(line);
        s.eat(b'{')?;
        let k1 = s.string_bytes()?;
        s.eat(b':')?;
        let (id, parsed) = if matches!(k1, b"ie" | b"in" | b"il") {
            let id = s.number()?;
            s.eat(b',')?;
            let tag = s.string_bytes()?;
            s.eat(b':')?;
            let (kind, parsed) = parse_payload(tag, &mut s, &mut self.u64_buf)?;
            if kind != k1 {
                return None;
            }
            s.eat(b'}')?;
            if !s.at_end() {
                return None;
            }
            (id, parsed)
        } else {
            let (kind, parsed) = parse_payload(k1, &mut s, &mut self.u64_buf)?;
            s.eat(b',')?;
            let k2 = s.string_bytes()?;
            if k2 != kind {
                return None;
            }
            s.eat(b':')?;
            let id = s.number()?;
            s.eat(b'}')?;
            if !s.at_end() {
                return None;
            }
            (id, parsed)
        };

        let index = |n: u64| usize::try_from(n).ok();
        let id = index(id)?;
        match parsed {
            Parsed::NameStr(parent, part) => {
                if self.names.get(id).is_some() {
                    return None;
                }
                let parent = self.names.get(index(parent)?)?.as_str();
                self.name_buf.clear();
                self.name_buf.push_str(parent);
                let _ = write!(self.name_buf, "s{}:{part}", part.len());
                let name = Name::new(&self.name_buf);
                self.names.put(id, name).ok()?;
                return Some(());
            }
            Parsed::NameNum(parent, num) => {
                if self.names.get(id).is_some() {
                    return None;
                }
                let parent = self.names.get(index(parent)?)?.as_str();
                let num = index(num)?;
                self.name_buf.clear();
                self.name_buf.push_str(parent);
                let _ = write!(self.name_buf, "n{num}:");
                let name = Name::new(&self.name_buf);
                self.names.put(id, name).ok()?;
                return Some(());
            }
            Parsed::Level(item) => {
                if self.levels.get(id).is_some() {
                    return None;
                }
                let level = |n: u64| self.levels.get(index(n)?).cloned();
                let item = match item {
                    ScannedLevel::Succ(a) => Level::Succ(Box::new(level(a)?)),
                    ScannedLevel::Param(n) => Level::Param(*self.names.get(index(n)?)?),
                    ScannedLevel::Max(a, b) => Level::max(level(a)?, level(b)?),
                    ScannedLevel::Imax(a, b) => Level::imax(level(a)?, level(b)?),
                };
                self.levels.put(id, item).ok()?;
                return Some(());
            }
            expr_parsed => {
                if self.exprs.get(id).is_some() {
                    return None;
                }
                let expr = |exprs: &Table<ExprId>, n: u64| exprs.get(index(n)?).copied();
                let node = match expr_parsed {
                    Parsed::App(f, a) => Node::App(expr(&self.exprs, f)?, expr(&self.exprs, a)?),
                    Parsed::Lam(t, b) => Node::Lam(expr(&self.exprs, t)?, expr(&self.exprs, b)?),
                    Parsed::Pi(t, b) => Node::Pi(expr(&self.exprs, t)?, expr(&self.exprs, b)?),
                    Parsed::Bvar(n) => Node::Bvar(index(n)?),
                    Parsed::Sort(l) => Node::Sort(crate::arena::level::Univ::from(
                        self.levels.get(index(l)?)?.clone(),
                    )),
                    Parsed::Const(name) => {
                        let name = *self.names.get(index(name)?)?;
                        let levels = if self.u64_buf.is_empty() {
                            self.empty_levels
                        } else {
                            self.level_buf.clear();
                            for &u in &self.u64_buf {
                                self.level_buf.push(self.levels.get(index(u)?)?.clone());
                            }
                            crate::arena::level::Levels::from(self.level_buf.as_slice())
                        };
                        Node::Const(name, levels)
                    }
                    Parsed::Let(t, v, b) => Node::Let(
                        expr(&self.exprs, t)?,
                        expr(&self.exprs, v)?,
                        expr(&self.exprs, b)?,
                    ),
                    Parsed::Proj(name, idx, e) => Node::Proj(
                        *self.names.get(index(name)?)?,
                        u32::try_from(idx).ok()?,
                        expr(&self.exprs, e)?,
                    ),
                    Parsed::Nat(digits) => {
                        let term = kernel.lower_nat_literal(digits).ok()?;
                        self.exprs.put(id, term).ok()?;
                        return Some(());
                    }
                    Parsed::Str(text) => Node::String(crate::arena::lit::StrLit::new(text)),
                    Parsed::NameStr(..) | Parsed::NameNum(..) | Parsed::Level(..) => {
                        unreachable!()
                    }
                };
                let term = kernel.intern(node);
                self.exprs.put(id, term).ok()?;
                Some(())
            }
        }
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
                self.name_buf.clear();
                self.name_buf.push_str(parent);
                match part {
                    Part::Str(part) => {
                        use std::fmt::Write as _;
                        let _ = write!(self.name_buf, "s{}:{part}", part.len());
                    }
                    Part::Num(i) => {
                        use std::fmt::Write as _;
                        let _ = write!(self.name_buf, "n{}:", index(i)?);
                    }
                }
                self.names.put(id, Name::new(&self.name_buf)).ok()?;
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
                    ScannedLevel::Max(a, b) => Level::max(level(a)?, level(b)?),
                    ScannedLevel::Imax(a, b) => Level::imax(level(a)?, level(b)?),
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
                let levels = if us.is_empty() {
                    self.empty_levels
                } else {
                    self.level_buf.clear();
                    for &u in us.iter() {
                        self.level_buf.push(self.levels.get(index(u)?)?.clone());
                    }
                    crate::arena::level::Levels::from(self.level_buf.as_slice())
                };
                Node::Const(name, levels)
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
            ScannedExpr::Str(text) => Node::String(crate::arena::lit::StrLit::new(&text)),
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
                "max" => Level::max(level(&data[0])?, level(&data[1])?),
                "imax" => Level::imax(level(&data[0])?, level(&data[1])?),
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
                "strVal" => Node::String(crate::arena::lit::StrLit::new(
                    data.as_str()
                        .ok_or_else(|| invalid("expected string literal"))?,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_sparse_entries_survive_dense_growth() {
        let mut table = Table::with(0, "zero");
        // Far beyond DENSE_SLACK so it lands in `sparse`.
        let far = DENSE_SLACK + 500;
        table.put(far, "far").unwrap();
        assert_eq!(table.get(far), Some(&"far"));
        // Grow `dense` in steps until it covers `far`.
        let mut cur = 0;
        while cur <= far + 10 {
            cur += DENSE_SLACK / 2;
            if cur == far {
                cur += 1;
            }
            table.put(cur, "dense").unwrap();
        }
        assert!(table.dense.len() > far);
        // The sparse entry must still be visible and reject duplicates.
        assert_eq!(table.get(far), Some(&"far"));
        assert!(table.put(far, "dup").is_err());
    }
}
