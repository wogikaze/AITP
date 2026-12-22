use super::Kernel;
use crate::{
    arena::{
        level::{LevelNode, Univ},
        name::Name,
    },
    error::{ErrKind, Error, Result},
};
use std::collections::BTreeMap;
use std::mem::MaybeUninit;

const INLINE_PARAMS: usize = 16;

/// Stack-backed set of universe parameters (zero heap allocation and zero
/// memset for `<= 16` parameters, automatic `Vec` fallback beyond that).
struct NameBuf {
    inline: [MaybeUninit<Name>; INLINE_PARAMS],
    len: usize,
    overflow: Vec<Name>,
}

impl NameBuf {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; INLINE_PARAMS],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[Name] {
        if self.overflow.is_empty() {
            unsafe { std::slice::from_raw_parts(self.inline.as_ptr() as *const Name, self.len) }
        } else {
            &self.overflow
        }
    }

    #[inline]
    fn contains(&self, name: Name) -> bool {
        self.as_slice().contains(&name)
    }

    #[inline]
    fn push(&mut self, name: Name) {
        if self.overflow.is_empty() && self.len < INLINE_PARAMS {
            self.inline[self.len].write(name);
            self.len += 1;
        } else {
            if self.overflow.is_empty() {
                self.overflow.reserve(INLINE_PARAMS * 2);
                let slice = unsafe {
                    std::slice::from_raw_parts(self.inline.as_ptr() as *const Name, self.len)
                };
                self.overflow.extend_from_slice(slice);
            }
            self.overflow.push(name);
            self.len += 1;
        }
    }

    #[inline]
    fn pop(&mut self) {
        self.len -= 1;
        if !self.overflow.is_empty() {
            self.overflow.pop();
        }
    }
}

/// Stack-backed normal form `max(constant, p_1 + k_1, ..., p_n + k_n)` with
/// zero heap allocation and zero memset for `<= 16` distinct universe parameters.
struct Maximum {
    constant: usize,
    inline: [MaybeUninit<(Name, usize)>; INLINE_PARAMS],
    len: usize,
    overflow: Vec<(Name, usize)>,
}

impl Maximum {
    #[inline]
    fn new() -> Self {
        Self {
            constant: 0,
            inline: [const { MaybeUninit::uninit() }; INLINE_PARAMS],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[(Name, usize)] {
        if self.overflow.is_empty() {
            unsafe {
                std::slice::from_raw_parts(self.inline.as_ptr() as *const (Name, usize), self.len)
            }
        } else {
            &self.overflow
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [(Name, usize)] {
        if self.overflow.is_empty() {
            unsafe {
                std::slice::from_raw_parts_mut(
                    self.inline.as_mut_ptr() as *mut (Name, usize),
                    self.len,
                )
            }
        } else {
            &mut self.overflow
        }
    }

    #[inline]
    fn insert_param(&mut self, name: Name, offset: usize) {
        for (n, off) in self.as_mut_slice() {
            if *n == name {
                if offset > *off {
                    *off = offset;
                }
                return;
            }
        }
        if self.overflow.is_empty() && self.len < INLINE_PARAMS {
            self.inline[self.len].write((name, offset));
            self.len += 1;
        } else {
            if self.overflow.is_empty() {
                self.overflow.reserve(INLINE_PARAMS * 2);
                let slice = unsafe {
                    std::slice::from_raw_parts(
                        self.inline.as_ptr() as *const (Name, usize),
                        self.len,
                    )
                };
                self.overflow.extend_from_slice(slice);
            }
            self.overflow.push((name, offset));
            self.len += 1;
        }
    }

    /// Drop the constant when a parameter term always reaches it: `p + k` is
    /// at least `k + 1` for a parameter known to be positive (`p ∈ pos`), else `k`.
    #[inline]
    fn canonicalize(&mut self, pos: Option<&NameBuf>) {
        if self.constant == 0 {
            return;
        }
        let c = self.constant;
        let subsumed = match pos {
            Some(p) => self
                .as_slice()
                .iter()
                .any(|&(name, offset)| c <= offset + usize::from(p.contains(name))),
            None => self.as_slice().iter().any(|&(_, offset)| c <= offset),
        };
        if subsumed {
            self.constant = 0;
        }
    }

    #[inline]
    fn equals_canonical(&mut self, other: &mut Self, pos: Option<&NameBuf>) -> bool {
        if self.len != other.len {
            return false;
        }
        self.canonicalize(pos);
        other.canonicalize(pos);
        if self.constant != other.constant {
            return false;
        }
        if self.len > 1 {
            self.as_mut_slice().sort_unstable_by_key(|&(n, _)| n.raw());
            other.as_mut_slice().sort_unstable_by_key(|&(n, _)| n.raw());
        }
        self.as_slice() == other.as_slice()
    }
}

#[derive(Clone, Copy)]
enum ZeroClass {
    AlwaysZero,
    NeverZero,
    Unknown(Name),
}

/// Single-pass O(|tree|) scan finding an undecided parameter `p` on the right
/// side of a live `Imax` under `(zero, pos)`. Returns `None` when every live
/// `Imax` is already determined to be either `AlwaysZero` or `NeverZero`.
fn scan_imax(level: Univ, zero: &NameBuf, pos: &NameBuf) -> (ZeroClass, Option<Name>) {
    if !level.has_param() {
        return (
            if always_zero(level) {
                ZeroClass::AlwaysZero
            } else {
                ZeroClass::NeverZero
            },
            None,
        );
    }
    match level.node() {
        LevelNode::Zero => (ZeroClass::AlwaysZero, None),
        LevelNode::Param(name) => {
            if zero.contains(name) {
                (ZeroClass::AlwaysZero, None)
            } else if pos.contains(name) {
                (ZeroClass::NeverZero, None)
            } else {
                (ZeroClass::Unknown(name), None)
            }
        }
        LevelNode::Succ(a) => {
            let (_, guard) = scan_imax(a, zero, pos);
            (ZeroClass::NeverZero, guard)
        }
        LevelNode::Max(a, b) => {
            let (ca, ga) = scan_imax(a, zero, pos);
            if ga.is_some() {
                return (ZeroClass::NeverZero, ga);
            }
            let (cb, gb) = scan_imax(b, zero, pos);
            if gb.is_some() {
                return (ZeroClass::NeverZero, gb);
            }
            let cls = match (ca, cb) {
                (ZeroClass::NeverZero, _) | (_, ZeroClass::NeverZero) => ZeroClass::NeverZero,
                (ZeroClass::AlwaysZero, ZeroClass::AlwaysZero) => ZeroClass::AlwaysZero,
                (ZeroClass::Unknown(p), _) | (_, ZeroClass::Unknown(p)) => ZeroClass::Unknown(p),
            };
            (cls, None)
        }
        LevelNode::Imax(a, b) => {
            let (cb, gb) = scan_imax(b, zero, pos);
            if gb.is_some() {
                return (ZeroClass::NeverZero, gb);
            }
            match cb {
                ZeroClass::AlwaysZero => (ZeroClass::AlwaysZero, None),
                ZeroClass::Unknown(p) => (ZeroClass::Unknown(p), Some(p)),
                ZeroClass::NeverZero => {
                    let (_, ga) = scan_imax(a, zero, pos);
                    (ZeroClass::NeverZero, ga)
                }
            }
        }
    }
}

/// Whether `level` is guaranteed 0 when all parameters in `zero` are 0.
fn is_zero_under(level: Univ, zero: &NameBuf) -> bool {
    match level.node() {
        LevelNode::Zero => true,
        LevelNode::Succ(_) => false,
        LevelNode::Param(name) => zero.contains(name),
        LevelNode::Max(a, b) => is_zero_under(a, zero) && is_zero_under(b, zero),
        LevelNode::Imax(_, b) => is_zero_under(b, zero),
    }
}

impl Kernel {
    pub(super) fn validate_level(&mut self, level: Univ, depth: usize) -> Result<()> {
        if !level.has_param() {
            return Ok(());
        }
        self.tick(depth)?;
        match level.node() {
            LevelNode::Param(name) if !self.params.contains(name) => Err(Error::kinded(
                ErrKind::UndeclaredUniverseParameter,
                format!("undeclared universe parameter {}", name.as_str()),
            )),
            LevelNode::Succ(a) => self.validate_level(a, depth + 1),
            LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                self.validate_level(a, depth + 1)?;
                self.validate_level(b, depth + 1)
            }
            _ => Ok(()),
        }
    }

    pub(super) fn level_eq(&mut self, a: Univ, b: Univ) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        let _frame = crate::diag::enter(crate::diag::Phase::LevelEq, 0, 0);
        if a.is_zero() {
            return Ok(always_zero(b));
        }
        if b.is_zero() {
            return Ok(always_zero(a));
        }
        // Single-pass fast path when neither level contains an undecided `imax`
        // (covers ~95% of `level_eq` calls with 1 tree walk and 0 allocations).
        let mut ma = Maximum::new();
        if self.accumulate_no_imax(a, 0, &mut ma, 0)? {
            let mut mb = Maximum::new();
            if self.accumulate_no_imax(b, 0, &mut mb, 0)? {
                return Ok(ma.equals_canonical(&mut mb, None));
            }
        }
        // The case split below is exponential in the number of undecided
        // `imax` guards. Levels with many parameters go straight to the
        // canonical form instead of spending the whole budget first.
        if too_many_params(a, 16) || too_many_params(b, 16) {
            return Ok(canonical_normalize(a) == canonical_normalize(b));
        }
        let mut zero = NameBuf::new();
        let mut pos = NameBuf::new();
        let mut budget = 4096usize;
        match self.compare_levels(a, b, &mut zero, &mut pos, 0, &mut budget)? {
            Some(equal) => Ok(equal),
            // The case split on undecided `imax` guards is exponential in the
            // number of guards. Fall back to the canonical form that the
            // official kernel uses once the split budget is spent.
            None => Ok(canonical_normalize(a) == canonical_normalize(b)),
        }
    }

    /// Accumulate `level` into `out` if it has no undecided `Imax`; returns
    /// `Ok(false)` as soon as an undecided `Imax` is encountered.
    fn accumulate_no_imax(
        &mut self,
        level: Univ,
        offset: usize,
        out: &mut Maximum,
        depth: usize,
    ) -> Result<bool> {
        self.tick(depth)?;
        match level.node() {
            LevelNode::Zero => {
                if offset > out.constant {
                    out.constant = offset;
                }
                Ok(true)
            }
            LevelNode::Param(name) => {
                out.insert_param(name, offset);
                Ok(true)
            }
            LevelNode::Succ(a) => self.accumulate_no_imax(a, offset + 1, out, depth + 1),
            LevelNode::Max(a, b) => Ok(self.accumulate_no_imax(a, offset, out, depth + 1)?
                && self.accumulate_no_imax(b, offset, out, depth + 1)?),
            LevelNode::Imax(a, b) => {
                if always_zero(b) {
                    if offset > out.constant {
                        out.constant = offset;
                    }
                    Ok(true)
                } else if never_zero(b) {
                    Ok(self.accumulate_no_imax(a, offset, out, depth + 1)?
                        && self.accumulate_no_imax(b, offset, out, depth + 1)?)
                } else {
                    Ok(false)
                }
            }
        }
    }

    fn compare_levels(
        &mut self,
        a: Univ,
        b: Univ,
        zero: &mut NameBuf,
        pos: &mut NameBuf,
        depth: usize,
        budget: &mut usize,
    ) -> Result<Option<bool>> {
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        self.tick(depth)?;
        let guard = scan_imax(a, zero, pos)
            .1
            .or_else(|| scan_imax(b, zero, pos).1);
        let Some(name) = guard else {
            let mut ma = Maximum::new();
            let mut mb = Maximum::new();
            self.accumulate_maximum(a, 0, zero, &mut ma, 0)?;
            self.accumulate_maximum(b, 0, zero, &mut mb, 0)?;
            return Ok(Some(ma.equals_canonical(&mut mb, Some(pos))));
        };
        // Branch 1: `name >= 1` (`pos`) — collapses nested `imax` chains to `max` immediately.
        pos.push(name);
        let eq_pos = self.compare_levels(a, b, zero, pos, depth + 1, budget)?;
        pos.pop();
        match eq_pos {
            Some(false) => return Ok(Some(false)),
            None => return Ok(None),
            Some(true) => {}
        }
        // Branch 2: `name == 0` (`zero`) — collapses nested `imax` chains to `0` immediately.
        zero.push(name);
        let eq_zero = self.compare_levels(a, b, zero, pos, depth + 1, budget);
        zero.pop();
        eq_zero
    }

    fn accumulate_maximum(
        &mut self,
        level: Univ,
        offset: usize,
        zero: &NameBuf,
        out: &mut Maximum,
        depth: usize,
    ) -> Result<()> {
        self.tick(depth)?;
        match level.node() {
            LevelNode::Zero => {
                if offset > out.constant {
                    out.constant = offset;
                }
            }
            LevelNode::Param(name) => {
                if zero.contains(name) {
                    if offset > out.constant {
                        out.constant = offset;
                    }
                } else {
                    out.insert_param(name, offset);
                }
            }
            LevelNode::Succ(a) => {
                self.accumulate_maximum(a, offset + 1, zero, out, depth + 1)?;
            }
            LevelNode::Max(a, b) => {
                self.accumulate_maximum(a, offset, zero, out, depth + 1)?;
                self.accumulate_maximum(b, offset, zero, out, depth + 1)?;
            }
            LevelNode::Imax(a, b) => {
                if is_zero_under(b, zero) {
                    if offset > out.constant {
                        out.constant = offset;
                    }
                } else {
                    self.accumulate_maximum(a, offset, zero, out, depth + 1)?;
                    self.accumulate_maximum(b, offset, zero, out, depth + 1)?;
                }
            }
        }
        Ok(())
    }
}

/// Canonical form of a universe level, after Yoan Géran's "A Canonical Form
/// for Universe Levels in Impredicative Type Theory" (the algorithm of Lean's
/// `Level.Canonical.normalize`). Unlike the `imax` case split above, it is
/// linear in the size of the level and decides the same equivalence relation
/// as the official kernel.
#[derive(Clone, PartialEq, Eq)]
struct CanonVar {
    var: u32,
    offset: usize,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct CanonNode {
    constant: usize,
    vars: Vec<CanonVar>,
}

impl CanonNode {
    fn is_empty(&self) -> bool {
        self.constant == 0 && self.vars.is_empty()
    }
}

type CanonLevel = BTreeMap<Vec<u32>, CanonNode>;

fn canon_ordered_insert(v: u32, path: &[u32]) -> Option<Vec<u32>> {
    let pos = path.partition_point(|&x| x < v);
    if path.get(pos) == Some(&v) {
        return None;
    }
    let mut out = Vec::with_capacity(path.len() + 1);
    out.extend_from_slice(&path[..pos]);
    out.push(v);
    out.extend_from_slice(&path[pos..]);
    Some(out)
}

fn canon_add_var_list(vars: &mut Vec<CanonVar>, v: u32, k: usize) {
    let pos = vars.partition_point(|x| x.var < v);
    if vars.get(pos).is_some_and(|x| x.var == v) {
        vars[pos].offset = vars[pos].offset.max(k);
    } else {
        vars.insert(pos, CanonVar { var: v, offset: k });
    }
}

fn canon_add_const(acc: &mut CanonLevel, k: usize, path: &[u32]) {
    if k == 0 || (k == 1 && !path.is_empty()) {
        return;
    }
    let node = acc.entry(path.to_vec()).or_default();
    node.constant = node.constant.max(k);
}

fn canon_add_var(acc: &mut CanonLevel, v: u32, k: usize, path: &[u32]) {
    let node = acc.entry(path.to_vec()).or_default();
    canon_add_var_list(&mut node.vars, v, k);
}

fn canon_add_node(acc: &mut CanonLevel, v: u32, k: usize, path: &[u32]) {
    let node = acc.entry(path.to_vec()).or_default();
    canon_add_var_list(&mut node.vars, v, k);
}

fn canon_normalize_aux(level: Univ, path: &[u32], k: usize, acc: &mut CanonLevel) {
    match level.node() {
        LevelNode::Zero => canon_add_const(acc, k, path),
        LevelNode::Succ(u) => canon_normalize_aux(u, path, k + 1, acc),
        LevelNode::Max(u, v) => {
            canon_normalize_aux(u, path, k, acc);
            canon_normalize_aux(v, path, k, acc);
        }
        LevelNode::Param(name) => {
            let v = name.raw();
            if let Some(path2) = canon_ordered_insert(v, path) {
                canon_add_const(acc, k, path);
                canon_add_node(acc, v, k, &path2);
            } else if k != 0 {
                canon_add_var(acc, v, k, path);
            }
        }
        LevelNode::Imax(u, v) => match v.node() {
            LevelNode::Zero => canon_add_const(acc, k, path),
            LevelNode::Succ(w) => {
                canon_normalize_aux(u, path, k, acc);
                canon_normalize_aux(w, path, k + 1, acc);
            }
            LevelNode::Max(a, b) => {
                canon_normalize_aux(Univ::imax(u, a), path, k, acc);
                canon_normalize_aux(Univ::imax(u, b), path, k, acc);
            }
            LevelNode::Imax(a, b) => {
                canon_normalize_aux(Univ::imax(u, b), path, k, acc);
                canon_normalize_aux(Univ::imax(a, b), path, k, acc);
            }
            LevelNode::Param(name) => {
                let v = name.raw();
                if let Some(path2) = canon_ordered_insert(v, path) {
                    canon_add_const(acc, k, path);
                    canon_add_node(acc, v, k, &path2);
                    canon_normalize_aux(u, &path2, k, acc);
                } else {
                    if k != 0 {
                        canon_add_var(acc, v, k, path);
                    }
                    canon_normalize_aux(u, path, k, acc);
                }
            }
        },
    }
}

fn canon_subset(a: &[u32], b: &[u32]) -> bool {
    let mut xs = a;
    let mut ys = b;
    loop {
        match (xs.first(), ys.first()) {
            (None, _) => return true,
            (Some(_), None) => return false,
            (Some(&x), Some(&y)) => {
                if x < y {
                    return false;
                }
                if x == y {
                    xs = &xs[1..];
                }
                ys = &ys[1..];
            }
        }
    }
}

fn canon_subsume_vars(xs: &[CanonVar], ys: &[CanonVar]) -> Vec<CanonVar> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < xs.len() {
        if j >= ys.len() {
            out.extend_from_slice(&xs[i..]);
            break;
        }
        let x = &xs[i];
        let y = &ys[j];
        if x.var < y.var {
            out.push(x.clone());
            i += 1;
        } else if x.var == y.var {
            if x.offset > y.offset {
                out.push(x.clone());
            }
            i += 1;
            j += 1;
        } else {
            j += 1;
        }
    }
    out
}

fn canon_subsume_by(n1: &CanonNode, same: bool, n2: &CanonNode) -> CanonNode {
    let mut out = n1.clone();
    let dominated = out.constant == 0
        || ((same || out.constant > n2.constant)
            && (n2.vars.is_empty()
                || out.constant
                    > n2.vars.iter().map(|v| v.offset).max().unwrap_or(0).saturating_add(1)));
    if !dominated {
        out.constant = 0;
    }
    if !same && !n2.vars.is_empty() {
        out.vars = canon_subsume_vars(&out.vars, &n2.vars);
    }
    out
}

fn canon_subsume(p1: &[u32], n1: &CanonNode, p2: &[u32], n2: &CanonNode) -> CanonNode {
    if canon_subset(p2, p1) {
        canon_subsume_by(n1, p1.len() == p2.len(), n2)
    } else {
        n1.clone()
    }
}

fn canonical_normalize(level: Univ) -> CanonLevel {
    let mut acc = CanonLevel::new();
    canon_normalize_aux(level, &[], 0, &mut acc);
    // `subsumption`: drop every part of a node dominated by another entry.
    let entries: Vec<(Vec<u32>, CanonNode)> =
        acc.iter().map(|(p, n)| (p.clone(), n.clone())).collect();
    for (p1, n1) in entries {
        let mut n = n1;
        for (p2, n2) in acc.iter() {
            n = canon_subsume(&p1, &n, p2, n2);
        }
        if n.is_empty() {
            acc.remove(&p1);
        } else {
            acc.insert(p1, n);
        }
    }
    acc
}

/// Whether `level` mentions more than `limit` distinct universe parameters.
fn too_many_params(level: Univ, limit: usize) -> bool {
    use crate::hash::HashSet;
    let mut names = NameBuf::new();
    let mut seen: HashSet<u32> = HashSet::default();
    let mut todo = vec![level];
    while let Some(level) = todo.pop() {
        if !seen.insert(level.raw()) {
            continue;
        }
        match level.node() {
            LevelNode::Zero => {}
            LevelNode::Succ(a) => todo.push(a),
            LevelNode::Param(name) => {
                if !names.contains(name) {
                    if names.len >= limit {
                        return true;
                    }
                    names.push(name);
                }
            }
            LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                todo.push(a);
                todo.push(b);
            }
        }
    }
    false
}

/// Whether a level is 0 for every value of its parameters.
fn always_zero(level: Univ) -> bool {
    match level.node() {
        LevelNode::Zero => true,
        LevelNode::Param(_) | LevelNode::Succ(_) => false,
        LevelNode::Max(a, b) => always_zero(a) && always_zero(b),
        LevelNode::Imax(_, b) => always_zero(b),
    }
}

/// Whether a level is positive for every value of its parameters.
fn never_zero(level: Univ) -> bool {
    match level.node() {
        LevelNode::Succ(_) => true,
        LevelNode::Zero | LevelNode::Param(_) => false,
        LevelNode::Max(a, b) => never_zero(a) || never_zero(b),
        LevelNode::Imax(_, b) => never_zero(b),
    }
}
