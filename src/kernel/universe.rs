use super::Kernel;
use crate::{
    arena::{
        level::{LevelNode, Univ},
        name::Name,
    },
    error::{ErrKind, Error, Result},
    hash::HashSet,
};

#[derive(Default, PartialEq, Eq)]
struct Maximum {
    constant: usize,
    /// Sorted by `Name::raw()` for fast linear merge and equality without hashing.
    offsets: Vec<(Name, usize)>,
}

impl Maximum {
    fn merge(mut self, other: Self) -> Self {
        self.constant = self.constant.max(other.constant);
        for (name, offset) in other.offsets {
            match self.offsets.binary_search_by_key(&name.raw(), |(n, _)| n.raw()) {
                Ok(i) => self.offsets[i].1 = self.offsets[i].1.max(offset),
                Err(i) => self.offsets.insert(i, (name, offset)),
            }
        }
        self
    }

    /// Drop the constant when a parameter term always reaches it: `p + k` is
    /// at least `k + 1` for a parameter known to be positive, else `k`.
    fn canonical(mut self, positive: impl Fn(&Name) -> bool) -> Self {
        if self
            .offsets
            .iter()
            .any(|(name, offset)| self.constant <= offset + usize::from(positive(name)))
        {
            self.constant = 0;
        }
        self
    }
}

impl Kernel {
    pub(super) fn validate_level(&mut self, level: Univ, depth: usize) -> Result<()> {
        if !level.has_param() {
            return Ok(());
        }
        self.tick(depth)?;
        match level.node() {
            LevelNode::Param(name) if !self.params.contains(&name) => Err(Error::kinded(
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
        let (a, b) = (simplify(a), simplify(b));
        if a == b {
            return Ok(true);
        }
        let mut guards = HashSet::default();
        collect_imax_params(a, &mut guards);
        collect_imax_params(b, &mut guards);
        let mut guards: Vec<Name> = guards.into_iter().collect();
        guards.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        self.compare_levels(a, b, &guards, &guards, &mut HashSet::default(), 0)
    }

    fn compare_levels(
        &mut self,
        a: Univ,
        b: Univ,
        guards: &[Name],
        guards_all: &[Name],
        zero: &mut HashSet<Name>,
        depth: usize,
    ) -> Result<bool> {
        self.tick(depth)?;
        let Some((&name, rest)) = guards.split_first() else {
            let positive = |name: &Name| !zero.contains(name) && guards_all.contains(name);
            return Ok(self.maximum(a, zero, 0)?.canonical(positive)
                == self.maximum(b, zero, 0)?.canonical(positive));
        };
        if !self.compare_levels(a, b, rest, guards_all, zero, depth + 1)? {
            return Ok(false);
        }
        zero.insert(name);
        let equal = self.compare_levels(a, b, rest, guards_all, zero, depth + 1);
        zero.remove(&name);
        equal
    }

    fn maximum(&mut self, level: Univ, zero: &HashSet<Name>, depth: usize) -> Result<Maximum> {
        self.tick(depth)?;
        let next = depth + 1;
        Ok(match level.node() {
            LevelNode::Zero => Maximum::default(),
            LevelNode::Param(name) if zero.contains(&name) => Maximum::default(),
            LevelNode::Param(name) => Maximum {
                constant: 0,
                offsets: vec![(name, 0)],
            },
            LevelNode::Succ(a) => {
                let mut form = self.maximum(a, zero, next)?;
                form.constant += 1;
                for (_, offset) in &mut form.offsets {
                    *offset += 1;
                }
                form
            }
            LevelNode::Max(a, b) => self
                .maximum(a, zero, next)?
                .merge(self.maximum(b, zero, next)?),
            LevelNode::Imax(a, b) => {
                let right = self.maximum(b, zero, next)?;
                if right == Maximum::default() {
                    right
                } else {
                    self.maximum(a, zero, next)?.merge(right)
                }
            }
        })
    }
}

fn collect_params(level: Univ, params: &mut HashSet<Name>) {
    if !level.has_param() {
        return;
    }
    match level.node() {
        LevelNode::Param(name) => {
            params.insert(name);
        }
        LevelNode::Succ(a) => collect_params(a, params),
        LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
            collect_params(a, params);
            collect_params(b, params);
        }
        LevelNode::Zero => (),
    }
}

/// Parameters occurring in the right side of some `imax`.
fn collect_imax_params(level: Univ, params: &mut HashSet<Name>) {
    if !level.has_param() {
        return;
    }
    match level.node() {
        LevelNode::Succ(a) => collect_imax_params(a, params),
        LevelNode::Max(a, b) => {
            collect_imax_params(a, params);
            collect_imax_params(b, params);
        }
        LevelNode::Imax(a, b) => {
            collect_imax_params(a, params);
            collect_params(b, params);
        }
        LevelNode::Param(_) | LevelNode::Zero => (),
    }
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

/// An equal level with each `imax` whose right side is never or always zero
/// replaced by `max` or 0, leaving fewer parameters to split on.
fn simplify(level: Univ) -> Univ {
    match level.node() {
        LevelNode::Zero | LevelNode::Param(_) => level,
        LevelNode::Succ(a) => {
            let sa = simplify(a);
            if sa == a { level } else { Univ::succ(sa) }
        }
        LevelNode::Max(a, b) => {
            let (sa, sb) = (simplify(a), simplify(b));
            if sa == a && sb == b { level } else { Univ::max(sa, sb) }
        }
        LevelNode::Imax(a, b) => {
            let sb = simplify(b);
            if always_zero(sb) {
                Univ::ZERO
            } else if never_zero(sb) {
                Univ::max(simplify(a), sb)
            } else {
                let sa = simplify(a);
                if sa == a && sb == b { level } else { Univ::imax(sa, sb) }
            }
        }
    }
}
