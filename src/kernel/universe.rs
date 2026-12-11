use super::Kernel;
use crate::{
    arena::{level::Level, name::Name},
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
    pub(super) fn validate_level(&mut self, level: &Level, depth: usize) -> Result<()> {
        self.tick(depth)?;
        match level {
            Level::Param(name) if !self.params.contains(name) => Err(Error::kinded(
                ErrKind::UndeclaredUniverseParameter,
                format!("undeclared universe parameter {}", name.as_str()),
            )),
            Level::Succ(a) => self.validate_level(a, depth + 1),
            Level::Max(a, b) | Level::Imax(a, b) => {
                self.validate_level(a, depth + 1)?;
                self.validate_level(b, depth + 1)
            }
            _ => Ok(()),
        }
    }

    pub(super) fn level_eq(&mut self, a: &Level, b: &Level) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        let _frame = crate::diag::enter(crate::diag::Phase::LevelEq, 0, 0);
        match (a, b) {
            (Level::Zero, level) | (level, Level::Zero) => return Ok(always_zero(level)),
            _ => {}
        }
        let (a, b) = (&simplify(a), &simplify(b));
        if a == b {
            return Ok(true);
        }
        // Whether a parameter is zero matters only under the right side of an
        // `imax`; only those are split into the zero and positive cases (the
        // split is exponential in their number), the others range over all
        // levels.
        let mut guards = HashSet::default();
        collect_imax_params(a, &mut guards);
        collect_imax_params(b, &mut guards);
        let mut guards: Vec<_> = guards.into_iter().collect();
        guards.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        self.compare_levels(a, b, &guards, &guards, &mut HashSet::default(), 0)
    }

    fn compare_levels(
        &mut self,
        a: &Level,
        b: &Level,
        guards: &[&Name],
        guards_all: &[&Name],
        zero: &mut HashSet<Name>,
        depth: usize,
    ) -> Result<bool> {
        self.tick(depth)?;
        let Some((name, rest)) = guards.split_first() else {
            let positive = |name: &Name| !zero.contains(name) && guards_all.contains(&name);
            return Ok(self.maximum(a, zero, 0)?.canonical(positive)
                == self.maximum(b, zero, 0)?.canonical(positive));
        };
        if !self.compare_levels(a, b, rest, guards_all, zero, depth + 1)? {
            return Ok(false);
        }
        zero.insert(*(*name));
        let equal = self.compare_levels(a, b, rest, guards_all, zero, depth + 1);
        zero.remove(*name);
        equal
    }

    fn maximum(&mut self, level: &Level, zero: &HashSet<Name>, depth: usize) -> Result<Maximum> {
        self.tick(depth)?;
        let next = depth + 1;
        Ok(match level {
            Level::Zero => Maximum::default(),
            Level::Param(name) if zero.contains(name) => Maximum::default(),
            Level::Param(name) => Maximum {
                constant: 0,
                offsets: vec![(*name, 0)],
            },
            Level::Succ(a) => {
                let mut form = self.maximum(a, zero, next)?;
                form.constant += 1;
                for (_, offset) in &mut form.offsets {
                    *offset += 1;
                }
                form
            }
            Level::Max(a, b) => self
                .maximum(a, zero, next)?
                .merge(self.maximum(b, zero, next)?),
            Level::Imax(a, b) => {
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

fn collect_params<'a>(level: &'a Level, params: &mut HashSet<&'a Name>) {
    match level {
        Level::Param(name) => {
            params.insert(name);
        }
        Level::Succ(a) => collect_params(a, params),
        Level::Max(a, b) | Level::Imax(a, b) => {
            collect_params(a, params);
            collect_params(b, params);
        }
        Level::Zero => (),
    }
}

/// Parameters occurring in the right side of some `imax`.
fn collect_imax_params<'a>(level: &'a Level, params: &mut HashSet<&'a Name>) {
    match level {
        Level::Succ(a) => collect_imax_params(a, params),
        Level::Max(a, b) => {
            collect_imax_params(a, params);
            collect_imax_params(b, params);
        }
        Level::Imax(a, b) => {
            collect_imax_params(a, params);
            collect_params(b, params);
        }
        Level::Param(_) | Level::Zero => (),
    }
}

/// Whether a level is 0 for every value of its parameters.
fn always_zero(level: &Level) -> bool {
    match level {
        Level::Zero => true,
        Level::Param(_) | Level::Succ(_) => false,
        Level::Max(a, b) => always_zero(a) && always_zero(b),
        // `imax a b` is 0 when `b` is, and otherwise at least `b`.
        Level::Imax(_, b) => always_zero(b),
    }
}

/// Whether a level is positive for every value of its parameters.
fn never_zero(level: &Level) -> bool {
    match level {
        Level::Succ(_) => true,
        Level::Zero | Level::Param(_) => false,
        Level::Max(a, b) => never_zero(a) || never_zero(b),
        Level::Imax(_, b) => never_zero(b),
    }
}

/// An equal level with each `imax` whose right side is never or always zero
/// replaced by `max` or 0, leaving fewer parameters to split on.
fn simplify(level: &Level) -> Level {
    match level {
        Level::Succ(a) => Level::Succ(Box::new(simplify(a))),
        Level::Max(a, b) => Level::Max(Box::new(simplify(a)), Box::new(simplify(b))),
        Level::Imax(a, b) => {
            let b = simplify(b);
            if always_zero(&b) {
                Level::Zero
            } else if never_zero(&b) {
                Level::Max(Box::new(simplify(a)), Box::new(b))
            } else {
                Level::Imax(Box::new(simplify(a)), Box::new(b))
            }
        }
        Level::Zero | Level::Param(_) => level.clone(),
    }
}
