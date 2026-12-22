use super::Kernel;
use crate::{
    arena::{
        level::{LevelNode, Univ},
        name::Name,
    },
    error::{ErrKind, Error, Result},
};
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

    /// Drop the constant when a parameter term always reaches it.
    #[inline]
    fn canonicalize(&mut self) {
        if self.constant != 0 && self.as_slice().iter().any(|&(_, offset)| self.constant <= offset) {
            self.constant = 0;
        }
    }

    #[inline]
    fn equals_canonical(&mut self, other: &mut Self) -> bool {
        if self.len != other.len {
            return false;
        }
        self.canonicalize();
        other.canonicalize();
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

/// Steps one comparison of levels with undecided `imax`es may take: the
/// number of terms can be exponential in how deep they nest.
const COMPARE_FUEL: usize = 1 << 24;

/// A value of a parameter larger than any offset in a level.
const LARGE: u64 = 1 << 40;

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
                return Ok(ma.equals_canonical(&mut mb));
            }
        }
        let fuel = self.fuel;
        self.fuel = fuel.min(COMPARE_FUEL);
        let mut positive = NameBuf::new();
        let result = match self.level_below(a, 0, &mut positive, b, 0) {
            Ok(true) => self.level_below(b, 0, &mut positive, a, 0),
            result => result,
        };
        self.fuel += fuel - fuel.min(COMPARE_FUEL);
        result
    }

    /// Whether `level + offset <= bound` whenever the parameters `positive`
    /// are.
    ///
    /// `level + offset` is the maximum of terms `if S > 0 then p + k` and
    /// `if S > 0 then k` for sets `S` of parameters: an `imax a b` is `b`
    /// and, for each parameter that makes `b` positive, `a` under the
    /// condition that it is. Levels grow with their parameters, so a
    /// constant term is below `bound` for all values if it is where `S` is 1
    /// and the rest 0. For `p + k`, `p` is 0 or large besides: where it is
    /// large only a term `p + k'` of `bound` with `k <= k'` can be above it,
    /// and that one is for all other `p > 0`.
    fn level_below(
        &mut self,
        level: Univ,
        offset: u64,
        positive: &mut NameBuf,
        bound: Univ,
        depth: usize,
    ) -> Result<bool> {
        self.tick(depth)?;
        match level.node() {
            LevelNode::Zero => self.level_reaches(bound, positive, None, offset),
            LevelNode::Param(name) => Ok((positive.contains(name)
                || self.level_reaches(bound, positive, None, offset)?)
                && self.level_reaches(bound, positive, Some(name), LARGE + offset)?),
            LevelNode::Succ(a) => self.level_below(a, offset + 1, positive, bound, depth + 1),
            LevelNode::Max(a, b) => Ok(self.level_below(a, offset, positive, bound, depth + 1)?
                && self.level_below(b, offset, positive, bound, depth + 1)?),
            LevelNode::Imax(a, b) => {
                if !self.level_reaches(bound, positive, None, offset)?
                    || !self.level_below(b, offset, positive, bound, depth + 1)?
                {
                    return Ok(false);
                }
                let mut when = Vec::new();
                if self.positive_when(b, &mut when, depth + 1)? || when.iter().any(|&name| positive.contains(name)) {
                    return self.level_below(a, offset, positive, bound, depth + 1);
                }
                when.sort_unstable_by_key(|name| name.raw());
                when.dedup();
                for name in when {
                    positive.push(name);
                    let below = self.level_below(a, offset, positive, bound, depth + 1);
                    positive.pop();
                    if !below? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    /// Collect the parameters any of which makes `level` positive; `true` if
    /// it is positive anyway.
    fn positive_when(&mut self, level: Univ, out: &mut Vec<Name>, depth: usize) -> Result<bool> {
        self.tick(depth)?;
        Ok(match level.node() {
            LevelNode::Zero => false,
            LevelNode::Succ(_) => true,
            LevelNode::Param(name) => {
                out.push(name);
                false
            }
            LevelNode::Max(a, b) => {
                self.positive_when(a, out, depth + 1)? || self.positive_when(b, out, depth + 1)?
            }
            LevelNode::Imax(_, b) => self.positive_when(b, out, depth + 1)?,
        })
    }

    fn level_reaches(
        &mut self,
        level: Univ,
        positive: &NameBuf,
        large: Option<Name>,
        value: u64,
    ) -> Result<bool> {
        Ok(value == 0 || self.level_value(level, positive, large, 0)? >= value)
    }

    /// The value of `level` where the parameters `positive` are 1, `large`
    /// is [`LARGE`] and the others are 0.
    fn level_value(
        &mut self,
        level: Univ,
        positive: &NameBuf,
        large: Option<Name>,
        depth: usize,
    ) -> Result<u64> {
        self.tick(depth)?;
        Ok(match level.node() {
            LevelNode::Zero => 0,
            LevelNode::Param(name) if large == Some(name) => LARGE,
            LevelNode::Param(name) => u64::from(positive.contains(name)),
            LevelNode::Succ(a) => self.level_value(a, positive, large, depth + 1)? + 1,
            LevelNode::Max(a, b) => self
                .level_value(a, positive, large, depth + 1)?
                .max(self.level_value(b, positive, large, depth + 1)?),
            LevelNode::Imax(a, b) => match self.level_value(b, positive, large, depth + 1)? {
                0 => 0,
                b => b.max(self.level_value(a, positive, large, depth + 1)?),
            },
        })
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

#[cfg(test)]
mod tests {
    use super::*;

    /// The value of `level` where the parameters `names` are `values`.
    fn value(level: Univ, names: &[Name], values: &[u64]) -> u64 {
        match level.node() {
            LevelNode::Zero => 0,
            LevelNode::Param(name) => values[names.iter().position(|&n| n == name).unwrap()],
            LevelNode::Succ(a) => value(a, names, values) + 1,
            LevelNode::Max(a, b) => value(a, names, values).max(value(b, names, values)),
            LevelNode::Imax(a, b) => match value(b, names, values) {
                0 => 0,
                b => b.max(value(a, names, values)),
            },
        }
    }

    #[test]
    fn levels_are_equal_when_their_values_are() {
        let names = [Name::new("u"), Name::new("v"), Name::new("w")];
        let mut seed = 1u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let mut pool = vec![Univ::ZERO];
        pool.extend(names.map(Univ::param));
        while pool.len() < 200 {
            let a = pool[random(pool.len() as u64) as usize];
            let b = pool[random(pool.len() as u64) as usize];
            let level = match random(4) {
                0 => Univ::succ(a),
                1 => Univ::max(a, b),
                _ => Univ::imax(a, b),
            };
            // No offset is over 2: parameters over 3 behave like 3.
            if value(level, &names, &[0; 3]) <= 2 && value(level, &names, &[3; 3]) <= 5 {
                pool.push(level);
            }
        }
        let table = |level| -> Vec<u64> {
            (0..125u64).map(|i| value(level, &names, &[i % 5, i / 5 % 5, i / 25])).collect()
        };
        let tables: Vec<_> = pool.iter().map(|&level| table(level)).collect();
        let mut kernel = Kernel::default();
        kernel.refuel();
        let mut equal = 0;
        for i in 0..pool.len() {
            for j in 0..i {
                let expected = tables[i] == tables[j];
                equal += usize::from(expected && pool[i] != pool[j]);
                assert_eq!(kernel.level_eq(pool[i], pool[j]).unwrap(), expected);
            }
        }
        assert!(equal > 30);
    }

    #[test]
    fn comparing_nested_imaxes_gives_up() {
        let param = |s: String| Univ::param(Name::new(&s));
        let nest = |base: Univ, swap: bool| {
            (0..40).fold(base, |level, i| {
                let (a, b) = (param(format!("a{i}")), param(format!("b{i}")));
                Univ::imax(level, if swap { Univ::max(b, a) } else { Univ::max(a, b) })
            })
        };
        let mut kernel = Kernel::default();
        kernel.fuel = 100_000;
        let one = Univ::succ(Univ::ZERO);
        let error = kernel.level_eq(nest(one, false), nest(one, true)).unwrap_err();
        assert_eq!(error.message, "kernel resource limit exceeded");
    }
}
