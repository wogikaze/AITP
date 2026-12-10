use super::{
    intern::{lookup, update, with_interner},
    name::Name,
};
use serde::Deserialize;

#[derive(Clone, Debug, PartialEq, Eq, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Level {
    Zero,
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    Imax(Box<Self>, Box<Self>),
    Param(Name),
}

impl Level {
    pub fn substitute(&self, f: &impl Fn(&Name) -> Self) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::Param(name) => f(name),
            Self::Succ(a) => Self::Succ(Box::new(a.substitute(f))),
            Self::Max(a, b) => Self::Max(Box::new(a.substitute(f)), Box::new(b.substitute(f))),
            Self::Imax(a, b) => Self::Imax(Box::new(a.substitute(f)), Box::new(b.substitute(f))),
        }
    }
}

with_interner!(UNIVERSES, Level);
with_interner!(LEVEL_LISTS, [Level]);

/// An interned universe level, as stored in `Sort` nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Univ(u32);

impl Univ {
    /// Borrow the underlying interned level without cloning.
    #[inline]
    pub fn as_level(self) -> &'static Level {
        lookup(&UNIVERSES, self.0)
    }
}

impl From<Level> for Univ {
    fn from(level: Level) -> Self {
        Self(update(&UNIVERSES, |table| {
            table.intern(&level, |level| Box::leak(Box::new(level.clone())))
        }))
    }
}

impl std::ops::Deref for Univ {
    type Target = Level;

    fn deref(&self) -> &Level {
        lookup(&UNIVERSES, self.0)
    }
}

impl std::fmt::Debug for Univ {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

/// An interned list of universe levels, as stored in `Const` nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Levels(u32);

impl Levels {
    pub fn empty() -> Self {
        Self::from(Vec::new())
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }
}

impl From<Vec<Level>> for Levels {
    fn from(levels: Vec<Level>) -> Self {
        Self::from(levels.as_slice())
    }
}

impl From<&[Level]> for Levels {
    fn from(levels: &[Level]) -> Self {
        Self(update(&LEVEL_LISTS, |table| {
            table.intern(levels, |levels| {
                Box::leak(levels.to_vec().into_boxed_slice())
            })
        }))
    }
}

impl std::ops::Deref for Levels {
    type Target = [Level];

    fn deref(&self) -> &[Level] {
        lookup(&LEVEL_LISTS, self.0)
    }
}

impl std::fmt::Debug for Levels {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

pub(crate) type FrozenLevels = (
    std::sync::Arc<super::intern::Interner<Level>>,
    std::sync::Arc<super::intern::Interner<[Level]>>,
);

pub(crate) fn freeze_levels() -> FrozenLevels {
    (super::intern::freeze(&UNIVERSES), super::intern::freeze(&LEVEL_LISTS))
}

pub(crate) fn adopt_levels((universes, lists): FrozenLevels) {
    super::intern::adopt(&UNIVERSES, universes);
    super::intern::adopt(&LEVEL_LISTS, lists);
}
