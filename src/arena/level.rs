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
    /// `max a b` with `max 0 x = max x 0 = x` and `max x x = x` folded away,
    /// so levels that are equal as functions compare equal syntactically
    /// (Lean's generated recursors simplify these; e.g. `List.{max 0 0}`
    /// from a container constructor becomes `List.{0}`).
    pub fn max(a: Self, b: Self) -> Self {
        if a == b || matches!(b, Self::Zero) {
            a
        } else if matches!(a, Self::Zero) {
            b
        } else {
            Self::Max(Box::new(a), Box::new(b))
        }
    }

    /// `imax a b` with `imax a 0 = 0`, `imax 0 b = b` and `imax b b = b`
    /// folded away (the same cases `v_imax_univ` handles).
    pub fn imax(a: Self, b: Self) -> Self {
        if matches!(b, Self::Zero) {
            Self::Zero
        } else if a == b || matches!(a, Self::Zero) {
            b
        } else {
            Self::Imax(Box::new(a), Box::new(b))
        }
    }

    pub fn substitute(&self, f: &impl Fn(&Name) -> Self) -> Self {
        match self {
            Self::Zero => Self::Zero,
            Self::Param(name) => f(name),
            Self::Succ(a) => Self::Succ(Box::new(a.substitute(f))),
            Self::Max(a, b) => Self::max(a.substitute(f), b.substitute(f)),
            Self::Imax(a, b) => Self::imax(a.substitute(f), b.substitute(f)),
        }
    }

    pub fn has_param(&self) -> bool {
        match self {
            Self::Zero => false,
            Self::Param(_) => true,
            Self::Succ(a) => a.has_param(),
            Self::Max(a, b) | Self::Imax(a, b) => a.has_param() || b.has_param(),
        }
    }
}

with_interner!(UNIVERSES, Level);
with_interner!(LEVEL_LISTS, [Level]);

thread_local! {
    static EMPTY_LEVELS: std::cell::Cell<u32> = const { std::cell::Cell::new(u32::MAX) };
}

/// An interned universe level, as stored in `Sort` nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Univ(u32);

impl Univ {
    /// Borrow the underlying interned level without cloning.
    #[inline]
    pub fn as_level(self) -> &'static Level {
        lookup(&UNIVERSES, self.0)
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    pub fn has_param(self) -> bool {
        self.as_level().has_param()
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
    #[inline]
    pub fn empty() -> Self {
        let cached = EMPTY_LEVELS.with(|c| c.get());
        if cached != u32::MAX {
            return Self(cached);
        }
        let id = update(&LEVEL_LISTS, |table| {
            table.intern(&[][..], |_| Box::leak(Vec::new().into_boxed_slice()))
        });
        EMPTY_LEVELS.with(|c| c.set(id));
        Self(id)
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    pub fn has_param(self) -> bool {
        let cached = EMPTY_LEVELS.with(|c| c.get());
        if cached != u32::MAX && self.0 == cached {
            return false;
        }
        self.iter().any(Level::has_param)
    }
}

impl From<Vec<Level>> for Levels {
    fn from(levels: Vec<Level>) -> Self {
        if levels.is_empty() {
            return Self::empty();
        }
        Self::from(levels.as_slice())
    }
}

impl From<&[Level]> for Levels {
    fn from(levels: &[Level]) -> Self {
        if levels.is_empty() {
            return Self::empty();
        }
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
    EMPTY_LEVELS.with(|c| c.set(u32::MAX));
    super::intern::adopt(&UNIVERSES, universes);
    super::intern::adopt(&LEVEL_LISTS, lists);
}
