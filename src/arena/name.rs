use super::intern::{lookup, update, with_interner};
use serde::{Deserialize, Deserializer};

with_interner!(NAMES, str);

/// A declaration or universe parameter name, interned per thread. Copying and
/// comparing names is as cheap as for an integer.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name(u32);

impl Name {
    pub fn new(name: &str) -> Self {
        Self(update(&NAMES, |table| {
            table.intern(name, |name| Box::leak(name.to_owned().into_boxed_str()))
        }))
    }

    pub fn as_str(&self) -> &'static str {
        lookup(&NAMES, self.0)
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }
}

impl From<&str> for Name {
    fn from(name: &str) -> Self {
        Self::new(name)
    }
}

impl From<String> for Name {
    fn from(name: String) -> Self {
        Self::new(&name)
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Name({:?})", self.as_str())
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Name {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        String::deserialize(deserializer).map(Self::from)
    }
}

pub(crate) fn freeze_names() -> std::sync::Arc<super::intern::Interner<str>> {
    super::intern::freeze(&NAMES)
}

pub(crate) fn adopt_names(base: std::sync::Arc<super::intern::Interner<str>>) {
    super::intern::adopt(&NAMES, base);
}
