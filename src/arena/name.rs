use super::intern::{lookup_str, update_str, with_str_interner};
use serde::{Deserialize, Deserializer};

with_str_interner!(NAMES);

/// A declaration or universe parameter name, interned per thread in a bump slab.
/// Copying and comparing names is as cheap as for an integer.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name(u32);

impl Name {
    #[inline]
    pub fn new(name: &str) -> Self {
        Self(update_str(&NAMES, |table| table.intern(name)))
    }

    pub(crate) fn reserve(extra: usize) {
        update_str(&NAMES, |table| table.reserve(extra));
    }

    pub(crate) fn interner_is_fresh() -> bool {
        update_str(&NAMES, |table| table.is_fresh())
    }

    pub(crate) fn install_parallel_shards(
        shards: Box<[crate::hash::HashMap<&'static str, u32>; super::intern::STR_SHARDS]>,
        values: Vec<&'static str>,
        slabs: Vec<super::intern::StrSlabOwner>,
    ) {
        update_str(&NAMES, |table| table.install_parallel_shards(shards, values, slabs));
    }

    #[inline]
    pub fn as_str(&self) -> &'static str {
        lookup_str(&NAMES, self.0)
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    pub(crate) fn from_raw(raw: u32) -> Self {
        Self(raw)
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

pub(crate) fn freeze_names() -> std::sync::Arc<super::intern::StrInterner> {
    super::intern::freeze_str(&NAMES)
}

pub(crate) fn adopt_names(base: std::sync::Arc<super::intern::StrInterner>) {
    super::intern::adopt_str(&NAMES, base);
}

// ---------------------------------------------------------------------------
// Interned universe parameter lists (`Params`, 4 bytes, Copy, zero-alloc)

const PARAM_SLAB_CAP: usize = 4096;

pub(crate) struct ParamListTable {
    base: Option<std::sync::Arc<ParamListTable>>,
    base_len: u32,
    lists: Vec<&'static [Name]>,
    ids: crate::hash::HashMap<&'static [Name], u32>,
    chunks: Vec<Vec<Name>>,
}

impl ParamListTable {
    fn new() -> Self {
        let mut t = Self {
            base: None,
            base_len: 0,
            lists: Vec::with_capacity(64),
            ids: crate::hash::HashMap::default(),
            chunks: Vec::new(),
        };
        let empty: &'static [Name] = &[];
        t.lists.push(empty);
        t.ids.insert(empty, 0);
        t
    }

    fn overlay(base: std::sync::Arc<ParamListTable>) -> Self {
        Self {
            base_len: base.len(),
            base: Some(base),
            lists: Vec::new(),
            ids: crate::hash::HashMap::default(),
            chunks: Vec::new(),
        }
    }

    #[inline]
    fn len(&self) -> u32 {
        self.base_len + self.lists.len() as u32
    }

    #[inline]
    fn find(&self, slice: &[Name]) -> Option<u32> {
        if let Some(base) = &self.base
            && let Some(id) = base.find(slice)
        {
            return Some(id);
        }
        self.ids.get(slice).copied()
    }

    fn alloc_slice(&mut self, slice: &[Name]) -> &'static [Name] {
        let need = slice.len();
        let need_new = match self.chunks.last() {
            Some(c) => c.capacity() - c.len() < need,
            None => true,
        };
        if need_new {
            self.chunks.push(Vec::with_capacity(PARAM_SLAB_CAP.max(need)));
        }
        let chunk = self.chunks.last_mut().expect("chunk just ensured");
        let start = chunk.len();
        chunk.extend_from_slice(slice);
        // SAFETY: chunks never reallocate (`capacity >= start + need`), and are
        // dropped only when this `ParamListTable` (and any Arc overlay referencing
        // it) is dropped.
        unsafe { std::slice::from_raw_parts(chunk.as_ptr().add(start), need) }
    }

    fn intern(&mut self, slice: &[Name]) -> u32 {
        if slice.is_empty() {
            return 0;
        }
        if let Some(id) = self.find(slice) {
            return id;
        }
        let id = self.len();
        let stored = self.alloc_slice(slice);
        self.lists.push(stored);
        self.ids.insert(stored, id);
        id
    }

    #[inline]
    fn get(&self, id: u32) -> &'static [Name] {
        if id == 0 {
            return &[];
        }
        match &self.base {
            Some(base) if id < self.base_len => base.get(id),
            _ => self.lists[(id - self.base_len) as usize],
        }
    }
}

thread_local! {
    static PARAM_LISTS: std::cell::RefCell<ParamListTable> =
        std::cell::RefCell::new(ParamListTable::new());
}

/// Compact 4-byte `Copy` handle for an interned universe parameter list (`&[Name]`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Params(u32);

const _: () = assert!(std::mem::size_of::<Params>() == 4);
const _: () = assert!(!std::mem::needs_drop::<Params>());

impl Params {
    pub const EMPTY: Self = Self(0);

    #[inline]
    pub fn from_names(names: &[Name]) -> Self {
        if names.is_empty() {
            return Self::EMPTY;
        }
        Self(PARAM_LISTS.with(|t| t.borrow_mut().intern(names)))
    }

    #[inline]
    pub fn as_slice(self) -> &'static [Name] {
        if self.0 == 0 {
            return &[];
        }
        PARAM_LISTS.with(|t| t.borrow().get(self.0))
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn len(self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub fn iter(self) -> std::slice::Iter<'static, Name> {
        self.as_slice().iter()
    }
}

impl From<Vec<Name>> for Params {
    #[inline]
    fn from(names: Vec<Name>) -> Self {
        Self::from_names(&names)
    }
}

impl From<&[Name]> for Params {
    #[inline]
    fn from(names: &[Name]) -> Self {
        Self::from_names(names)
    }
}

impl std::ops::Deref for Params {
    type Target = [Name];

    #[inline]
    fn deref(&self) -> &[Name] {
        self.as_slice()
    }
}

impl std::fmt::Debug for Params {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}

pub(crate) fn freeze_params() -> std::sync::Arc<ParamListTable> {
    PARAM_LISTS.with(|t| {
        let mut table = t.borrow_mut();
        let frozen = std::sync::Arc::new(std::mem::replace(&mut *table, ParamListTable::new()));
        *table = ParamListTable::overlay(frozen.clone());
        frozen
    })
}

pub(crate) fn adopt_params(base: std::sync::Arc<ParamListTable>) {
    PARAM_LISTS.with(|t| *t.borrow_mut() = ParamListTable::overlay(base));
}
