use crate::arena::{
    expr::ExprId,
    name::{Name, Params},
};
use std::ops::Index;

#[derive(Clone, Copy)]
pub(crate) struct Constant {
    pub params: Params,
    pub ty: ExprId,
    pub value: Option<ExprId>,
    /// Position in declaration order: a declaration may only refer to
    /// constants declared before it (checked when declarations are checked
    /// out of order, in parallel).
    pub order: u32,
}

/// Dense `Name`-indexed environment table.
///
/// `Name::raw()` allocates compact sequential `u32` IDs, so direct indexing
/// eliminates hashing, bucket probing, and rehashing during both loading
/// (721K+ declarations) and kernel checking.
#[derive(Clone, Default)]
pub(crate) struct Environment {
    slots: Vec<Option<Constant>>,
    count: usize,
}

impl Environment {
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.count
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        self.slots.reserve(additional);
    }

    pub(crate) fn ensure_len(&mut self, len: usize) {
        if self.slots.len() < len {
            if self.slots.is_empty() {
                self.slots.reserve_exact(len);
                crate::arena::interner::advise_huge(self.slots.spare_capacity_mut());
            }
            self.slots.resize(len, None);
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self, name: &Name) -> Option<&Constant> {
        self.slots.get(name.raw() as usize)?.as_ref()
    }

    #[inline(always)]
    pub(crate) fn contains_key(&self, name: &Name) -> bool {
        self.get(name).is_some()
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, name: Name, value: Constant) {
        let idx = name.raw() as usize;
        if idx >= self.slots.len() {
            self.slots.resize(idx + 1, None);
        }
        if self.slots[idx].replace(value).is_none() {
            self.count += 1;
        }
    }

    #[inline]
    pub(crate) fn remove(&mut self, name: &Name) -> Option<Constant> {
        let slot = self.slots.get_mut(name.raw() as usize)?;
        let prev = slot.take();
        if prev.is_some() {
            self.count -= 1;
        }
        prev
    }

    #[inline(always)]
    pub(crate) fn prefetch(&self, name: Name) {
        crate::arena::interner::prefetch_slot(&self.slots, name.raw() as usize);
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = Name> + '_ {
        self.slots.iter().enumerate().filter_map(|(idx, slot)| {
            slot.as_ref().map(|_| Name::from_raw(idx as u32))
        })
    }
}

impl Index<&Name> for Environment {
    type Output = Constant;

    #[inline(always)]
    fn index(&self, name: &Name) -> &Constant {
        self.get(name).expect("constant not found in environment")
    }
}

/// Dense `Name`-indexed map for optional `ExprId` values (e.g. theorem proofs).
#[derive(Clone, Default)]
pub(crate) struct DenseExprMap {
    slots: Vec<Option<ExprId>>,
}

impl DenseExprMap {
    pub(crate) fn reserve(&mut self, additional: usize) {
        self.slots.reserve(additional);
    }

    pub(crate) fn ensure_len(&mut self, len: usize) {
        if self.slots.len() < len {
            if self.slots.is_empty() {
                self.slots = vec![None; len];
            } else {
                self.slots.resize(len, None);
            }
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self, name: &Name) -> Option<&ExprId> {
        self.slots.get(name.raw() as usize)?.as_ref()
    }

    #[inline(always)]
    pub(crate) fn prefetch(&self, name: Name) {
        crate::arena::interner::prefetch_slot(&self.slots, name.raw() as usize);
    }

    pub(crate) fn remap_all(&mut self, f: impl Fn(ExprId) -> ExprId) {
        for slot in &mut self.slots {
            if let Some(id) = slot.as_mut() {
                *id = f(*id);
            }
        }
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, name: Name, value: ExprId) {
        let idx = name.raw() as usize;
        if idx >= self.slots.len() {
            self.slots.resize(idx + 1, None);
        }
        self.slots[idx] = Some(value);
    }
}

/// Dense `Name`-indexed table of definition unfold heights (default 0).
#[derive(Clone, Default)]
pub(crate) struct DenseHeightMap {
    slots: Vec<u32>,
}

impl DenseHeightMap {
    pub(crate) fn reserve(&mut self, additional: usize) {
        self.slots.reserve(additional);
    }

    #[inline(always)]
    pub(crate) fn get(&self, name: &Name) -> Option<u32> {
        let v = *self.slots.get(name.raw() as usize)?;
        (v != 0).then_some(v)
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, name: Name, value: u32) {
        if value == 0 {
            if let Some(slot) = self.slots.get_mut(name.raw() as usize) {
                *slot = 0;
            }
            return;
        }
        let idx = name.raw() as usize;
        if idx >= self.slots.len() {
            self.slots.resize(idx + 1, 0);
        }
        self.slots[idx] = value;
    }
}
