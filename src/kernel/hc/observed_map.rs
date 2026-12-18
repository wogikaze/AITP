//! Same std map and Fx hasher as production. Count actual key comparisons.
//! On x86-64 estimate control-group scans from observed bucket addresses,
//! never by reading a private control byte. No deletes other than clear().
use crate::hash::HashMap;
use std::{cell::Cell, hash::{BuildHasher, Hash}};

thread_local! {
    static COMPARISONS: Cell<usize> = const { Cell::new(0) };
}

#[repr(transparent)]
#[derive(Hash, Eq)]
struct Key<K>(K);

impl<K: PartialEq> PartialEq for Key<K> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        COMPARISONS.set(COMPARISONS.get() + 1);
        self.0 == other.0
    }
}

#[derive(Default)]
pub(super) struct Buckets {
    pub(super) address: usize,
    pub(super) bytes: usize,
    occupied: Vec<bool>,
}

impl Buckets {
    fn bucket<K, V>(&self, key: &Key<K>) -> Option<usize> {
        let off = (key as *const _ as usize).checked_sub(self.address)?;
        let index = off.checked_div(size_of::<(Key<K>, V)>())?;
        self.occupied.len().checked_sub(index + 1)
    }

    fn mark<K, V>(&mut self, key: &Key<K>) {
        if let Some(i) = self.bucket::<K, V>(key) {
            self.occupied[i] = true;
        } else {
            self.occupied.clear();
        }
    }

    fn groups(&self, hash: usize, target: Option<usize>) -> Option<usize> {
        let n = self.occupied.len();
        if n == 0 { return None; }
        let mask = n - 1;
        let mut pos = hash & mask;
        for i in 1..=n.div_ceil(16) {
            if target.is_some_and(|t| (t.wrapping_sub(pos) & mask) < 16) {
                return Some(i);
            }
            if (0..16).any(|j| !self.occupied[(pos + j) & mask]) {
                return target.is_none().then_some(i);
            }
            pos = (pos + i * 16) & mask;
        }
        None
    }
}

pub(super) struct Map<K, V> {
    inner: HashMap<Key<K>, V>,
    pub(super) buckets: Buckets,
}

impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Self { inner: HashMap::default(), buckets: Buckets::default() }
    }
}

impl<K, V> Map<K, V> {
    pub(super) fn len(&self) -> usize { self.inner.len() }
    pub(super) fn capacity(&self) -> usize { self.inner.capacity() }
    #[allow(dead_code)]
    pub(super) fn clear(&mut self) {
        self.inner.clear();
        self.buckets.occupied.fill(false);
    }
}

impl<K: Copy + Eq + Hash, V> Map<K, V> {
    pub(super) fn get(&self, key: &K, cmp: &'static str, groups: &'static str) -> Option<&V> {
        let key = Key(*key);
        COMPARISONS.set(0);
        let result = self.inner.get_key_value(&key);
        let comparisons = COMPARISONS.get();
        crate::attribution::update(|s| {
            if !s.detailed { return; }
            *s.sizes.entry(cmp).or_default().entry(comparisons).or_default() += 1;
            let target = result.and_then(|(k, _)| self.buckets.bucket::<K, V>(k));
            if result.is_some() && target.is_none() { return; }
            let hash = self.inner.hasher().hash_one(&key) as usize;
            if let Some(n) = self.buckets.groups(hash, target) {
                *s.sizes.entry(groups).or_default().entry(n).or_default() += 1;
            }
        });
        result.map(|(_, v)| v)
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        let before = self.capacity();
        let (old, (address, bytes)) = crate::heap_profile::capture(|| {
            self.inner.insert(Key(key), value)
        });
        if self.capacity() != before {
            let n = (self.capacity() + 1).next_power_of_two();
            self.buckets = Buckets { address, bytes, occupied: Vec::new() };
            if cfg!(target_arch = "x86_64") && address != 0 &&
                bytes >= n * size_of::<(Key<K>, V)>() + n && crate::attribution::detailed() {
                self.buckets.occupied.resize(n, false);
                for k in self.inner.keys() { self.buckets.mark::<K,V>(k); }
            }
        } else if old.is_none() && !self.buckets.occupied.is_empty()
            && let Some((k, _)) = self.inner.get_key_value(&Key(key))
        {
            self.buckets.mark::<K,V>(k);
        }
    }
}
