//! Expression nodes packed into one 8-byte word, as stored in an arena.
//!
//! An export's nodes are almost all applications and binders, whose two
//! children fit in 31 bits each. The two top bits tell them apart:
//!
//! | bits 63..62 | rest |
//! |---|---|
//! | `00` | `App`: function (bits 61..31), argument (bits 30..0) |
//! | `01` | `Lam`: domain, body, likewise |
//! | `10` | `Pi`: domain, body, likewise |
//! | `11` | another kind (bits 61..58) and its payload (bits 57..0) |
//!
//! A node whose fields do not fit, `Let` and `Proj` above all, is kept in
//! a [`WideStore`] and its word holds its position there.

use super::{
    expr::{ExprId, Node},
    level::{Levels, Univ},
    lit::{ByteArrayLit, NatLit, StrLit},
    name::Name,
};
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

const ID_BITS: u32 = 31;
const ID_MASK: u64 = (1 << ID_BITS) - 1;
const KIND_SHIFT: u32 = 58;
const PAYLOAD: u64 = (1 << KIND_SHIFT) - 1;
const OTHER: u64 = 3 << 62;
/// A constant's name takes the payload bits above its 32-bit levels.
const NAME_BITS: u32 = KIND_SHIFT - 32;

const BVAR: u64 = 0;
const LOCAL: u64 = 1;
const ERASED: u64 = 2;
const NAT: u64 = 3;
const STRING: u64 = 4;
const SORT: u64 = 5;
const CONST: u64 = 6;
const WIDE: u64 = 7;
const BYTE_ARRAY: u64 = 8;

#[inline(always)]
fn pair(tag: u64, a: ExprId, b: ExprId) -> Option<u64> {
    let (a, b) = (u64::from(a.raw()), u64::from(b.raw()));
    (a <= ID_MASK && b <= ID_MASK).then_some(tag << 62 | a << ID_BITS | b)
}

/// The word of an application (`tag` 0), lambda (1) or Pi (2) whose
/// children's raw IDs are below `2^31`.
#[inline(always)]
pub(crate) fn pair_unchecked(tag: u64, a: ExprId, b: ExprId) -> u64 {
    tag << 62 | u64::from(a.raw()) << ID_BITS | u64::from(b.raw())
}

#[inline(always)]
fn other(kind: u64, payload: u64) -> u64 {
    OTHER | kind << KIND_SHIFT | payload
}

/// `node` as one word, or `None` if it needs a place in a [`WideStore`].
#[inline(always)]
pub(crate) fn pack(node: Node) -> Option<u64> {
    match node {
        Node::App(a, b) => pair(0, a, b),
        Node::Lam(a, b) => pair(1, a, b),
        Node::Pi(a, b) => pair(2, a, b),
        Node::Const(n, ls) if u64::from(n.raw()) >> NAME_BITS == 0 => {
            Some(other(CONST, u64::from(n.raw()) << 32 | u64::from(ls.raw())))
        }
        Node::Bvar(i) if i as u64 <= PAYLOAD => Some(other(BVAR, i as u64)),
        Node::Local(i) if i as u64 <= PAYLOAD => Some(other(LOCAL, i as u64)),
        Node::ErasedProof => Some(other(ERASED, 0)),
        Node::Nat(n) if n.raw() <= PAYLOAD => Some(other(NAT, n.raw())),
        Node::String(s) => Some(other(STRING, u64::from(s.raw()))),
        Node::ByteArray(b) => Some(other(BYTE_ARRAY, u64::from(b.raw()))),
        Node::Sort(u) => Some(other(SORT, u64::from(u.raw()))),
        _ => None,
    }
}

/// The word of the node at `index` of `wide`.
#[inline(always)]
pub(crate) fn wide_word(index: usize) -> u64 {
    other(WIDE, index as u64)
}

/// Set in the payload of a wide word whose node is only known once a file is
/// read: bits 56..32 and 31..0 are its place in [`WideStore::pending`].
const PENDING: u64 = 1 << (KIND_SHIFT - 1);

/// The word of the node that `pending[chunk][index]` will hold.
#[inline(always)]
pub(crate) fn pending_word(chunk: u32, index: usize) -> u64 {
    debug_assert!(chunk < 1 << 24 && index >> 32 == 0);
    other(WIDE, PENDING | u64::from(chunk) << 32 | index as u64)
}

/// The word of a node that [`pack`] cannot pack: read the node instead.
pub(crate) const UNPACKED: u64 = OTHER | WIDE << KIND_SHIFT | PAYLOAD;

/// An application's function and argument, if `word` is one.
#[inline(always)]
pub(crate) fn as_app(word: u64) -> Option<(ExprId, ExprId)> {
    (word >> 62 == 0).then(|| (id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)))
}

/// A lambda's domain and body, if `word` is one.
#[inline(always)]
pub(crate) fn as_lam(word: u64) -> Option<(ExprId, ExprId)> {
    (word >> 62 == 1).then(|| (id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)))
}

/// A Pi's domain and body, if `word` is one.
#[inline(always)]
pub(crate) fn as_pi(word: u64) -> Option<(ExprId, ExprId)> {
    (word >> 62 == 2).then(|| (id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)))
}

/// A bound variable's index, if `word` is one.
#[inline(always)]
pub(crate) fn as_bvar(word: u64) -> Option<u64> {
    (word >> KIND_SHIFT == (OTHER | BVAR << KIND_SHIFT) >> KIND_SHIFT).then_some(word & PAYLOAD)
}

/// A constant's name and levels, if `word` is a packed constant.
#[inline(always)]
pub(crate) fn as_const(word: u64) -> Option<(Name, Levels)> {
    (word >> KIND_SHIFT == (OTHER | CONST << KIND_SHIFT) >> KIND_SHIFT).then(|| {
        let payload = word & PAYLOAD;
        (
            Name::from_raw((payload >> 32) as u32),
            Levels::from_raw(payload as u32),
        )
    })
}

/// A sort's level, if `word` is one.
#[inline(always)]
pub(crate) fn as_sort(word: u64) -> Option<Univ> {
    (word >> KIND_SHIFT == (OTHER | SORT << KIND_SHIFT) >> KIND_SHIFT)
        .then(|| Univ::from_raw(word as u32))
}

/// Whether `word` points into a [`WideStore`].
#[inline(always)]
pub(crate) fn is_wide(word: u64) -> bool {
    word >> KIND_SHIFT == (OTHER | WIDE << KIND_SHIFT) >> KIND_SHIFT
}

#[inline(always)]
fn id(raw: u64) -> ExprId {
    // SAFETY: `pack` stores the raw values of real IDs, which are not zero.
    unsafe { ExprId::from_raw_unchecked(raw as u32) }
}

/// The node `word` stands for; `wide` holds the nodes too large for a word.
#[inline(always)]
pub(crate) fn unpack(word: u64, wide: &WideStore) -> Node {
    // The children are IDs only in these three kinds: elsewhere the bits
    // may be zero, which no ID is.
    match word >> 62 {
        0 => Node::App(id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)),
        1 => Node::Lam(id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)),
        2 => Node::Pi(id(word >> ID_BITS & ID_MASK), id(word & ID_MASK)),
        _ => unpack_other(word, wide),
    }
}

#[inline(always)]
fn unpack_other(word: u64, wide: &WideStore) -> Node {
    let payload = word & PAYLOAD;
    match word >> KIND_SHIFT & 15 {
        CONST => Node::Const(
            Name::from_raw((payload >> 32) as u32),
            Levels::from_raw(payload as u32),
        ),
        BVAR => Node::Bvar(payload as usize),
        LOCAL => Node::Local(payload as usize),
        ERASED => Node::ErasedProof,
        NAT => Node::Nat(NatLit::from_raw(payload)),
        STRING => Node::String(StrLit::from_raw(payload as u32)),
        BYTE_ARRAY => Node::ByteArray(ByteArrayLit::from_raw(payload as u32)),
        SORT => Node::Sort(Univ::from_raw(payload as u32)),
        _ => wide.get(payload as usize),
    }
}

/// Bucket `b` holds `FIRST << b` nodes, so that appending never moves one.
const FIRST_BITS: u32 = 8;
const BUCKETS: usize = 40;

/// Nodes that do not fit in a word, appended concurrently while loading
/// and never moved. Each remembers the index of the arena node it is, so
/// that truncating the arena can give back the newest.
pub(crate) struct WideStore {
    buckets: [AtomicPtr<(Node, u32)>; BUCKETS],
    len: AtomicUsize,
    /// The words that [`pending_word`]s stand for.
    pub(crate) pending: Vec<Vec<u64>>,
}

impl Default for WideStore {
    fn default() -> Self {
        Self {
            buckets: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())),
            len: AtomicUsize::new(0),
            pending: Vec::new(),
        }
    }
}

#[inline(always)]
fn place(index: usize) -> (usize, usize) {
    let n = index + (1 << FIRST_BITS);
    let bucket = (usize::BITS - 1 - n.leading_zeros()) as usize - FIRST_BITS as usize;
    (bucket, n - (1 << (bucket + FIRST_BITS as usize)))
}

fn bucket_len(bucket: usize) -> usize {
    1 << (bucket + FIRST_BITS as usize)
}

impl WideStore {
    #[cfg(feature = "attribution")]
    pub(crate) fn payload_bytes(&self) -> usize {
        self.buckets.iter().enumerate()
            .filter(|(_, ptr)| !ptr.load(Ordering::Relaxed).is_null())
            .map(|(i, _)| bucket_len(i) * size_of::<(Node, u32)>())
            .sum()
    }

    /// Append the node of arena index `owner`; its word.
    pub(crate) fn push(&self, node: Node, owner: usize) -> u64 {
        let index = self.len.fetch_add(1, Ordering::Relaxed);
        let (bucket, offset) = place(index);
        let mut ptr = self.buckets[bucket].load(Ordering::Acquire);
        if ptr.is_null() {
            // Not filled: threads that lose the race would do so in vain.
            let fresh = Box::<[(Node, u32)]>::new_uninit_slice(bucket_len(bucket));
            let fresh = Box::into_raw(fresh) as *mut (Node, u32);
            match self.buckets[bucket].compare_exchange(
                std::ptr::null_mut(),
                fresh,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => ptr = fresh,
                Err(other) => {
                    // SAFETY: `fresh` came from a boxed slice of this length
                    // that no one else has seen.
                    drop(unsafe {
                        let fresh = fresh.cast::<std::mem::MaybeUninit<(Node, u32)>>();
                        Box::from_raw(std::ptr::slice_from_raw_parts_mut(fresh, bucket_len(bucket)))
                    });
                    ptr = other;
                }
            }
        }
        // SAFETY: `offset` is inside the bucket, and `index` is this call's.
        unsafe { ptr.add(offset).write((node, owner as u32)) };
        wide_word(index)
    }

    #[inline(never)]
    pub(crate) fn get(&self, index: usize) -> Node {
        if index as u64 & PENDING != 0 {
            return unpack(self.settled(wide_word(index)), self);
        }
        let (bucket, offset) = place(index);
        // SAFETY: a word names only a node pushed before it was stored, and
        // loading threads are joined before the nodes they wrote are read.
        unsafe { (*self.buckets[bucket].load(Ordering::Acquire).add(offset)).0 }
    }

    /// `word`, or the word it stands for if it is a [`pending_word`].
    #[inline]
    pub(crate) fn settled(&self, word: u64) -> u64 {
        if is_wide(word) && word & PENDING != 0 {
            self.pending[(word as usize >> 32) & ((1 << 24) - 1)][word as u32 as usize]
        } else {
            word
        }
    }

    /// Give back the newest nodes of arena index `len` or more. Nodes the
    /// parallel loader appended out of order may stay behind: no word
    /// names them once their arena nodes are gone.
    pub(crate) fn truncate(&mut self, len: usize) {
        let mut n = *self.len.get_mut();
        while n > 0 {
            let (bucket, offset) = place(n - 1);
            // SAFETY: the first `n` entries were written.
            let owner = unsafe { (*self.buckets[bucket].load(Ordering::Relaxed).add(offset)).1 };
            if (owner as usize) < len {
                break;
            }
            n -= 1;
        }
        *self.len.get_mut() = n;
    }
}

impl Drop for WideStore {
    fn drop(&mut self) {
        for (bucket, ptr) in self.buckets.iter_mut().enumerate() {
            let ptr = ptr.get_mut().cast::<std::mem::MaybeUninit<(Node, u32)>>();
            if !ptr.is_null() {
                // SAFETY: allocated in `push` as a boxed slice of this length.
                drop(unsafe {
                    Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, bucket_len(bucket)))
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nodes_round_trip() {
        let wide = WideStore::default();
        let e = |raw| ExprId::from_raw(raw).unwrap();
        let big = ExprId::from_raw(u32::MAX).unwrap();
        let nodes = [
            Node::App(e(1), e(2)),
            Node::Lam(e((1 << 31) - 1), e(7)),
            Node::Pi(e(3), e((1 << 31) - 1)),
            Node::App(big, e(2)),
            Node::Bvar(0),
            Node::Bvar(123_456),
            Node::Local(9),
            Node::ErasedProof,
            Node::Nat(NatLit::from_u64(42)),
            Node::Nat(NatLit::from_u64(u64::MAX)),
            Node::Sort(Univ::ONE),
            Node::Const(Name::from_raw(5), Levels::from_raw(u32::MAX)),
            Node::Const(Name::from_raw(u32::MAX), Levels::EMPTY),
            Node::Let(e(1), e(2), e(3)),
            Node::Proj(Name::from_raw(4), 2, e(9)),
        ];
        let words: Vec<u64> = nodes
            .iter()
            .enumerate()
            .map(|(i, &n)| pack(n).unwrap_or_else(|| wide.push(n, i)))
            .collect();
        for (&n, &w) in nodes.iter().zip(&words) {
            assert_eq!(unpack(w, &wide), n);
        }
        let mut wide = wide;
        wide.pending = vec![vec![], words.clone()];
        for (i, &n) in nodes.iter().enumerate() {
            let w = pending_word(1, i);
            assert!(is_wide(w));
            assert_eq!(unpack(w, &wide), n);
            assert_eq!(wide.settled(w), words[i]);
            assert_eq!(wide.settled(words[i]), words[i]);
        }
        for i in 0..5000 {
            let n = Node::Let(e(i + 1), e(i + 2), e(i + 3));
            let w = wide.push(n, 100 + i as usize);
            assert_eq!(unpack(w, &wide), n);
        }
    }
}
