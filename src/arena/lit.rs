use super::intern::{
    Interner, StrInterner, adopt_str, freeze_str, lookup, lookup_str, update, update_str,
    with_interner, with_str_interner,
};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::sync::Arc;

with_interner!(BIG_NATS, BigUint);
with_str_interner!(STR_LITS);
with_interner!(BYTE_ARRAYS, [u8]);

const BIG_BIT: u64 = 1u64 << 63;

/// Compact `Copy` natural number literal (8 bytes, `needs_drop == false`).
/// Values `< 2^63` are stored inline; larger values are interned in `BIG_NATS`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NatLit(u64);

impl NatLit {
    pub const ZERO: Self = Self(0);

    #[inline]
    pub fn from_u64(n: u64) -> Self {
        if n < BIG_BIT {
            Self(n)
        } else {
            Self::from_big(BigUint::from(n))
        }
    }

    pub fn from_big(n: BigUint) -> Self {
        if let Some(small) = n.to_u64()
            && small < BIG_BIT
        {
            return Self(small);
        }
        let id = update(&BIG_NATS, |table| {
            table.intern(&n, |v| Box::leak(Box::new(v.clone())))
        });
        Self(BIG_BIT | u64::from(id))
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn is_inline(self) -> bool {
        (self.0 & BIG_BIT) == 0
    }

    #[inline]
    pub fn raw(self) -> u64 {
        self.0
    }

    /// The literal whose [`Self::raw`] is `raw`.
    #[inline(always)]
    pub(crate) const fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    #[inline]
    pub fn to_u64(self) -> Option<u64> {
        if self.is_inline() {
            Some(self.0)
        } else {
            self.as_big().to_u64()
        }
    }

    #[inline]
    pub fn as_big(self) -> &'static BigUint {
        debug_assert!(!self.is_inline());
        lookup(&BIG_NATS, self.0 as u32)
    }

    #[inline]
    pub fn to_biguint(self) -> BigUint {
        if self.is_inline() {
            BigUint::from(self.0)
        } else {
            self.as_big().clone()
        }
    }

    #[inline]
    pub fn bits(self) -> u64 {
        if self.is_inline() {
            64 - u64::from(self.0.leading_zeros())
        } else {
            self.as_big().bits()
        }
    }

    #[inline]
    pub fn pred(self) -> Self {
        debug_assert!(!self.is_zero());
        if self.is_inline() {
            Self(self.0 - 1)
        } else {
            Self::from_big(self.as_big() - 1u32)
        }
    }

    #[inline]
    pub fn eq_big(self, other: &BigUint) -> bool {
        if self.is_inline() {
            other.to_u64() == Some(self.0)
        } else {
            self.as_big() == other
        }
    }
}

impl std::fmt::Display for NatLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_inline() {
            write!(f, "{}", self.0)
        } else {
            write!(f, "{}", self.as_big())
        }
    }
}

impl std::fmt::Debug for NatLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "NatLit({self})")
    }
}

/// Compact `Copy` string literal (4 bytes, `needs_drop == false`), interned
/// per thread (and shared via `SharedTables`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StrLit(u32);

impl StrLit {
    pub fn new(s: &str) -> Self {
        Self(update_str(&STR_LITS, |table| table.intern(s)))
    }

    #[inline]
    pub fn as_str(self) -> &'static str {
        lookup_str(&STR_LITS, self.0)
    }

    #[inline]
    pub fn raw(self) -> u32 {
        self.0
    }

    /// The literal whose [`Self::raw`] is `raw`.
    #[inline(always)]
    pub(crate) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

impl std::ops::Deref for StrLit {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Display for StrLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::fmt::Debug for StrLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "StrLit({:?})", self.as_str())
    }
}

/// Compact `Copy` byte array literal (4 bytes, `needs_drop == false`), interned
/// per thread (and shared via `SharedTables`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ByteArrayLit(u32);

impl ByteArrayLit {
    pub fn new(bytes: &[u8]) -> Self {
        let id = update(&BYTE_ARRAYS, |table| {
            table.intern(bytes, |b| Box::leak(b.to_vec().into_boxed_slice()))
        });
        Self(id)
    }

    /// Decode a Lean 4.38 export format 3.2.0 `byteArrayVal` hex string:
    /// even number of strictly lowercase ASCII hex digits (`0-9`, `a-f`).
    pub fn from_hex(hex: &str) -> Option<Self> {
        let raw = hex.as_bytes();
        if raw.len() % 2 != 0 {
            return None;
        }
        let mut out = Vec::with_capacity(raw.len() / 2);
        let nibble = |b: u8| -> Option<u8> {
            match b {
                b'0'..=b'9' => Some(b - b'0'),
                b'a'..=b'f' => Some(b - b'a' + 10),
                _ => None,
            }
        };
        for pair in raw.chunks_exact(2) {
            let hi = nibble(pair[0])?;
            let lo = nibble(pair[1])?;
            out.push((hi << 4) | lo);
        }
        Some(Self::new(&out))
    }

    #[inline]
    pub fn as_bytes(self) -> &'static [u8] {
        lookup(&BYTE_ARRAYS, self.0)
    }

    #[inline]
    pub fn raw(self) -> u32 {
        self.0
    }

    /// The literal whose [`Self::raw`] is `raw`.
    #[inline(always)]
    pub(crate) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

impl std::fmt::Debug for ByteArrayLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ByteArrayLit({:?})", self.as_bytes())
    }
}

pub(crate) type FrozenLits = (
    Arc<Interner<BigUint>>,
    Arc<StrInterner>,
    Arc<Interner<[u8]>>,
);

pub(crate) fn freeze_lits() -> FrozenLits {
    (
        super::intern::freeze(&BIG_NATS),
        freeze_str(&STR_LITS),
        super::intern::freeze(&BYTE_ARRAYS),
    )
}

pub(crate) fn adopt_lits((nats, strs, bytes): FrozenLits) {
    super::intern::adopt(&BIG_NATS, nats);
    adopt_str(&STR_LITS, strs);
    super::intern::adopt(&BYTE_ARRAYS, bytes);
}
