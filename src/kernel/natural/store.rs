//! Natural numbers for the NbE checker, kept once each.
//!
//! Numbers below 2^31 live in the identifier itself. Larger ones are entries:
//! a machine word, a literal of the input (read from its expression node, not
//! copied), or a computed number with the operation that produced it (its
//! recipe). Computed numbers above `Config::large_bits` count against a byte
//! and an entry budget; past it, the least recently used ones drop their
//! digits and keep only their recipe, and are computed again from it when
//! needed (replayed, up to `Config::replay_depth` evicted operands deep).
//! Results of `Nat.pow` have their own budget, as they are the most costly to
//! compute again.
//!
//! Equal numbers usually share an identifier, but not always (a number
//! equal to an evicted one gets a new entry), so equality compares values:
//! identifiers first, then hashes, then digits.

use super::{
    arithmetic::{self, NatOp, NatRef, NatValue, TooLarge},
    recipe::Recipe,
};
use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::Arena,
    },
    hash::HashMap,
};
use num_bigint::BigUint;

/// A natural number of a `NatStore`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NatId(u32);

/// The bit marking a number held in the identifier.
const INLINE: u32 = 1 << 31;

impl NatId {
    pub const ZERO: Self = Self(INLINE);
    pub const ONE: Self = Self(INLINE | 1);

    /// The identifier of a number below 2^31.
    pub fn inline(value: u64) -> Option<Self> {
        (value < u64::from(INLINE)).then(|| Self(value as u32 | INLINE))
    }

    fn inline_value(self) -> Option<u64> {
        (self.0 & INLINE != 0).then(|| u64::from(self.0 & !INLINE))
    }

    fn entry(self) -> Option<usize> {
        (self.0 & INLINE == 0).then_some(self.0 as usize)
    }
}

enum Lit {
    /// A number below 2^64.
    Small(u64),
    /// A literal of the input: the digits are those of the node.
    Input(ExprId),
    Computed {
        value: Box<BigUint>,
        recipe: Recipe,
        touched: u64,
    },
    Evicted(Recipe),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pool {
    /// Never evicted.
    Kept,
    Normal,
    Pow,
}

struct Entry {
    lit: Lit,
    hash: u64,
    pool: Pool,
}

/// Budgets of a `NatStore`.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Computed numbers larger than this many bits may be evicted.
    pub large_bits: u64,
    pub bytes: usize,
    pub count: usize,
    pub pow_bytes: usize,
    pub pow_count: usize,
    /// How many evicted operands deep a replay may go.
    pub replay_depth: u32,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            large_bits: 4096,
            bytes: 3 << 20,
            count: 256,
            pow_bytes: 1 << 20,
            pow_count: 16,
            replay_depth: 32,
        }
    }
}

impl Config {
    /// The defaults, overridden by `AITP_NAT_BYTES`, `AITP_NAT_COUNT`,
    /// `AITP_NAT_POW_BYTES`, `AITP_NAT_POW_COUNT`, `AITP_NAT_REPLAY` and
    /// `AITP_NAT_LARGE_BITS`.
    pub fn from_env() -> Self {
        static CONFIG: std::sync::OnceLock<Config> = std::sync::OnceLock::new();
        *CONFIG.get_or_init(|| {
            fn var<T: std::str::FromStr>(name: &str, default: T) -> T {
                std::env::var(name)
                    .ok()
                    .and_then(|value| value.parse().ok())
                    .unwrap_or(default)
            }
            let default = Self::default();
            Self {
                large_bits: var("AITP_NAT_LARGE_BITS", default.large_bits),
                bytes: var("AITP_NAT_BYTES", default.bytes),
                count: var("AITP_NAT_COUNT", default.count),
                pow_bytes: var("AITP_NAT_POW_BYTES", default.pow_bytes),
                pow_count: var("AITP_NAT_POW_COUNT", default.pow_count),
                replay_depth: var("AITP_NAT_REPLAY", default.replay_depth),
            }
        })
    }
}

/// Why a number could not be produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NatError {
    TooLarge(NatOp),
    /// Replaying an evicted number needed evicted operands too deep.
    ReplayDepth,
}

impl From<TooLarge> for NatError {
    fn from(err: TooLarge) -> Self {
        Self::TooLarge(err.0)
    }
}

/// The result of an operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NatOutcome {
    Nat(NatId),
    Bool(bool),
}

#[derive(Default)]
struct PoolState {
    bytes: usize,
    resident: Vec<u32>,
}

#[derive(Default, Clone, Copy, Debug)]
pub struct Stats {
    pub evictions: u64,
    pub replays: u64,
}

pub struct NatStore {
    entries: Vec<Entry>,
    /// The latest entry with a given value hash.
    by_hash: HashMap<u64, u32>,
    clock: u64,
    /// Bytes of computed numbers that are never evicted.
    kept_bytes: usize,
    normal: PoolState,
    pow: PoolState,
    config: Config,
    pub stats: Stats,
}

impl Default for NatStore {
    fn default() -> Self {
        Self::new(Config::from_env())
    }
}

fn hash_digits(digits: impl Iterator<Item = u64>) -> u64 {
    let mut hash = 0x243f_6a88_85a3_08d3u64;
    for digit in digits {
        hash = (hash.rotate_left(5) ^ digit).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    hash ^ (hash >> 29)
}

fn hash_big(value: &BigUint) -> u64 {
    hash_digits(value.iter_u64_digits())
}

fn hash_small(value: u64) -> u64 {
    hash_digits((value != 0).then_some(value).into_iter())
}

fn size_of(value: &BigUint) -> usize {
    value.bits().div_ceil(8) as usize + std::mem::size_of::<BigUint>()
}

impl NatStore {
    pub fn new(config: Config) -> Self {
        Self {
            entries: Vec::new(),
            by_hash: HashMap::default(),
            clock: 0,
            kept_bytes: 0,
            normal: PoolState::default(),
            pow: PoolState::default(),
            config,
            stats: Stats::default(),
        }
    }

    /// Clear all entries while keeping modest backing table allocations for reuse,
    /// releasing oversized tables so `bytes()` drops back below session reset limits.
    pub fn clear(&mut self) {
        if self.entries.capacity() > 4096 {
            self.entries = Vec::new();
        } else {
            self.entries.clear();
        }
        if self.by_hash.capacity() > 4096 {
            self.by_hash = HashMap::default();
        } else {
            self.by_hash.clear();
        }
        self.clock = 0;
        self.kept_bytes = 0;
        self.normal.bytes = 0;
        if self.normal.resident.capacity() > 4096 {
            self.normal.resident = Vec::new();
        } else {
            self.normal.resident.clear();
        }
        self.pow.bytes = 0;
        if self.pow.resident.capacity() > 4096 {
            self.pow.resident = Vec::new();
        } else {
            self.pow.resident.clear();
        }
    }

    /// Bytes held by computed numbers and the tables, roughly.
    pub fn bytes(&self) -> usize {
        self.kept_bytes
            + self.normal.bytes
            + self.pow.bytes
            + self.entries.capacity() * std::mem::size_of::<Entry>()
            + self.by_hash.capacity() * 16
    }

    /// The number of entries (numbers not held in their identifier).
    #[cfg(test)]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// The value if it fits in a machine word (`<= u64::MAX`).
    #[inline]
    pub fn as_small(&self, id: NatId) -> Option<u64> {
        if let Some(value) = id.inline_value() {
            return Some(value);
        }
        match self.entries[id.0 as usize].lit {
            Lit::Small(value) => Some(value),
            _ => None,
        }
    }

    /// A number of the input, given by its literal node.
    pub fn input(&mut self, term: ExprId, arena: &Arena) -> NatId {
        let Node::Nat(value) = *arena.get(term) else {
            panic!("not a natural number literal");
        };
        if let Some(small) = value.to_u64() {
            return self.small(small);
        }
        let big = value.as_big();
        let hash = hash_big(big);
        if let Some(id) = self.find(hash, NatRef::Big(big), Some(arena)) {
            return id;
        }
        self.push(Lit::Input(term), hash, Pool::Kept)
    }

    /// A number below 2^64.
    pub fn small(&mut self, value: u64) -> NatId {
        if let Some(id) = NatId::inline(value) {
            return id;
        }
        let hash = hash_small(value);
        if let Some(id) = self.find(hash, NatRef::Small(value), None) {
            return id;
        }
        self.push(Lit::Small(value), hash, Pool::Kept)
    }

    /// The entry with this hash and value, if it holds its digits.
    fn find(&mut self, hash: u64, value: NatRef, arena: Option<&Arena>) -> Option<NatId> {
        let &index = self.by_hash.get(&hash)?;
        let entry = &self.entries[index as usize];
        let same = match (&entry.lit, value) {
            (Lit::Small(x), NatRef::Small(y)) => *x == y,
            (Lit::Small(_), NatRef::Big(_)) | (_, NatRef::Small(_)) => false,
            (Lit::Input(term), NatRef::Big(y)) => {
                arena.is_some_and(|arena| matches!(*arena.get(*term), Node::Nat(x) if x.eq_big(y)))
            }
            (Lit::Computed { value, .. }, NatRef::Big(y)) => **value == *y,
            (Lit::Evicted(_), _) => false,
        };
        if !same {
            return None;
        }
        self.touch(index);
        Some(NatId(index))
    }

    fn push(&mut self, lit: Lit, hash: u64, pool: Pool) -> NatId {
        let index = u32::try_from(self.entries.len())
            .ok()
            .filter(|index| index & INLINE == 0)
            .expect("natural number limit");
        self.entries.push(Entry { lit, hash, pool });
        if hash != 0 {
            self.by_hash.insert(hash, index);
        }
        NatId(index)
    }

    fn touch(&mut self, index: u32) {
        self.clock += 1;
        if let Lit::Computed { touched, .. } = &mut self.entries[index as usize].lit {
            *touched = self.clock;
        }
    }

    fn pool(&mut self, pool: Pool) -> Option<&mut PoolState> {
        match pool {
            Pool::Kept => None,
            Pool::Normal => Some(&mut self.normal),
            Pool::Pow => Some(&mut self.pow),
        }
    }

    /// A computed number, with its recipe.
    fn computed(&mut self, value: NatValue, recipe: Recipe, arena: &Arena) -> NatId {
        let value = match value {
            NatValue::Small(small) => return self.small(small),
            NatValue::Big(value) => value,
            NatValue::Bool(_) => unreachable!("a predicate's result is not a number"),
        };
        let pool = self.pool_for(&value, recipe.op);
        // Large computed intermediates are rarely duplicated or compared directly;
        // skipping full-limb hashing avoids scanning tens of KB per operation.
        let hash = if pool == Pool::Kept {
            let h = hash_big(&value);
            if let Some(id) = self.find(h, NatRef::Big(&value), Some(arena)) {
                return id;
            }
            h
        } else {
            0
        };
        let bytes = size_of(&value);
        self.clock += 1;
        let lit = Lit::Computed {
            value: Box::new(value),
            recipe,
            touched: self.clock,
        };
        let id = self.push(lit, hash, pool);
        match self.pool(pool) {
            Some(state) => {
                state.bytes += bytes;
                state.resident.push(id.0);
            }
            None => self.kept_bytes += bytes,
        }
        id
    }

    fn pool_for(&self, value: &BigUint, op: NatOp) -> Pool {
        if value.bits() <= self.config.large_bits {
            Pool::Kept
        } else if op == NatOp::Pow {
            Pool::Pow
        } else {
            Pool::Normal
        }
    }

    /// Make a number's digits available, computing it again if it was
    /// evicted.
    pub fn ensure(&mut self, id: NatId, arena: &Arena) -> Result<(), NatError> {
        self.ensure_at(id, arena, 0)
    }

    fn ensure_at(&mut self, id: NatId, arena: &Arena, depth: u32) -> Result<(), NatError> {
        let Some(index) = id.entry() else {
            return Ok(());
        };
        let Lit::Evicted(recipe) = self.entries[index].lit else {
            self.touch(index as u32);
            return Ok(());
        };
        if depth >= self.config.replay_depth {
            return Err(NatError::ReplayDepth);
        }
        self.ensure_at(recipe.left, arena, depth + 1)?;
        self.ensure_at(recipe.right, arena, depth + 1)?;
        let value = arithmetic::compute_ref(
            recipe.op,
            self.peek(recipe.left, arena),
            self.peek(recipe.right, arena),
        )?;
        match value {
            NatValue::Small(small) => {
                self.entries[index].lit = Lit::Small(small);
                self.entries[index].pool = Pool::Kept;
                return Ok(());
            }
            NatValue::Bool(_) => unreachable!("an evicted number is not a bool"),
            NatValue::Big(value) => {
                self.stats.replays += 1;
                let bytes = size_of(&value);
                self.clock += 1;
                let pool = self.entries[index].pool;
                self.entries[index].lit = Lit::Computed {
                    value: Box::new(value),
                    recipe,
                    touched: self.clock,
                };
                if let Some(state) = self.pool(pool) {
                    state.bytes += bytes;
                    state.resident.push(index as u32);
                }
            }
        }
        Ok(())
    }

    /// A number's digits, which must be available (`ensure`).
    pub fn peek<'a>(&'a self, id: NatId, arena: &'a Arena) -> NatRef<'a> {
        if let Some(value) = id.inline_value() {
            return NatRef::Small(value);
        }
        match &self.entries[id.0 as usize].lit {
            Lit::Small(value) => NatRef::Small(*value),
            Lit::Input(term) => match *arena.get(*term) {
                Node::Nat(value) => NatRef::Big(value.as_big()),
                _ => unreachable!("an input number is a literal"),
            },
            Lit::Computed { value, .. } => NatRef::Big(value),
            Lit::Evicted(_) => panic!("an evicted number was read without `ensure`"),
        }
    }

    /// A number as a `BigUint`.
    pub fn value(&mut self, id: NatId, arena: &Arena) -> Result<BigUint, NatError> {
        self.ensure(id, arena)?;
        Ok(self.peek(id, arena).to_biguint())
    }

    pub fn is_zero(&self, id: NatId) -> bool {
        // Zero is always held in its identifier.
        id == NatId::ZERO
    }

    /// Apply a native operation.
    pub fn compute(
        &mut self,
        op: NatOp,
        left: NatId,
        right: NatId,
        arena: &Arena,
    ) -> Result<NatOutcome, NatError> {
        self.ensure(left, arena)?;
        self.ensure(right, arena)?;
        let value = arithmetic::compute_ref(op, self.peek(left, arena), self.peek(right, arena))?;
        let outcome = match value {
            NatValue::Bool(value) => NatOutcome::Bool(value),
            value => NatOutcome::Nat(self.computed(value, Recipe { op, left, right }, arena)),
        };
        let keep = match outcome {
            NatOutcome::Nat(id) => Some(id),
            NatOutcome::Bool(_) => None,
        };
        self.trim(keep);
        Ok(outcome)
    }

    /// `id + offset`.
    pub fn add_small(&mut self, id: NatId, offset: u64, arena: &Arena) -> Result<NatId, NatError> {
        if offset == 0 {
            return Ok(id);
        }
        // Cancel `(orig - 1) + k` from `Nat.casesOn`/`Nat.rec` (`strictN`) without
        // materializing a huge intermediate `orig - 1` just to add 1 back.
        if let Some(index) = id.entry()
            && let Lit::Evicted(Recipe {
                op: NatOp::Sub,
                left: orig,
                right: NatId::ONE,
            }) = self.entries[index].lit
        {
            return self.add_small(orig, offset - 1, arena);
        }
        let offset = self.small(offset);
        match self.compute(NatOp::Add, id, offset, arena)? {
            NatOutcome::Nat(id) => Ok(id),
            NatOutcome::Bool(_) => unreachable!(),
        }
    }

    /// `id - 1`.
    pub fn pred(&mut self, id: NatId, _arena: &Arena) -> Result<NatId, NatError> {
        if let Some(small) = self.as_small(id) {
            return Ok(self.small(small.saturating_sub(1)));
        }
        // For large numbers (`> u64::MAX`, hence guaranteed `>= 1`), record `id - 1`
        // lazily as a recipe so `Nat.succ (pred x)` cancels in O(1) without copying.
        let recipe = Recipe {
            op: NatOp::Sub,
            left: id,
            right: NatId::ONE,
        };
        Ok(self.push(Lit::Evicted(recipe), 0, Pool::Normal))
    }

    /// Whether two numbers are equal, by value.
    pub fn equal(&mut self, a: NatId, b: NatId, arena: &Arena) -> Result<bool, NatError> {
        if a == b {
            return Ok(true);
        }
        let (Some(x), Some(y)) = (a.entry(), b.entry()) else {
            // Numbers below 2^31 are always held in their identifier.
            return Ok(false);
        };
        let (hx, hy) = (self.entries[x].hash, self.entries[y].hash);
        if hx != 0 && hy != 0 && hx != hy {
            return Ok(false);
        }
        self.ensure(a, arena)?;
        self.ensure(b, arena)?;
        let same = match (self.peek(a, arena), self.peek(b, arena)) {
            (NatRef::Small(x), NatRef::Small(y)) => x == y,
            (NatRef::Big(x), NatRef::Big(y)) => x.bits() == y.bits() && x == y,
            _ => false,
        };
        self.trim(None);
        Ok(same)
    }

    /// Evict the least recently used numbers past the budgets, except `keep`.
    fn trim(&mut self, keep: Option<NatId>) {
        let config = self.config;
        let keep = keep.and_then(NatId::entry).map(|index| index as u32);
        for (pool, bytes, count) in [
            (Pool::Normal, config.bytes, config.count),
            (Pool::Pow, config.pow_bytes, config.pow_count),
        ] {
            loop {
                let state = self.pool(pool).unwrap();
                if state.bytes <= bytes && state.resident.len() <= count {
                    break;
                }
                let state = match pool {
                    Pool::Normal => &self.normal,
                    _ => &self.pow,
                };
                let oldest = state
                    .resident
                    .iter()
                    .enumerate()
                    .filter(|(_, index)| Some(**index) != keep)
                    .min_by_key(|(_, index)| match self.entries[**index as usize].lit {
                        Lit::Computed { touched, .. } => touched,
                        _ => 0,
                    })
                    .map(|(position, &index)| (position, index));
                let Some((position, index)) = oldest else {
                    break;
                };
                let entry = &mut self.entries[index as usize];
                let Lit::Computed { value, recipe, .. } = &entry.lit else {
                    unreachable!("a resident number has its digits");
                };
                let bytes = size_of(value);
                entry.lit = Lit::Evicted(*recipe);
                let state = self.pool(pool).unwrap();
                state.resident.swap_remove(position);
                state.bytes -= bytes;
                self.stats.evictions += 1;
            }
        }
    }

    /// Decimal digits, for diagnostics.
    pub fn display(&mut self, id: NatId, arena: &Arena) -> String {
        match self.value(id, arena) {
            Ok(value) => value.to_string(),
            Err(_) => "<evicted>".into(),
        }
    }
}
