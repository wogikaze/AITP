//! Natural numbers for the fast evaluator, kept once each.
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
    arithmetic::{NatOp, TooLarge},
    bignat::{self, Computed, return_buf, take_buf},
    recipe::Recipe,
};
use crate::{
    arena::{
        expr::{ExprId, Node},
        interner::Arena,
        lit::NatLit,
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
    /// A literal of the input, by its interned digits. Not by the node's
    /// `ExprId`: a store outlives the sessions whose overlay nodes it reads
    /// (`fast_eval`'s), and a truncated overlay reuses or drops their ids.
    Input(NatLit),
    Computed {
        limbs: Vec<u64>,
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
    #[inline(always)]
    pub fn from_env() -> Self {
        Self::default()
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
    free_bufs: Vec<Vec<u64>>,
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

fn hash_limbs(limbs: &[u64]) -> u64 {
    hash_digits(limbs.iter().copied())
}

fn size_of_limbs(limbs: &[u64]) -> usize {
    limbs.len() * std::mem::size_of::<u64>() + std::mem::size_of::<Vec<u64>>()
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
            free_bufs: Vec::new(),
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
        self.free_bufs.clear();
    }

    /// Bytes held by computed numbers and the tables, roughly.
    pub fn bytes(&self) -> usize {
        let recycled: usize = self
            .free_bufs
            .iter()
            .map(|b| b.capacity() * std::mem::size_of::<u64>())
            .sum();
        self.kept_bytes
            + self.normal.bytes
            + self.pow.bytes
            + recycled
            + self.entries.capacity() * std::mem::size_of::<Entry>()
            + self.by_hash.capacity() * 16
    }

    /// Bytes of the large numbers whose digits are there.
    #[cfg(test)]
    pub fn held_bytes(&self) -> usize {
        self.normal.bytes + self.pow.bytes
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
        let Node::Nat(value) = arena.get(term) else {
            panic!("not a natural number literal");
        };
        if let Some(small) = value.to_u64() {
            return self.small(small);
        }
        let big = value.as_big();
        let hash = hash_big(big);
        if let Some(id) = self.find_big(hash, big) {
            return id;
        }
        self.push(Lit::Input(value), hash, Pool::Kept)
    }

    /// A number below 2^64.
    pub fn small(&mut self, value: u64) -> NatId {
        if let Some(id) = NatId::inline(value) {
            return id;
        }
        let hash = hash_small(value);
        if let Some(id) = self.find_small(hash, value) {
            return id;
        }
        self.push(Lit::Small(value), hash, Pool::Kept)
    }

    fn find_small(&mut self, hash: u64, value: u64) -> Option<NatId> {
        let &index = self.by_hash.get(&hash)?;
        if !matches!(self.entries[index as usize].lit, Lit::Small(x) if x == value) {
            return None;
        }
        self.touch(index);
        Some(NatId(index))
    }

    fn find_big(&mut self, hash: u64, value: &BigUint) -> Option<NatId> {
        let &index = self.by_hash.get(&hash)?;
        let same = match &self.entries[index as usize].lit {
            Lit::Input(x) => x.eq_big(value),
            Lit::Computed { limbs, .. } => bignat::eq_biguint(limbs, value),
            _ => false,
        };
        if !same {
            return None;
        }
        self.touch(index);
        Some(NatId(index))
    }

    fn find_limbs(&mut self, hash: u64, value: &[u64]) -> Option<NatId> {
        let &index = self.by_hash.get(&hash)?;
        let same = match &self.entries[index as usize].lit {
            Lit::Computed { limbs, .. } => limbs.as_slice() == value,
            Lit::Input(x) => bignat::eq_biguint(value, x.as_big()),
            _ => false,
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
    fn computed(&mut self, value: Computed, recipe: Recipe) -> NatId {
        let limbs = match value {
            Computed::Small(small) => return self.small(small),
            Computed::Big(limbs) => limbs,
            Computed::Bool(_) => unreachable!("a predicate's result is not a number"),
        };
        let pool = self.pool_for(&limbs, recipe.op);
        // Large computed intermediates are rarely duplicated or compared directly;
        // skipping full-limb hashing avoids scanning tens of KB per operation.
        let hash = if pool == Pool::Kept {
            let h = hash_limbs(&limbs);
            if let Some(id) = self.find_limbs(h, &limbs) {
                return_buf(&mut self.free_bufs, limbs);
                return id;
            }
            h
        } else {
            0
        };
        let bytes = size_of_limbs(&limbs);
        self.clock += 1;
        let lit = Lit::Computed {
            limbs,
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

    fn pool_for(&self, limbs: &[u64], op: NatOp) -> Pool {
        if bignat::bits(limbs) <= self.config.large_bits {
            Pool::Kept
        } else if op == NatOp::Pow {
            Pool::Pow
        } else {
            Pool::Normal
        }
    }

    fn compute_ids(&mut self, op: NatOp, left: NatId, right: NatId) -> Result<Computed, TooLarge> {
        let mut a_small = [0u64; 1];
        let mut b_small = [0u64; 1];
        let mut a_tmp: Option<Vec<u64>> = None;
        let mut b_tmp: Option<Vec<u64>> = None;

        let a_slice: &[u64] = if let Some(v) = left.inline_value() {
            if v == 0 {
                &[]
            } else {
                a_small[0] = v;
                &a_small
            }
        } else {
            match &self.entries[left.0 as usize].lit {
                Lit::Small(0) => &[],
                Lit::Small(v) => {
                    a_small[0] = *v;
                    &a_small
                }
                Lit::Computed { limbs, .. } => limbs.as_slice(),
                Lit::Input(nat) => {
                    let big = nat.as_big();
                    let mut buf = take_buf(&mut self.free_bufs, big.bits().div_ceil(64) as usize);
                    bignat::from_biguint_into(big, &mut buf);
                    a_tmp = Some(buf);
                    a_tmp.as_deref().unwrap()
                }
                Lit::Evicted(_) => panic!("an evicted number was read without `ensure`"),
            }
        };

        let b_slice: &[u64] = if let Some(v) = right.inline_value() {
            if v == 0 {
                &[]
            } else {
                b_small[0] = v;
                &b_small
            }
        } else {
            match &self.entries[right.0 as usize].lit {
                Lit::Small(0) => &[],
                Lit::Small(v) => {
                    b_small[0] = *v;
                    &b_small
                }
                Lit::Computed { limbs, .. } => limbs.as_slice(),
                Lit::Input(nat) => {
                    let big = nat.as_big();
                    let mut buf = take_buf(&mut self.free_bufs, big.bits().div_ceil(64) as usize);
                    bignat::from_biguint_into(big, &mut buf);
                    b_tmp = Some(buf);
                    b_tmp.as_deref().unwrap()
                }
                Lit::Evicted(_) => panic!("an evicted number was read without `ensure`"),
            }
        };

        let result = bignat::compute_slices(op, a_slice, b_slice, &mut self.free_bufs);
        if let Some(buf) = a_tmp {
            return_buf(&mut self.free_bufs, buf);
        }
        if let Some(buf) = b_tmp {
            return_buf(&mut self.free_bufs, buf);
        }
        result
    }

    /// Make a number's digits available, computing it again if it was
    /// evicted.
    pub fn ensure(&mut self, id: NatId, _arena: &Arena) -> Result<(), NatError> {
        // Numbers replayed only for the next one are dropped again, which
        // may replay one twice: that stops after this many.
        let mut frugal = 1024;
        match self.ensure_at(id, 0, &mut frugal) {
            // What was dropped may have made a later replay deeper.
            Err(NatError::ReplayDepth) => self.ensure_at(id, 0, &mut 0),
            result => result,
        }
    }

    fn is_evicted(&self, id: NatId) -> bool {
        id.entry().is_some_and(|index| matches!(self.entries[index].lit, Lit::Evicted(_)))
    }

    fn ensure_at(&mut self, id: NatId, depth: u32, frugal: &mut u32) -> Result<(), NatError> {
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
        let replayed = [recipe.left, recipe.right].map(|operand| self.is_evicted(operand));
        self.ensure_at(recipe.left, depth + 1, frugal)?;
        self.ensure_at(recipe.right, depth + 1, frugal)?;
        let value = self.compute_ids(recipe.op, recipe.left, recipe.right)?;
        if *frugal > 0 && self.normal.bytes + self.pow.bytes > self.config.bytes {
            *frugal -= 1;
            for (operand, replayed) in [recipe.left, recipe.right].into_iter().zip(replayed) {
                if replayed {
                    self.evict(operand);
                }
            }
        }
        match value {
            Computed::Small(small) => {
                self.entries[index].lit = Lit::Small(small);
                self.entries[index].pool = Pool::Kept;
                return Ok(());
            }
            Computed::Bool(_) => unreachable!("an evicted number is not a bool"),
            Computed::Big(limbs) => {
                self.stats.replays += 1;
                let bytes = size_of_limbs(&limbs);
                self.clock += 1;
                let pool = self.entries[index].pool;
                self.entries[index].lit = Lit::Computed {
                    limbs,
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

    /// A number as a `BigUint`.
    pub fn value(&mut self, id: NatId, arena: &Arena) -> Result<BigUint, NatError> {
        self.ensure(id, arena)?;
        if let Some(small) = id.inline_value() {
            return Ok(small.into());
        }
        Ok(match &self.entries[id.0 as usize].lit {
            Lit::Small(v) => (*v).into(),
            Lit::Input(v) => v.to_biguint(),
            Lit::Computed { limbs, .. } => bignat::to_biguint(limbs),
            Lit::Evicted(_) => panic!("an evicted number was read without `ensure`"),
        })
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
        let value = self.compute_ids(op, left, right)?;
        let outcome = match value {
            Computed::Bool(value) => NatOutcome::Bool(value),
            value => NatOutcome::Nat(self.computed(value, Recipe { op, left, right })),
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
        let same = match (&self.entries[x].lit, &self.entries[y].lit) {
            (Lit::Small(a), Lit::Small(b)) => a == b,
            (Lit::Computed { limbs: a, .. }, Lit::Computed { limbs: b, .. }) => a == b,
            (Lit::Input(a), Lit::Input(b)) => a == b || a.as_big() == b.as_big(),
            (Lit::Computed { limbs, .. }, Lit::Input(b))
            | (Lit::Input(b), Lit::Computed { limbs, .. }) => bignat::eq_biguint(limbs, b.as_big()),
            _ => false,
        };
        self.trim(None);
        Ok(same)
    }

    /// Drop the digits of a large computed number, if they are there.
    fn evict(&mut self, id: NatId) {
        let Some(index) = id.entry() else { return };
        let Entry { lit: Lit::Computed { .. }, pool, .. } = self.entries[index] else { return };
        let Some(state) = self.pool(pool) else { return };
        let Some(position) = state.resident.iter().rposition(|&at| at as usize == index) else {
            return;
        };
        self.evict_at(pool, position);
    }

    /// Drop the digits of the number at `position` of the pool's residents.
    fn evict_at(&mut self, pool: Pool, position: usize) {
        let state = self.pool(pool).expect("a pool with residents");
        let index = state.resident.swap_remove(position);
        let entry = &mut self.entries[index as usize];
        let Lit::Computed { recipe, .. } = entry.lit else {
            unreachable!("a resident number has its digits");
        };
        let old = std::mem::replace(&mut entry.lit, Lit::Evicted(recipe));
        let Lit::Computed { limbs, .. } = old else {
            unreachable!();
        };
        let bytes = size_of_limbs(&limbs);
        return_buf(&mut self.free_bufs, limbs);
        self.pool(pool).expect("a pool with residents").bytes -= bytes;
        self.stats.evictions += 1;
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
                    .map(|(position, _)| position);
                let Some(position) = oldest else {
                    break;
                };
                self.evict_at(pool, position);
            }
        }
    }

}
