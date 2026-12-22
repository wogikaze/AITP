//! Property tests against plain `BigUint` arithmetic, with a fixed-seed
//! generator so that failures reproduce.

use super::{
    arithmetic::{self, NatOp, NatRef, NatResult, NatValue},
    store::{Config, NatError, NatId, NatOutcome, NatStore},
};
use crate::arena::{expr::Node, interner::Arena};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A number of up to `bits` bits, often small or a power of two.
    fn nat(&mut self, bits: u64) -> BigUint {
        match self.below(6) {
            0 => BigUint::from(self.below(4)),
            1 => BigUint::one() << self.below(bits.max(1)),
            2 => BigUint::from(self.next()),
            _ => {
                let bits = self.below(bits.max(1)) + 1;
                let digits = (0..bits.div_ceil(32)).map(|_| self.next() as u32).collect();
                BigUint::new(digits) >> (bits.div_ceil(32) * 32 - bits)
            }
        }
    }

    /// A number whose set bits are at least `gap` apart.
    fn sparse(&mut self, bits: u64, gap: u64) -> BigUint {
        let mut value = BigUint::zero();
        let mut position = self.below(gap.max(1));
        while position < bits {
            value.set_bit(position, true);
            position += gap + self.below(gap.max(1) * 2);
        }
        value
    }
}

const OPS: [NatOp; 14] = [
    NatOp::Add,
    NatOp::Sub,
    NatOp::Mul,
    NatOp::Div,
    NatOp::Mod,
    NatOp::Gcd,
    NatOp::Pow,
    NatOp::Shl,
    NatOp::Shr,
    NatOp::And,
    NatOp::Or,
    NatOp::Xor,
    NatOp::Beq,
    NatOp::Ble,
];

/// The operations as Lean defines them, written directly.
fn reference(op: NatOp, a: &BigUint, b: &BigUint) -> Option<NatResult> {
    use num_integer::Integer;
    Some(NatResult::Nat(match op {
        NatOp::Add => a + b,
        NatOp::Sub => {
            if a < b {
                BigUint::zero()
            } else {
                a - b
            }
        }
        NatOp::Mul => a * b,
        NatOp::Div => {
            if b.is_zero() {
                BigUint::zero()
            } else {
                a / b
            }
        }
        NatOp::Mod => {
            if b.is_zero() {
                a.clone()
            } else {
                a % b
            }
        }
        NatOp::Gcd => a.gcd(b),
        NatOp::Pow => {
            let exponent = b.to_u32()?;
            if a.bits() * u64::from(exponent) > 1 << 16 {
                return None;
            }
            a.pow(exponent)
        }
        NatOp::Shl => {
            let shift = b.to_u64()?;
            if shift > 1 << 16 {
                return None;
            }
            a << shift
        }
        NatOp::Shr => match b.to_u64() {
            Some(shift) => a >> shift,
            None => BigUint::zero(),
        },
        NatOp::And => a & b,
        NatOp::Or => a | b,
        NatOp::Xor => a ^ b,
        NatOp::Beq => return Some(NatResult::Bool(a == b)),
        NatOp::Ble => return Some(NatResult::Bool(a <= b)),
    }))
}

#[test]
fn compute_matches_reference() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for _ in 0..20_000 {
        let op = OPS[rng.below(OPS.len() as u64) as usize];
        let (a, b) = (rng.nat(300), rng.nat(if op == NatOp::Pow { 6 } else { 300 }));
        let Some(expected) = reference(op, &a, &b) else {
            continue;
        };
        assert_eq!(arithmetic::compute(op, &a, &b).unwrap(), expected, "{op:?} {a} {b}");
    }
}

#[test]
fn machine_words_match_big_numbers() {
    let mut rng = Rng(0x0dd_ba11);
    for _ in 0..100_000 {
        let op = OPS[rng.below(OPS.len() as u64) as usize];
        let a = if rng.below(2) == 0 { rng.below(1 << 20) } else { rng.next() };
        let b = match op {
            NatOp::Pow | NatOp::Shl | NatOp::Shr => rng.below(80),
            _ if rng.below(4) == 0 => 0,
            _ => rng.next() >> rng.below(64),
        };
        let expected = arithmetic::compute(op, &a.into(), &b.into()).unwrap();
        if let Some(small) = arithmetic::compute_small(op, a, b) {
            let small = match small {
                NatValue::Small(n) => NatResult::Nat(n.into()),
                NatValue::Bool(v) => NatResult::Bool(v),
                NatValue::Big(_) => unreachable!(),
            };
            assert_eq!(small, expected, "{op:?} {a} {b}");
        }
        let mixed = arithmetic::compute_ref(op, NatRef::Small(a), NatRef::Small(b)).unwrap();
        let mixed = match mixed {
            NatValue::Small(n) => NatResult::Nat(n.into()),
            NatValue::Big(n) => NatResult::Nat(n),
            NatValue::Bool(v) => NatResult::Bool(v),
        };
        assert_eq!(mixed, expected, "{op:?} {a} {b}");
    }
}

#[test]
fn separated_products_are_products() {
    let mut rng = Rng(0x5eed);
    let mut separated = 0;
    for _ in 0..2_000 {
        let short = rng.nat(1024);
        let width = short.bits().max(1);
        let long = if rng.below(4) == 0 {
            rng.nat(8000)
        } else {
            let (bits, gap) = (2017 + rng.below(20_000), width + rng.below(3));
            rng.sparse(bits, gap)
        };
        if let Some(product) = arithmetic::separated_product(&short, &long) {
            separated += 1;
            assert_eq!(product, &short * &long);
        }
        assert_eq!(arithmetic::mul(&short, &long), &short * &long);
        assert_eq!(arithmetic::mul(&long, &short), &short * &long);
    }
    assert!(separated > 1000, "only {separated} separated products");
}

#[test]
fn close_bits_are_not_separated() {
    let short = BigUint::from(0b1011u32);
    let long = (BigUint::one() << 3000u32) | (BigUint::one() << 3002u32);
    assert_eq!(arithmetic::separated_product(&short, &long), None);
    assert_eq!(arithmetic::mul(&short, &long), &short * &long);
}

fn small_config() -> Config {
    Config {
        large_bits: 64,
        bytes: 600,
        count: 3,
        pow_bytes: 300,
        pow_count: 1,
        replay_depth: 64,
    }
}

fn outcome_value(store: &mut NatStore, outcome: NatOutcome, arena: &Arena) -> NatResult {
    match outcome {
        NatOutcome::Nat(id) => NatResult::Nat(store.value(id, arena).unwrap()),
        NatOutcome::Bool(value) => NatResult::Bool(value),
    }
}

/// Random computations in a store that keeps very few numbers: every number
/// read back, whether kept, evicted and replayed, or never stored, is right,
/// and equality is by value.
#[test]
fn store_with_evictions_matches_reference() {
    let mut rng = Rng(0xfeed_beef);
    let mut arena = Arena::default();
    let mut store = NatStore::new(small_config());
    let mut known: Vec<(NatId, BigUint)> = Vec::new();
    for _ in 0..40 {
        let value = rng.nat(400);
        let term = arena.intern(Node::Nat(crate::arena::lit::NatLit::from_big(value.clone())));
        known.push((store.input(term, &arena), value));
    }
    for _ in 0..6_000 {
        let op = OPS[rng.below(OPS.len() as u64) as usize];
        let (x, a) = known[rng.below(known.len() as u64) as usize].clone();
        let (y, b) = match op {
            NatOp::Pow => {
                let exponent = rng.below(5);
                (store.small(exponent), BigUint::from(exponent))
            }
            NatOp::Shl => {
                let shift = rng.below(300);
                (store.small(shift), BigUint::from(shift))
            }
            _ => known[rng.below(known.len() as u64) as usize].clone(),
        };
        if a.bits() > 3000 || b.bits() > 3000 {
            continue;
        }
        let Some(expected) = reference(op, &a, &b) else {
            continue;
        };
        let outcome = store.compute(op, x, y, &arena).unwrap();
        assert_eq!(outcome_value(&mut store, outcome, &arena), expected, "{op:?}");
        if let (NatOutcome::Nat(id), NatResult::Nat(value)) = (outcome, expected) {
            known.push((id, value));
        }
        // Read back an older number, and compare two of them.
        let (old, value) = known[rng.below(known.len() as u64) as usize].clone();
        assert_eq!(store.value(old, &arena).unwrap(), value);
        let (other, other_value) = known[rng.below(known.len() as u64) as usize].clone();
        assert_eq!(store.equal(old, other, &arena).unwrap(), value == other_value);
    }
    assert!(store.stats.evictions > 100, "{:?}", store.stats);
    assert!(store.stats.replays > 10, "{:?}", store.stats);
}

/// The same number computed after its first copy was evicted gets another
/// identifier, and the two are still equal.
#[test]
fn equal_numbers_with_different_identifiers() {
    let arena = Arena::default();
    let mut store = NatStore::new(Config {
        count: 1,
        ..small_config()
    });
    let big = store.small(u64::MAX);
    let first = match store.compute(NatOp::Mul, big, big, &arena).unwrap() {
        NatOutcome::Nat(id) => id,
        NatOutcome::Bool(_) => unreachable!(),
    };
    let other = match store.compute(NatOp::Add, big, big, &arena).unwrap() {
        NatOutcome::Nat(id) => id,
        NatOutcome::Bool(_) => unreachable!(),
    };
    store.compute(NatOp::Mul, other, other, &arena).unwrap();
    assert!(store.stats.evictions >= 1);
    let second = match store.compute(NatOp::Mul, big, big, &arena).unwrap() {
        NatOutcome::Nat(id) => id,
        NatOutcome::Bool(_) => unreachable!(),
    };
    assert_ne!(first, second);
    assert!(store.equal(first, second, &arena).unwrap());
    assert!(!store.equal(first, other, &arena).unwrap());
}

#[test]
fn replay_depth_is_bounded() {
    let arena = Arena::default();
    let mut store = NatStore::new(Config {
        count: 1,
        replay_depth: 2,
        ..small_config()
    });
    // Each number evicts the one before, its operand.
    let mut current = store.small(u64::MAX);
    let mut chain = Vec::new();
    for _ in 0..6 {
        current = match store.compute(NatOp::Mul, current, NatId::inline(3).unwrap(), &arena) {
            Ok(NatOutcome::Nat(id)) => id,
            other => panic!("{other:?}"),
        };
        chain.push(current);
    }
    // The fifth needs four evicted operands before it, the first none.
    assert_eq!(store.value(chain[4], &arena), Err(NatError::ReplayDepth));
    let expected = BigUint::from(u64::MAX) * 3u32;
    assert_eq!(store.value(chain[0], &arena), Ok(expected));
}

/// Replaying a long chain of large numbers leaves only the last of them.
#[test]
fn a_replay_drops_what_it_used() {
    let arena = Arena::default();
    let mut store = NatStore::new(Config { bytes: 4096, ..Config::default() });
    let shift = store.small(8_000);
    let mut current = store.small(u64::MAX);
    let mut expected = BigUint::from(u64::MAX);
    let mut chain = Vec::new();
    for _ in 0..24 {
        current = match store.compute(NatOp::Shl, current, shift, &arena) {
            Ok(NatOutcome::Nat(id)) => id,
            other => panic!("{other:?}"),
        };
        expected <<= 8_000u32;
        chain.push((current, expected.clone()));
    }
    let largest = 24 * 8_000 / 8;
    for (id, expected) in chain.iter().rev().chain(&chain) {
        let before = store.held_bytes();
        store.ensure(*id, &arena).unwrap();
        assert!(store.held_bytes() <= before + largest + 4096 + largest / 8);
        assert_eq!(store.value(*id, &arena).as_ref(), Ok(expected));
    }
}

#[test]
fn small_numbers_are_inline_and_canonical() {
    let arena = Arena::default();
    let mut store = NatStore::new(Config::default());
    assert_eq!(store.small(0), NatId::ZERO);
    assert_eq!(store.small(1), NatId::ONE);
    let big = store.small(1 << 40);
    assert_eq!(store.small(1 << 40), big);
    let pred = store.pred(NatId::inline(1 << 30).unwrap(), &arena).unwrap();
    assert_eq!(pred, NatId::inline((1 << 30) - 1).unwrap());
    let sum = store.add_small(NatId::inline((1 << 31) - 1).unwrap(), 1, &arena).unwrap();
    assert_eq!(store.value(sum, &arena).unwrap(), BigUint::from(1u64 << 31));
    assert_eq!(store.pred(sum, &arena).unwrap(), NatId::inline((1 << 31) - 1).unwrap());
    assert_eq!(store.len(), 2);
}

#[test]
fn too_large_results_fail() {
    let arena = Arena::default();
    let mut store = NatStore::new(Config::default());
    let two = NatId::inline(2).unwrap();
    let huge = store.small(u64::MAX);
    assert!(matches!(
        store.compute(NatOp::Pow, two, huge, &arena),
        Err(NatError::TooLarge(NatOp::Pow))
    ));
    assert!(matches!(
        store.compute(NatOp::Shl, two, huge, &arena),
        Err(NatError::TooLarge(NatOp::Shl))
    ));
}

/// A worker's arena is an overlay that each session end truncates, while a
/// store (`fast_eval`'s) outlives sessions. An input literal recorded from
/// a truncated overlay node must neither be read through its old id when the
/// same value comes in again (the id may now be past the overlay's end), nor
/// change value when the id is reused by another literal.
#[test]
fn input_literals_outlive_overlay_truncation() {
    use crate::arena::lit::NatLit;
    let v = BigUint::one() << 64u32;
    let w = BigUint::one() << 65u32;
    let mut base = Arena::default();
    base.disable_index();
    let in_base = base.push_unindexed(Node::Nat(NatLit::from_big(v.clone())));
    let mut overlay = Arena::overlay(std::sync::Arc::new(base));
    // As on a large export, the base is not indexed: an equal literal built
    // in the overlay is a node of its own.
    let mark = overlay.checkpoint();
    overlay.push_unindexed(Node::Bvar(0));
    let in_overlay = overlay.push_unindexed(Node::Nat(NatLit::from_big(v.clone())));
    assert_ne!(in_overlay, in_base);
    let mut store = NatStore::new(small_config());
    let a = store.input(in_overlay, &overlay);
    // The session ends.
    overlay.truncate(mark);
    // The same value again, from the base: the old entry is not read through
    // its dangling id.
    let b = store.input(in_base, &overlay);
    assert_eq!(store.value(b, &overlay).unwrap(), v);
    assert!(store.equal(a, b, &overlay).unwrap());
    // The id is reused by another literal: the number recorded before keeps
    // its value.
    overlay.push_unindexed(Node::Bvar(0));
    let reused = overlay.push_unindexed(Node::Nat(NatLit::from_big(w.clone())));
    assert_eq!(reused, in_overlay);
    assert_eq!(store.value(a, &overlay).unwrap(), v);
    let c = store.input(reused, &overlay);
    assert_eq!(store.value(c, &overlay).unwrap(), w);
    assert!(!store.equal(a, c, &overlay).unwrap());
}
