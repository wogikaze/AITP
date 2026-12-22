//! Lean's native `Nat` operations on numbers, apart from any term or value
//! representation: the kernel, `hc`, and the fast evaluator all call
//! these and keep the results in their own forms.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

/// Lean's limit on the size of a numeral produced by a native operation.
pub const MAX_BITS: u64 = 128 * 1024 * 1024 * 8;

/// A native operation of `Nat` (`Nat.add`, …, `Nat.ble`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum NatOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Gcd,
    Pow,
    Shl,
    Shr,
    And,
    Or,
    Xor,
    Beq,
    Ble,
}

impl NatOp {
    /// The operation named by the part of a constant's name after `Nat`
    /// (`s3:add` for `Nat.add`).
    pub fn from_field(field: &str) -> Option<Self> {
        Some(match field {
            "s3:add" => Self::Add,
            "s3:sub" => Self::Sub,
            "s3:mul" => Self::Mul,
            "s3:pow" => Self::Pow,
            "s3:gcd" => Self::Gcd,
            "s3:mod" => Self::Mod,
            "s3:div" => Self::Div,
            "s3:beq" => Self::Beq,
            "s3:ble" => Self::Ble,
            "s4:land" => Self::And,
            "s3:lor" => Self::Or,
            "s3:xor" => Self::Xor,
            "s9:shiftLeft" => Self::Shl,
            "s10:shiftRight" => Self::Shr,
            _ => return None,
        })
    }

    /// Whether the operation returns a `Bool` rather than a `Nat`.
    pub fn is_predicate(self) -> bool {
        matches!(self, Self::Beq | Self::Ble)
    }
}

/// The result of a native operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NatResult {
    Nat(BigUint),
    Bool(bool),
}

/// A result beyond Lean's numeral size limit (`MAX_BITS`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TooLarge(pub NatOp);

/// A number given either as a machine word or as a big number.
#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub enum NatRef<'a> {
    Small(u64),
    #[allow(dead_code)]
    Big(&'a BigUint),
}

#[cfg(test)]
impl NatRef<'_> {
    pub fn as_small(self) -> Option<u64> {
        match self {
            Self::Small(n) => Some(n),
            Self::Big(n) => n.to_u64(),
        }
    }
}

/// A result as a machine word when it fits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NatValue {
    Small(u64),
    #[allow(dead_code)]
    Big(BigUint),
    Bool(bool),
}

/// Evaluate a native operation on two numbers.
pub fn compute(op: NatOp, a: &BigUint, b: &BigUint) -> Result<NatResult, TooLarge> {
    let value = match op {
        NatOp::Add => a + b,
        NatOp::Sub if a < b => BigUint::zero(),
        NatOp::Sub => a - b,
        NatOp::Mul => mul(a, b),
        NatOp::Mod if b.is_zero() => a.clone(),
        NatOp::Mod => a % b,
        NatOp::Div if b.is_zero() => BigUint::zero(),
        NatOp::Div => a / b,
        NatOp::Gcd => a.gcd(b),
        NatOp::And => a & b,
        NatOp::Or => a | b,
        NatOp::Xor => a ^ b,
        NatOp::Pow if b.to_u32().is_none() => return Err(TooLarge(op)),
        NatOp::Pow if b.is_zero() => BigUint::one(),
        NatOp::Pow if *a <= BigUint::one() => a.clone(),
        NatOp::Pow => {
            if let Some(small_a) = a.to_u64()
                && small_a.is_power_of_two()
            {
                let shift_per = u64::from(small_a.trailing_zeros());
                let exp = b
                    .to_u64()
                    .and_then(|e| e.checked_mul(shift_per))
                    .filter(|total| *total < MAX_BITS)
                    .ok_or(TooLarge(op))?;
                BigUint::one() << exp
            } else {
                let exponent = b
                    .to_u32()
                    .filter(|exp| u64::from(*exp) <= MAX_BITS / a.bits())
                    .ok_or(TooLarge(op))?;
                a.pow(exponent)
            }
        }
        NatOp::Shl if a.is_zero() => BigUint::zero(),
        NatOp::Shl => {
            let shift = b
                .to_u64()
                .filter(|shift| *shift <= MAX_BITS - a.bits())
                .ok_or(TooLarge(op))?;
            a << shift
        }
        NatOp::Shr => b
            .to_u64()
            .filter(|shift| *shift < a.bits())
            .map_or_else(BigUint::zero, |shift| a >> shift),
        NatOp::Beq => return Ok(NatResult::Bool(a == b)),
        NatOp::Ble => return Ok(NatResult::Bool(a <= b)),
    };
    Ok(NatResult::Nat(value))
}

/// Evaluate a native operation, on machine words when both operands and the
/// result fit, with direct mixed `(Big, u64)` fast paths before falling back
/// to full `BigUint` arithmetic.
#[cfg(test)]
pub fn compute_ref(op: NatOp, a: NatRef, b: NatRef) -> Result<NatValue, TooLarge> {
    if let (Some(x), Some(y)) = (a.as_small(), b.as_small()) {
        if op == NatOp::Pow && u32::try_from(y).is_err() {
            return Err(TooLarge(op));
        }
        if let Some(result) = compute_small(op, x, y) {
            return Ok(result);
        }
        // Fast power-of-two `Pow` and `Shl` when result overflows u64.
        if op == NatOp::Pow && x.is_power_of_two() {
            let shift_per = u64::from(x.trailing_zeros());
            let total = y
                .checked_mul(shift_per)
                .filter(|&s| s < MAX_BITS)
                .ok_or(TooLarge(op))?;
            return Ok(from_big(BigUint::one() << total));
        }
        if op == NatOp::Shl && x != 0 {
            let x_bits = u64::from(64 - x.leading_zeros());
            if y > MAX_BITS - x_bits {
                return Err(TooLarge(op));
            }
            return Ok(from_big(BigUint::from(x) << y));
        }
    }
    // Mixed `(Big, Small)` / `(Small, Big)` fast paths: avoid allocating `BigUint::from(small)`.
    match (a, b) {
        (NatRef::Big(big), NatRef::Small(small)) if big.bits() > 64 => {
            return compute_big_small(op, big, small);
        }
        (NatRef::Small(small), NatRef::Big(big)) if big.bits() > 64 => {
            return compute_small_big(op, small, big);
        }
        _ => {}
    }
    fn big(n: NatRef<'_>) -> std::borrow::Cow<'_, BigUint> {
        match n {
            NatRef::Small(n) => std::borrow::Cow::Owned(BigUint::from(n)),
            NatRef::Big(n) => std::borrow::Cow::Borrowed(n),
        }
    }
    let (a, b) = (big(a), big(b));
    Ok(match compute(op, &a, &b)? {
        NatResult::Bool(value) => NatValue::Bool(value),
        NatResult::Nat(value) => from_big(value),
    })
}

#[cfg(test)]
#[inline]
fn from_big(value: BigUint) -> NatValue {
    match value.to_u64() {
        Some(small) => NatValue::Small(small),
        None => NatValue::Big(value),
    }
}

#[cfg(test)]
fn compute_big_small(op: NatOp, a: &BigUint, b: u64) -> Result<NatValue, TooLarge> {
    Ok(match op {
        NatOp::Add => NatValue::Big(a + b),
        NatOp::Sub => from_big(a - b),
        NatOp::Mul if b == 0 => NatValue::Small(0),
        NatOp::Mul if b == 1 => NatValue::Big(a.clone()),
        NatOp::Mul if b.is_power_of_two() => NatValue::Big(a << u64::from(b.trailing_zeros())),
        NatOp::Mul => NatValue::Big(a * b),
        NatOp::Div if b == 0 => NatValue::Small(0),
        NatOp::Div if b == 1 => NatValue::Big(a.clone()),
        NatOp::Div if b.is_power_of_two() => from_big(a >> u64::from(b.trailing_zeros())),
        NatOp::Div => from_big(a / b),
        NatOp::Mod if b == 0 => NatValue::Big(a.clone()),
        NatOp::Mod if b.is_power_of_two() => {
            NatValue::Small(a.iter_u64_digits().next().unwrap_or(0) & (b - 1))
        }
        NatOp::Mod => NatValue::Small((a % b).to_u64().unwrap_or(0)),
        NatOp::And => NatValue::Small(a.iter_u64_digits().next().unwrap_or(0) & b),
        NatOp::Or => NatValue::Big(a | BigUint::from(b)),
        NatOp::Xor => NatValue::Big(a ^ BigUint::from(b)),
        NatOp::Shr => {
            if b >= a.bits() {
                NatValue::Small(0)
            } else {
                from_big(a >> b)
            }
        }
        NatOp::Shl => {
            if b > MAX_BITS - a.bits() {
                return Err(TooLarge(op));
            }
            NatValue::Big(a << b)
        }
        NatOp::Beq => NatValue::Bool(false),
        NatOp::Ble => NatValue::Bool(false),
        NatOp::Pow if b == 0 => NatValue::Small(1),
        NatOp::Pow => {
            let exp = u32::try_from(b)
                .ok()
                .filter(|exp| u64::from(*exp) <= MAX_BITS / a.bits())
                .ok_or(TooLarge(op))?;
            NatValue::Big(a.pow(exp))
        }
        NatOp::Gcd => {
            if b == 0 {
                NatValue::Big(a.clone())
            } else {
                let rem = (a % b).to_u64().unwrap_or(0);
                NatValue::Small(gcd(b, rem))
            }
        }
    })
}

#[cfg(test)]
fn compute_small_big(op: NatOp, a: u64, b: &BigUint) -> Result<NatValue, TooLarge> {
    if op == NatOp::Pow && b.to_u32().is_none() {
        return Err(TooLarge(op));
    }
    Ok(match op {
        NatOp::Add => NatValue::Big(b + a),
        NatOp::Sub => NatValue::Small(0),
        NatOp::Mul if a == 0 => NatValue::Small(0),
        NatOp::Mul if a == 1 => NatValue::Big(b.clone()),
        NatOp::Mul if a.is_power_of_two() => NatValue::Big(b << u64::from(a.trailing_zeros())),
        NatOp::Mul => NatValue::Big(b * a),
        NatOp::Div => NatValue::Small(0),
        NatOp::Mod => NatValue::Small(a),
        NatOp::And => NatValue::Small(b.iter_u64_digits().next().unwrap_or(0) & a),
        NatOp::Or => NatValue::Big(b | BigUint::from(a)),
        NatOp::Xor => NatValue::Big(b ^ BigUint::from(a)),
        NatOp::Shr => NatValue::Small(0),
        NatOp::Shl if a == 0 => NatValue::Small(0),
        NatOp::Shl => return Err(TooLarge(op)),
        NatOp::Beq => NatValue::Bool(false),
        NatOp::Ble => NatValue::Bool(true),
        NatOp::Pow if a <= 1 => NatValue::Small(a),
        NatOp::Pow => return Err(TooLarge(op)),
        NatOp::Gcd => {
            if a == 0 {
                NatValue::Big(b.clone())
            } else {
                let rem = (b % a).to_u64().unwrap_or(0);
                NatValue::Small(gcd(a, rem))
            }
        }
    })
}

/// The operation on machine words, or `None` when the result does not fit.
pub fn compute_small(op: NatOp, a: u64, b: u64) -> Option<NatValue> {
    let value = match op {
        NatOp::Add => a.checked_add(b)?,
        NatOp::Sub => a.saturating_sub(b),
        NatOp::Mul => a.checked_mul(b)?,
        NatOp::Div => a.checked_div(b).unwrap_or(0),
        NatOp::Mod => a.checked_rem(b).unwrap_or(a),
        NatOp::Gcd => gcd(a, b),
        NatOp::And => a & b,
        NatOp::Or => a | b,
        NatOp::Xor => a ^ b,
        NatOp::Pow if u32::try_from(b).is_err() => return None,
        NatOp::Pow if b == 0 => 1,
        NatOp::Pow if a <= 1 => a,
        NatOp::Pow => a.checked_pow(u32::try_from(b).ok()?)?,
        NatOp::Shl if a == 0 => 0,
        NatOp::Shl if b < 64 && u64::from(a.leading_zeros()) >= b => a << b,
        NatOp::Shl => return None,
        NatOp::Shr if b >= 64 => 0,
        NatOp::Shr => a >> b,
        NatOp::Beq => return Some(NatValue::Bool(a == b)),
        NatOp::Ble => return Some(NatValue::Bool(a <= b)),
    };
    Some(NatValue::Small(value))
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Shortest operand for which a separated product is tried.
const SEPARATED_SHORT_BITS: u64 = 1024;
/// Longest operand above which a separated product is tried.
const SEPARATED_LONG_BITS: u64 = 2016;

/// Multiplication, by a separated product when it applies.
pub fn mul(a: &BigUint, b: &BigUint) -> BigUint {
    let (short, long) = if a.bits() <= b.bits() { (a, b) } else { (b, a) };
    if short.bits() <= SEPARATED_SHORT_BITS
        && long.bits() > SEPARATED_LONG_BITS
        && let Some(product) = separated_product(short, long)
    {
        return product;
    }
    a * b
}

/// The product of `short` and a sparse `long`, when the set bits of `long`
/// are at least `short`'s width apart: the partial products `short << p`,
/// one per set bit `p` of `long`, then occupy disjoint bit ranges, so their
/// sum is their union and no carry ever propagates. `None` when two set
/// bits are closer than that.
pub fn separated_product(short: &BigUint, long: &BigUint) -> Option<BigUint> {
    let width = short.bits();
    if width == 0 || long.bits() == 0 {
        return Some(BigUint::zero());
    }
    if width > SEPARATED_SHORT_BITS {
        return None;
    }
    // Single scan of `long` in 64-bit words: verify gaps and record set-bit positions.
    let max_count = (long.bits() / 32) as usize;
    thread_local! {
        static SCRATCH: std::cell::RefCell<(Vec<usize>, Vec<u64>)> =
            const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }
    SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (positions, out) = &mut *guard;
        positions.clear();
        let mut previous: Option<u64> = None;
        for (index, mut digit) in long.iter_u64_digits().enumerate() {
            if digit == 0 {
                continue;
            }
            let base = index as u64 * 64;
            while digit != 0 {
                let position = base + u64::from(digit.trailing_zeros());
                if previous.is_some_and(|previous| position - previous < width) {
                    return None;
                }
                if positions.len() >= max_count {
                    return None;
                }
                previous = Some(position);
                positions.push(position as usize);
                digit &= digit - 1;
            }
        }
        let mut short_words = [0u64; 16];
        let mut short_len = 0usize;
        for w in short.iter_u64_digits() {
            short_words[short_len] = w;
            short_len += 1;
        }
        let total_u64 = (long.bits() + width).div_ceil(64) as usize + 1;
        out.clear();
        out.resize(total_u64, 0);
        if short_len == 1 {
            let part = short_words[0];
            for &position in positions.iter() {
                let word = position >> 6;
                let shift = position & 63;
                out[word] |= part << shift;
                if shift != 0 {
                    out[word + 1] |= part >> (64 - shift);
                }
            }
        } else {
            let short_slice = &short_words[..short_len];
            for &position in positions.iter() {
                let word = position >> 6;
                let shift = position & 63;
                if shift == 0 {
                    for (offset, &part) in short_slice.iter().enumerate() {
                        out[word + offset] |= part;
                    }
                } else {
                    let rshift = 64 - shift;
                    for (offset, &part) in short_slice.iter().enumerate() {
                        out[word + offset] |= part << shift;
                        out[word + offset + 1] |= part >> rshift;
                    }
                }
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        #[cfg(target_endian = "little")]
        {
            let slice32 = unsafe {
                std::slice::from_raw_parts(out.as_ptr() as *const u32, out.len() * 2)
            };
            Some(BigUint::from_slice(slice32))
        }
        #[cfg(not(target_endian = "little"))]
        {
            let mut slice32 = Vec::with_capacity(out.len() * 2);
            for &w in out.iter() {
                slice32.push(w as u32);
                slice32.push((w >> 32) as u32);
            }
            Some(BigUint::from_slice(&slice32))
        }
    })
}
