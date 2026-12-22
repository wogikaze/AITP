//! 64-bit limb arithmetic for `NatStore` computed big integers.
//!
//! All hot operations write directly into a caller-supplied (recycled)
//! `Vec<u64>` buffer to avoid allocator churn and extra `BigUint` copies.
//! Rarely-used heavy operations (`Div`, `Mod`, `Gcd`, general `Mul`/`Pow`)
//! delegate to `num_bigint::BigUint`.

use super::arithmetic::{self, MAX_BITS, NatOp, TooLarge};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::cmp::Ordering;

/// Normalized `Vec<u64>` invariant: no trailing zero limbs.
#[inline]
pub(super) fn trim(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

#[inline]
pub(super) fn bits(limbs: &[u64]) -> u64 {
    match limbs.last() {
        None => 0,
        Some(&top) => (limbs.len() as u64 - 1) * 64 + u64::from(64 - top.leading_zeros()),
    }
}

#[inline]
pub(super) fn cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

pub(super) fn to_biguint(limbs: &[u64]) -> BigUint {
    if limbs.is_empty() {
        return BigUint::default();
    }
    #[cfg(target_endian = "little")]
    {
        let slice32 =
            unsafe { std::slice::from_raw_parts(limbs.as_ptr() as *const u32, limbs.len() * 2) };
        BigUint::from_slice(slice32)
    }
    #[cfg(not(target_endian = "little"))]
    {
        let mut slice32 = Vec::with_capacity(limbs.len() * 2);
        for &w in limbs {
            slice32.push(w as u32);
            slice32.push((w >> 32) as u32);
        }
        BigUint::from_slice(&slice32)
    }
}

#[inline]
pub(super) fn from_biguint_into(v: &BigUint, out: &mut Vec<u64>) {
    out.clear();
    out.extend(v.iter_u64_digits());
    trim(out);
}

#[inline]
pub(super) fn eq_biguint(limbs: &[u64], big: &BigUint) -> bool {
    if bits(limbs) != big.bits() {
        return false;
    }
    let mut it = big.iter_u64_digits();
    for &w in limbs {
        if it.next() != Some(w) {
            return false;
        }
    }
    it.next().is_none()
}

pub(super) enum Computed {
    Small(u64),
    Big(Vec<u64>),
    Bool(bool),
}

const MAX_RECYCLED_BUFS: usize = 16;
const MIN_RECYCLED_LIMBS: usize = 64;
const MAX_RECYCLED_LIMBS: usize = (4 << 20) / 8;

pub(super) fn take_buf(pool: &mut Vec<Vec<u64>>, min_cap: usize) -> Vec<u64> {
    if min_cap >= MIN_RECYCLED_LIMBS && !pool.is_empty() {
        let mut best_idx = None;
        let mut best_cap = usize::MAX;
        for (i, b) in pool.iter().enumerate() {
            let cap = b.capacity();
            if cap >= min_cap && cap < best_cap {
                best_cap = cap;
                best_idx = Some(i);
            }
        }
        if let Some(i) = best_idx {
            let mut b = pool.swap_remove(i);
            b.clear();
            return b;
        }
        let mut b = pool.pop().unwrap();
        b.clear();
        if b.capacity() < min_cap {
            b.reserve(min_cap);
        }
        return b;
    }
    Vec::with_capacity(min_cap)
}

pub(super) fn return_buf(pool: &mut Vec<Vec<u64>>, mut buf: Vec<u64>) {
    let cap = buf.capacity();
    if (MIN_RECYCLED_LIMBS..=MAX_RECYCLED_LIMBS).contains(&cap) && pool.len() < MAX_RECYCLED_BUFS {
        buf.clear();
        pool.push(buf);
    }
}

#[inline]
fn finish_buf(mut out: Vec<u64>, pool: &mut Vec<Vec<u64>>) -> Computed {
    trim(&mut out);
    match out.len() {
        0 => {
            return_buf(pool, out);
            Computed::Small(0)
        }
        1 => {
            let v = out[0];
            return_buf(pool, out);
            Computed::Small(v)
        }
        _ => Computed::Big(out),
    }
}

fn add_slices(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    out.clear();
    out.reserve(long.len() + 1);
    let mut carry = false;
    for (&x, &y) in long.iter().zip(short.iter()) {
        let (s1, c1) = x.overflowing_add(y);
        let (s2, c2) = s1.overflowing_add(u64::from(carry));
        out.push(s2);
        carry = c1 | c2;
    }
    let rest = &long[short.len()..];
    if carry {
        let mut idx = 0;
        while idx < rest.len() {
            let (s, c) = rest[idx].overflowing_add(1);
            out.push(s);
            idx += 1;
            if !c {
                carry = false;
                out.extend_from_slice(&rest[idx..]);
                break;
            }
        }
        if carry {
            out.push(1);
        }
    } else {
        out.extend_from_slice(rest);
    }
}

fn sub_slices(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    out.clear();
    if cmp(a, b) != Ordering::Greater {
        return;
    }
    out.reserve(a.len());
    let mut borrow = false;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let (d1, b1) = x.overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        out.push(d2);
        borrow = b1 | b2;
    }
    let rest = &a[b.len()..];
    if borrow {
        let mut idx = 0;
        while idx < rest.len() {
            let (d, br) = rest[idx].overflowing_sub(1);
            out.push(d);
            idx += 1;
            if !br {
                out.extend_from_slice(&rest[idx..]);
                break;
            }
        }
    } else {
        out.extend_from_slice(rest);
    }
}

fn and_slices(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    let n = a.len().min(b.len());
    out.clear();
    out.reserve(n);
    out.extend(a[..n].iter().zip(&b[..n]).map(|(&x, &y)| x & y));
}

fn or_slices(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let n = short.len();
    out.clear();
    out.reserve(long.len());
    out.extend(long[..n].iter().zip(short).map(|(&x, &y)| x | y));
    out.extend_from_slice(&long[n..]);
}

fn xor_slices(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let n = short.len();
    out.clear();
    out.reserve(long.len());
    out.extend(long[..n].iter().zip(short).map(|(&x, &y)| x ^ y));
    out.extend_from_slice(&long[n..]);
}

fn shl_slice(a: &[u64], shift: u64, out: &mut Vec<u64>) {
    out.clear();
    if a.is_empty() {
        return;
    }
    let word_shift = (shift / 64) as usize;
    let bit_shift = (shift & 63) as u32;
    out.reserve(word_shift + a.len() + usize::from(bit_shift != 0));
    out.resize(word_shift, 0);
    if bit_shift == 0 {
        out.extend_from_slice(a);
    } else {
        let rshift = 64 - bit_shift;
        let mut carry = 0u64;
        for &w in a {
            out.push((w << bit_shift) | carry);
            carry = w >> rshift;
        }
        if carry != 0 {
            out.push(carry);
        }
    }
}

fn shr_slice(a: &[u64], shift: u64, out: &mut Vec<u64>) {
    out.clear();
    let word_shift = (shift / 64) as usize;
    if word_shift >= a.len() {
        return;
    }
    let bit_shift = (shift & 63) as u32;
    let src = &a[word_shift..];
    if bit_shift == 0 {
        out.extend_from_slice(src);
    } else {
        let lshift = 64 - bit_shift;
        out.reserve(src.len());
        for pair in src.windows(2) {
            out.push((pair[0] >> bit_shift) | (pair[1] << lshift));
        }
        let last = src[src.len() - 1] >> bit_shift;
        if last != 0 {
            out.push(last);
        }
    }
}

fn mul_u64_slice(a: &[u64], b: u64, out: &mut Vec<u64>) {
    out.clear();
    if a.is_empty() || b == 0 {
        return;
    }
    if b == 1 {
        out.extend_from_slice(a);
        return;
    }
    if b.is_power_of_two() {
        shl_slice(a, u64::from(b.trailing_zeros()), out);
        return;
    }
    out.reserve(a.len() + 1);
    let mut carry = 0u128;
    let b128 = u128::from(b);
    for &w in a {
        let prod = u128::from(w) * b128 + carry;
        out.push(prod as u64);
        carry = prod >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
}

/// Shortest operand for which a separated product is tried.
const SEPARATED_SHORT_BITS: u64 = 1024;
/// Longest operand above which a separated product is tried.
const SEPARATED_LONG_BITS: u64 = 2016;

/// Direct 64-bit limb separated product writing into recycled `out`.
fn separated_product_into(short: &[u64], long: &[u64], out: &mut Vec<u64>) -> bool {
    let width = bits(short);
    let long_bits = bits(long);
    if width == 0 || long_bits == 0 {
        out.clear();
        return true;
    }
    if width > SEPARATED_SHORT_BITS || long_bits <= SEPARATED_LONG_BITS {
        return false;
    }
    let max_count = (long_bits / 32) as usize;
    thread_local! {
        static POSITIONS: std::cell::RefCell<Vec<usize>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }
    POSITIONS.with(|cell| {
        let mut positions = cell.borrow_mut();
        positions.clear();
        let mut previous: Option<u64> = None;
        for (index, &raw) in long.iter().enumerate() {
            let mut digit = raw;
            if digit == 0 {
                continue;
            }
            let base = index as u64 * 64;
            while digit != 0 {
                let position = base + u64::from(digit.trailing_zeros());
                if previous.is_some_and(|prev| position - prev < width) {
                    return false;
                }
                if positions.len() >= max_count {
                    return false;
                }
                previous = Some(position);
                positions.push(position as usize);
                digit &= digit - 1;
            }
        }
        let total_u64 = (long_bits + width).div_ceil(64) as usize + 1;
        out.clear();
        out.resize(total_u64, 0);
        if short.len() == 1 {
            let part = short[0];
            for &position in positions.iter() {
                let word = position >> 6;
                let shift = position & 63;
                out[word] |= part << shift;
                if shift != 0 {
                    out[word + 1] |= part >> (64 - shift);
                }
            }
        } else {
            for &position in positions.iter() {
                let word = position >> 6;
                let shift = position & 63;
                if shift == 0 {
                    for (offset, &part) in short.iter().enumerate() {
                        out[word + offset] |= part;
                    }
                } else {
                    let rshift = 64 - shift;
                    for (offset, &part) in short.iter().enumerate() {
                        out[word + offset] |= part << shift;
                        out[word + offset + 1] |= part >> rshift;
                    }
                }
            }
        }
        true
    })
}

fn pow2_into(exp: u64, out: &mut Vec<u64>) {
    out.clear();
    let word = (exp / 64) as usize;
    let bit = (exp & 63) as u32;
    out.resize(word + 1, 0);
    out[word] = 1u64 << bit;
}

/// Evaluate `op(a, b)` on 64-bit limb slices, reusing buffers from `pool`.
pub(super) fn compute_slices(
    op: NatOp,
    a: &[u64],
    b: &[u64],
    pool: &mut Vec<Vec<u64>>,
) -> Result<Computed, TooLarge> {
    // Lean's kernel refuses to evaluate `Nat.pow` unless the exponent fits in
    // a 32-bit unsigned integer, even when the result would be 0 or 1.
    if op == NatOp::Pow && (b.len() > 1 || b.first().is_some_and(|&v| v > u32::MAX as u64)) {
        return Err(TooLarge(op));
    }
    if a.len() <= 1 && b.len() <= 1 {
        let x = a.first().copied().unwrap_or(0);
        let y = b.first().copied().unwrap_or(0);
        if let Some(res) = arithmetic::compute_small(op, x, y) {
            return Ok(match res {
                arithmetic::NatValue::Small(n) => Computed::Small(n),
                arithmetic::NatValue::Bool(v) => Computed::Bool(v),
                arithmetic::NatValue::Big(v) => {
                    let mut out = take_buf(pool, 2);
                    from_biguint_into(&v, &mut out);
                    finish_buf(out, pool)
                }
            });
        }
        if op == NatOp::Pow && x.is_power_of_two() {
            let shift_per = u64::from(x.trailing_zeros());
            let total = y
                .checked_mul(shift_per)
                .filter(|&s| s < MAX_BITS)
                .ok_or(TooLarge(op))?;
            let mut out = take_buf(pool, (total / 64) as usize + 1);
            pow2_into(total, &mut out);
            return Ok(finish_buf(out, pool));
        }
        if op == NatOp::Shl && x != 0 {
            let x_bits = u64::from(64 - x.leading_zeros());
            if y > MAX_BITS - x_bits {
                return Err(TooLarge(op));
            }
            let mut out = take_buf(pool, ((y + x_bits) / 64) as usize + 2);
            shl_slice(&[x], y, &mut out);
            return Ok(finish_buf(out, pool));
        }
    }

    match op {
        NatOp::Add => {
            let mut out = take_buf(pool, a.len().max(b.len()) + 1);
            add_slices(a, b, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Sub => {
            if cmp(a, b) != Ordering::Greater {
                return Ok(Computed::Small(0));
            }
            let mut out = take_buf(pool, a.len());
            sub_slices(a, b, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::And => {
            let n = a.len().min(b.len());
            if n == 0 {
                return Ok(Computed::Small(0));
            }
            if n == 1 {
                return Ok(Computed::Small(a[0] & b[0]));
            }
            let mut out = take_buf(pool, n);
            and_slices(a, b, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Or => {
            let mut out = take_buf(pool, a.len().max(b.len()));
            or_slices(a, b, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Xor => {
            let mut out = take_buf(pool, a.len().max(b.len()));
            xor_slices(a, b, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Shl => {
            if a.is_empty() {
                return Ok(Computed::Small(0));
            }
            if b.len() > 1 {
                return Err(TooLarge(op));
            }
            let shift = b.first().copied().unwrap_or(0);
            let a_bits = bits(a);
            if shift > MAX_BITS - a_bits {
                return Err(TooLarge(op));
            }
            let mut out = take_buf(pool, (shift / 64) as usize + a.len() + 1);
            shl_slice(a, shift, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Shr => {
            if a.is_empty() || b.len() > 1 {
                return Ok(Computed::Small(0));
            }
            let shift = b.first().copied().unwrap_or(0);
            let a_bits = bits(a);
            if shift >= a_bits {
                return Ok(Computed::Small(0));
            }
            let out_len = a.len().saturating_sub((shift / 64) as usize);
            let mut out = take_buf(pool, out_len);
            shr_slice(a, shift, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Beq => Ok(Computed::Bool(a == b)),
        NatOp::Ble => Ok(Computed::Bool(cmp(a, b) != Ordering::Greater)),
        NatOp::Mul => {
            if a.is_empty() || b.is_empty() {
                return Ok(Computed::Small(0));
            }
            if b.len() == 1 {
                let mut out = take_buf(pool, a.len() + 1);
                mul_u64_slice(a, b[0], &mut out);
                return Ok(finish_buf(out, pool));
            }
            if a.len() == 1 {
                let mut out = take_buf(pool, b.len() + 1);
                mul_u64_slice(b, a[0], &mut out);
                return Ok(finish_buf(out, pool));
            }
            let (short, long) = if bits(a) <= bits(b) { (a, b) } else { (b, a) };
            let mut out = take_buf(pool, short.len() + long.len() + 1);
            if separated_product_into(short, long, &mut out) {
                return Ok(finish_buf(out, pool));
            }
            let prod = to_biguint(a) * to_biguint(b);
            from_biguint_into(&prod, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Pow => {
            if b.len() > 1 || b.first().is_some_and(|&v| v > u32::MAX as u64) {
                return Err(TooLarge(op));
            }
            if b.is_empty() {
                return Ok(Computed::Small(1));
            }
            if a.is_empty() || (a.len() == 1 && a[0] == 1) {
                return Ok(Computed::Small(a.first().copied().unwrap_or(0)));
            }
            if a.len() == 1 && a[0].is_power_of_two() {
                if b.len() > 1 {
                    return Err(TooLarge(op));
                }
                let shift_per = u64::from(a[0].trailing_zeros());
                let total = b[0]
                    .checked_mul(shift_per)
                    .filter(|&s| s < MAX_BITS)
                    .ok_or(TooLarge(op))?;
                let mut out = take_buf(pool, (total / 64) as usize + 1);
                pow2_into(total, &mut out);
                return Ok(finish_buf(out, pool));
            }
            let a_big = to_biguint(a);
            let b_big = to_biguint(b);
            match arithmetic::compute(op, &a_big, &b_big)? {
                arithmetic::NatResult::Nat(v) => {
                    let mut out = take_buf(pool, v.bits().div_ceil(64) as usize);
                    from_biguint_into(&v, &mut out);
                    Ok(finish_buf(out, pool))
                }
                arithmetic::NatResult::Bool(v) => Ok(Computed::Bool(v)),
            }
        }
        NatOp::Div => {
            if b.is_empty() {
                return Ok(Computed::Small(0));
            }
            if b.len() == 1 && b[0].is_power_of_two() {
                let shift = u64::from(b[0].trailing_zeros());
                let out_len = a.len().saturating_sub((shift / 64) as usize);
                let mut out = take_buf(pool, out_len);
                shr_slice(a, shift, &mut out);
                return Ok(finish_buf(out, pool));
            }
            let a_big = to_biguint(a);
            let b_big = to_biguint(b);
            let q = a_big / b_big;
            let mut out = take_buf(pool, q.bits().div_ceil(64) as usize);
            from_biguint_into(&q, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Mod => {
            if b.is_empty() {
                let mut out = take_buf(pool, a.len());
                out.extend_from_slice(a);
                return Ok(finish_buf(out, pool));
            }
            if b.len() == 1 && b[0].is_power_of_two() {
                return Ok(Computed::Small(
                    a.first().copied().unwrap_or(0) & (b[0] - 1),
                ));
            }
            let a_big = to_biguint(a);
            let b_big = to_biguint(b);
            let r = a_big % b_big;
            if let Some(small) = r.to_u64() {
                return Ok(Computed::Small(small));
            }
            let mut out = take_buf(pool, r.bits().div_ceil(64) as usize);
            from_biguint_into(&r, &mut out);
            Ok(finish_buf(out, pool))
        }
        NatOp::Gcd => {
            let a_big = to_biguint(a);
            let b_big = to_biguint(b);
            match arithmetic::compute(op, &a_big, &b_big)? {
                arithmetic::NatResult::Nat(v) => {
                    if let Some(small) = v.to_u64() {
                        return Ok(Computed::Small(small));
                    }
                    let mut out = take_buf(pool, v.bits().div_ceil(64) as usize);
                    from_biguint_into(&v, &mut out);
                    Ok(finish_buf(out, pool))
                }
                arithmetic::NatResult::Bool(_) => unreachable!(),
            }
        }
    }
}
