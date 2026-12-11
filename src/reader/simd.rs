//! SIMD (AVX2 / SSE2) and SWAR byte scanners for NDJSON structural scanning.

// Keep the fallback parser choice behind a single entry point.
pub(super) fn parse(bytes: &[u8]) -> serde_json::Result<super::schema::Declaration> {
    serde_json::from_slice(bytes)
}

#[inline]
fn find_newline_scalar(bytes: &[u8]) -> Option<usize> {
    bytes.iter().position(|&b| b == b'\n')
}

#[inline]
fn find_json_string_end_scalar(bytes: &[u8]) -> Option<usize> {
    bytes.iter().position(|&b| b == b'"' || b == b'\\' || b < 0x20)
}

#[inline]
fn find_newline_swar(bytes: &[u8]) -> Option<usize> {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    const NL: u64 = 0x0A0A_0A0A_0A0A_0A0A;
    let mut i = 0;
    let len = bytes.len();
    while i + 8 <= len {
        let w = u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
        let x = w ^ NL;
        let m = x.wrapping_sub(LO) & !x & HI;
        if m != 0 {
            return Some(i + (m.trailing_zeros() >> 3) as usize);
        }
        i += 8;
    }
    find_newline_scalar(&bytes[i..]).map(|off| i + off)
}

#[inline]
fn find_json_string_end_swar(bytes: &[u8]) -> Option<usize> {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    const QUOTE: u64 = 0x2222_2222_2222_2222;
    const BSLASH: u64 = 0x5C5C_5C5C_5C5C_5C5C;
    const CTRL: u64 = 0x2020_2020_2020_2020;
    let mut i = 0;
    let len = bytes.len();
    while i + 8 <= len {
        let w = u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
        let xq = w ^ QUOTE;
        let mq = xq.wrapping_sub(LO) & !xq & HI;
        let xb = w ^ BSLASH;
        let mb = xb.wrapping_sub(LO) & !xb & HI;
        let mc = w.wrapping_sub(CTRL) & !w & HI;
        let m = mq | mb | mc;
        if m != 0 {
            return Some(i + (m.trailing_zeros() >> 3) as usize);
        }
        i += 8;
    }
    find_json_string_end_scalar(&bytes[i..]).map(|off| i + off)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn find_newline_avx2(bytes: &[u8]) -> Option<usize> {
    use std::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let mut i = 0usize;
    let nl = _mm256_set1_epi8(b'\n' as i8);
    while i + 32 <= len {
        let v = unsafe { _mm256_loadu_si256(ptr.add(i) as *const __m256i) };
        let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v, nl)) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 32;
    }
    if i + 16 <= len {
        let nl16 = _mm_set1_epi8(b'\n' as i8);
        let v = unsafe { _mm_loadu_si128(ptr.add(i) as *const __m128i) };
        let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(v, nl16)) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 16;
    }
    find_newline_swar(&bytes[i..]).map(|off| i + off)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn find_newline_sse2(bytes: &[u8]) -> Option<usize> {
    use std::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let mut i = 0usize;
    let nl = _mm_set1_epi8(b'\n' as i8);
    while i + 16 <= len {
        let v = unsafe { _mm_loadu_si128(ptr.add(i) as *const __m128i) };
        let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(v, nl)) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 16;
    }
    find_newline_swar(&bytes[i..]).map(|off| i + off)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn find_json_string_end_avx2(bytes: &[u8]) -> Option<usize> {
    use std::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let mut i = 0usize;
    let quote = _mm256_set1_epi8(b'"' as i8);
    let bslash = _mm256_set1_epi8(b'\\' as i8);
    let ctrl_max = _mm256_set1_epi8(0x1f);
    while i + 32 <= len {
        let v = unsafe { _mm256_loadu_si256(ptr.add(i) as *const __m256i) };
        let eq_q = _mm256_cmpeq_epi8(v, quote);
        let eq_b = _mm256_cmpeq_epi8(v, bslash);
        let le_ctrl = _mm256_cmpeq_epi8(_mm256_max_epu8(v, ctrl_max), ctrl_max);
        let any = _mm256_or_si256(_mm256_or_si256(eq_q, eq_b), le_ctrl);
        let mask = _mm256_movemask_epi8(any) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 32;
    }
    if i + 16 <= len {
        let quote16 = _mm_set1_epi8(b'"' as i8);
        let bslash16 = _mm_set1_epi8(b'\\' as i8);
        let ctrl16 = _mm_set1_epi8(0x1f);
        let v = unsafe { _mm_loadu_si128(ptr.add(i) as *const __m128i) };
        let eq_q = _mm_cmpeq_epi8(v, quote16);
        let eq_b = _mm_cmpeq_epi8(v, bslash16);
        let le_ctrl = _mm_cmpeq_epi8(_mm_max_epu8(v, ctrl16), ctrl16);
        let any = _mm_or_si128(_mm_or_si128(eq_q, eq_b), le_ctrl);
        let mask = _mm_movemask_epi8(any) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 16;
    }
    find_json_string_end_swar(&bytes[i..]).map(|off| i + off)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn find_json_string_end_sse2(bytes: &[u8]) -> Option<usize> {
    use std::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    let mut i = 0usize;
    let quote = _mm_set1_epi8(b'"' as i8);
    let bslash = _mm_set1_epi8(b'\\' as i8);
    let ctrl_max = _mm_set1_epi8(0x1f);
    while i + 16 <= len {
        let v = unsafe { _mm_loadu_si128(ptr.add(i) as *const __m128i) };
        let eq_q = _mm_cmpeq_epi8(v, quote);
        let eq_b = _mm_cmpeq_epi8(v, bslash);
        let le_ctrl = _mm_cmpeq_epi8(_mm_max_epu8(v, ctrl_max), ctrl_max);
        let any = _mm_or_si128(_mm_or_si128(eq_q, eq_b), le_ctrl);
        let mask = _mm_movemask_epi8(any) as u32;
        if mask != 0 {
            return Some(i + mask.trailing_zeros() as usize);
        }
        i += 16;
    }
    find_json_string_end_swar(&bytes[i..]).map(|off| i + off)
}

/// Find the index of the first `b'\n'` byte in `bytes`.
#[inline]
pub(crate) fn find_newline(bytes: &[u8]) -> Option<usize> {
    if bytes.len() < 16 {
        return find_newline_swar(bytes);
    }
    #[cfg(target_arch = "x86_64")]
    {
        if bytes.len() >= 32 && std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { find_newline_avx2(bytes) };
        }
        return unsafe { find_newline_sse2(bytes) };
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        find_newline_swar(bytes)
    }
}

/// Find the index of the first JSON string terminator or special byte
/// (`b'"'`, `b'\\'`, or `< 0x20`).
#[inline]
pub(crate) fn find_json_string_end(bytes: &[u8]) -> Option<usize> {
    if bytes.len() < 16 {
        return find_json_string_end_swar(bytes);
    }
    #[cfg(target_arch = "x86_64")]
    {
        if bytes.len() >= 32 && std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { find_json_string_end_avx2(bytes) };
        }
        return unsafe { find_json_string_end_sse2(bytes) };
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        find_json_string_end_swar(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simd_matches_scalar_all_256_bytes_and_alignments() {
        // Test every byte value 0..=255 at every offset 0..=64 and every length 0..=96.
        let mut buf = vec![b'a'; 128];
        for b in 0u8..=255 {
            for pos in 0..65 {
                buf[pos] = b;
                for start in 0..=pos.min(31) {
                    for end in (pos..=96).step_by(7).chain(std::iter::once(pos + 1)) {
                        let slice = &buf[start..end.min(buf.len())];
                        assert_eq!(
                            find_newline(slice),
                            find_newline_scalar(slice),
                            "newline mismatch b={b:#x} pos={pos} start={start} end={end}"
                        );
                        assert_eq!(
                            find_newline_swar(slice),
                            find_newline_scalar(slice),
                            "swar newline mismatch b={b:#x} pos={pos}"
                        );
                        assert_eq!(
                            find_json_string_end(slice),
                            find_json_string_end_scalar(slice),
                            "str_end mismatch b={b:#x} pos={pos} start={start} end={end}"
                        );
                        assert_eq!(
                            find_json_string_end_swar(slice),
                            find_json_string_end_scalar(slice),
                            "swar str_end mismatch b={b:#x} pos={pos}"
                        );
                    }
                }
                buf[pos] = b'a';
            }
        }
        // Also test empty / no-match buffers of all lengths 0..=96.
        for len in 0..=96 {
            let slice = &buf[..len];
            assert_eq!(find_newline(slice), None);
            assert_eq!(find_json_string_end(slice), None);
        }
    }
}
