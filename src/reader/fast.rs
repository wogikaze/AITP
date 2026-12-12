//! A fast path for the name, level and expression records that make up
//! almost all of an export: a small JSON scanner that does not allocate.
//! Anything it does not recognize exactly (escapes, unexpected shapes,
//! duplicate or extra keys, numbers out of range) is left to the general
//! `serde_json` path, which decides it.

pub(super) struct Scanner<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Scanner<'a> {
    #[inline]
    pub(super) fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    #[inline]
    pub(super) fn at_end(&self) -> bool {
        self.at == self.bytes.len()
    }

    #[inline]
    pub(super) fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    #[inline]
    pub(super) fn eat(&mut self, byte: u8) -> Option<()> {
        (self.peek()? == byte).then(|| self.at += 1)
    }

    #[inline]
    pub(super) fn bool_val(&mut self) -> Option<bool> {
        match self.peek()? {
            b't' if self.bytes[self.at..].starts_with(b"true") => {
                self.at += 4;
                Some(true)
            }
            b'f' if self.bytes[self.at..].starts_with(b"false") => {
                self.at += 5;
                Some(false)
            }
            _ => None,
        }
    }

    /// Scan a JSON string without escapes as raw bytes (avoids UTF-8 validation
    /// for known ASCII keys and skipped fields).
    #[inline]
    pub(super) fn string_bytes(&mut self) -> Option<&'a [u8]> {
        self.eat(b'"')?;
        let start = self.at;
        let len = super::simd::find_json_string_end(&self.bytes[start..])?;
        if self.bytes[start + len] != b'"' {
            return None;
        }
        self.at = start + len + 1;
        Some(&self.bytes[start..start + len])
    }

    #[inline]
    pub(super) fn string(&mut self) -> Option<&'a str> {
        std::str::from_utf8(self.string_bytes()?).ok()
    }

    #[inline]
    pub(super) fn number(&mut self) -> Option<u64> {
        let bytes = self.bytes;
        let len = bytes.len();
        let start = self.at;
        if start >= len {
            return None;
        }
        let first = bytes[start];
        if !first.is_ascii_digit() {
            return None;
        }
        let mut value = u64::from(first - b'0');
        let mut at = start + 1;
        if first == b'0' {
            if at < len && matches!(bytes[at], b'0'..=b'9' | b'.' | b'e' | b'E') {
                return None;
            }
            self.at = at;
            return Some(0);
        }
        // Fast unchecked loop for up to 18 more digits (19 digits max fits in u64).
        let fast_end = (start + 19).min(len);
        while at < fast_end {
            let b = bytes[at];
            if !b.is_ascii_digit() {
                if matches!(b, b'.' | b'e' | b'E') {
                    return None;
                }
                self.at = at;
                return Some(value);
            }
            value = value * 10 + u64::from(b - b'0');
            at += 1;
        }
        while at < len {
            let b = bytes[at];
            if !b.is_ascii_digit() {
                if matches!(b, b'.' | b'e' | b'E') {
                    return None;
                }
                break;
            }
            value = value.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
            at += 1;
        }
        self.at = at;
        Some(value)
    }

    /// Parse a JSON array of unsigned integers, appending them to `out`.
    #[inline]
    pub(super) fn number_array_append(&mut self, out: &mut Vec<u64>) -> Option<()> {
        self.eat(b'[')?;
        if self.eat(b']').is_some() {
            return Some(());
        }
        loop {
            out.push(self.number()?);
            if self.eat(b',').is_none() {
                break;
            }
        }
        self.eat(b']')
    }

    /// Skip a JSON array of unsigned integers without allocating or storing them.
    #[inline]
    pub(super) fn skip_number_array(&mut self) -> Option<()> {
        self.eat(b'[')?;
        if self.eat(b']').is_some() {
            return Some(());
        }
        loop {
            self.number()?;
            if self.eat(b',').is_none() {
                break;
            }
        }
        self.eat(b']')
    }
}
