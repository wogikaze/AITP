//! A fast path for the name, level and expression records that make up
//! almost all of an export: a small JSON scanner that does not allocate.
//! Anything it does not recognize exactly (escapes, unexpected shapes,
//! duplicate or extra keys, numbers out of range) is left to the general
//! `serde_json` path, which decides it.

/// A JSON value inside a record line.
#[derive(Clone, Copy)]
pub(super) enum Json<'a> {
    Number(u64),
    /// A string without escapes.
    Str(&'a str),
    /// The text of an array or object, brackets included.
    Array(&'a [u8]),
    Object(&'a [u8]),
    Bool,
}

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
        let len = self.bytes[start..]
            .iter()
            .position(|&b| b == b'"' || b == b'\\' || b < 0x20)?;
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
        let start = self.at;
        let mut value: u64 = 0;
        while let Some(digit @ b'0'..=b'9') = self.peek() {
            value = value.checked_mul(10)?.checked_add(u64::from(digit - b'0'))?;
            self.at += 1;
        }
        let len = self.at - start;
        // No leading zeros, as JSON requires; no fractions or exponents.
        if len == 0 || (len > 1 && self.bytes[start] == b'0') {
            return None;
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return None;
        }
        Some(value)
    }

    /// Parse a JSON array of unsigned integers directly into `out`.
    #[inline]
    pub(super) fn number_array(&mut self, out: &mut Vec<u64>) -> Option<()> {
        out.clear();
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

    /// Skip a balanced array or object without escapes in its strings.
    fn nested(&mut self) -> Option<&'a [u8]> {
        let start = self.at;
        let mut depth = 0usize;
        let mut in_string = false;
        while let Some(byte) = self.peek() {
            self.at += 1;
            if in_string {
                match byte {
                    b'"' => in_string = false,
                    b'\\' => return None,
                    _ => {}
                }
                continue;
            }
            match byte {
                b'"' => in_string = true,
                b'[' | b'{' => depth += 1,
                b']' | b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(&self.bytes[start..self.at]);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn value(&mut self) -> Option<Json<'a>> {
        match self.peek()? {
            b'"' => self.string().map(Json::Str),
            b'0'..=b'9' => self.number().map(Json::Number),
            b'[' => self.nested().map(Json::Array),
            b'{' => self.nested().map(Json::Object),
            b't' if self.bytes[self.at..].starts_with(b"true") => {
                self.at += 4;
                Some(Json::Bool)
            }
            b'f' if self.bytes[self.at..].starts_with(b"false") => {
                self.at += 5;
                Some(Json::Bool)
            }
            _ => None,
        }
    }

    /// The members of an object (the whole remaining input), at most `N`;
    /// `None` if there are more, or on duplicate keys or anything unusual.
    /// No whitespace is accepted, as lean4export writes none.
    pub(super) fn object<const N: usize>(&mut self) -> Option<Members<'a, N>> {
        let mut members = Members {
            keys: [""; N],
            values: [Json::Bool; N],
            len: 0,
        };
        self.eat(b'{')?;
        if self.eat(b'}').is_none() {
            loop {
                let key = self.string()?;
                self.eat(b':')?;
                let value = self.value()?;
                if members.len == N || members.keys[..members.len].contains(&key) {
                    return None;
                }
                members.keys[members.len] = key;
                members.values[members.len] = value;
                members.len += 1;
                if self.eat(b',').is_none() {
                    break;
                }
            }
            self.eat(b'}')?;
        }
        (self.at == self.bytes.len()).then_some(members)
    }
}

pub(super) struct Members<'a, const N: usize> {
    keys: [&'a str; N],
    values: [Json<'a>; N],
    len: usize,
}

impl<'a, const N: usize> Members<'a, N> {
    pub(super) fn get(&self, key: &str) -> Option<Json<'a>> {
        (0..self.len)
            .find(|&i| self.keys[i] == key)
            .map(|i| self.values[i])
    }

    /// The single member other than `except`.
    pub(super) fn other(&self, except: &str) -> Option<(&'a str, Json<'a>)> {
        if self.len != 2 {
            return None;
        }
        let i = usize::from(self.keys[0] == except);
        (self.keys[1 - i] == except && self.keys[i] != except)
            .then(|| (self.keys[i], self.values[i]))
    }

    pub(super) fn number(&self, key: &str) -> Option<u64> {
        match self.get(key)? {
            Json::Number(n) => Some(n),
            _ => None,
        }
    }
}

impl<'a> Json<'a> {
    pub(super) fn object<const N: usize>(self) -> Option<Members<'a, N>> {
        match self {
            Json::Object(text) => Scanner::new(text).object(),
            _ => None,
        }
    }

    pub(super) fn number(self) -> Option<u64> {
        match self {
            Json::Number(n) => Some(n),
            _ => None,
        }
    }

    /// The numbers of an array of numbers, into `out`.
    pub(super) fn numbers(self, out: &mut Vec<u64>) -> Option<()> {
        let Json::Array(text) = self else {
            return None;
        };
        out.clear();
        let mut scanner = Scanner::new(text);
        scanner.eat(b'[')?;
        if scanner.eat(b']').is_none() {
            loop {
                out.push(scanner.number()?);
                if scanner.eat(b',').is_none() {
                    break;
                }
            }
            scanner.eat(b']')?;
        }
        (scanner.at == text.len()).then_some(())
    }
}
