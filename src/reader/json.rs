//! A JSON value for export records that the line scanners do not decode
//! (inductive blocks mostly), with the accessors of `serde_json::Value`.
//!
//! `serde_json::Value` allocates a `BTreeMap` node and a `String` per key:
//! on small exports that was a fifth of all instructions. This one keeps an
//! object as a vector of pairs with the keys of the export format numbered.
//!
//! [`from_slice`] decodes plain records itself: objects without duplicate
//! keys, arrays, unescaped ASCII strings, unsigned 64-bit integers, `true`,
//! `false` and `null`. Any other input goes through `serde_json`, which
//! decides whether it is JSON at all and what it means, so both paths give
//! the value `serde_json` would, except that an object with a key twice is an
//! error, as it is for Lean: readers differ in which of the two they take.

use serde::de::{Deserialize, Deserializer, Error as _, MapAccess, SeqAccess, Visitor};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Value {
    Null,
    Bool(bool),
    /// An unsigned integer below 2^64.
    Number(u64),
    /// Any other number: `as_u64` is `None`, as for `serde_json`.
    OtherNumber,
    String(String),
    Array(Vec<Value>),
    Object(Map),
}

static NULL: Value = Value::Null;

/// An object key: its place in [`KEYS`] when the export format names it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Key {
    Known(u8),
    Other(Box<str>),
}

impl Key {
    pub(crate) fn as_str(&self) -> &str {
        match self {
            Key::Known(at) => KEYS[*at as usize],
            Key::Other(name) => name,
        }
    }
}

impl From<String> for Key {
    fn from(name: String) -> Self {
        known(name.as_bytes()).map_or_else(|| Key::Other(name.into_boxed_str()), Key::Known)
    }
}

impl PartialEq<str> for Key {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub(crate) struct Map(Vec<(Key, Value)>);

impl Map {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Inlined for the number of a constant `key` to be a constant too.
    #[inline(always)]
    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        match known(key.as_bytes()) {
            Some(at) => self.get_known(at),
            None => self.0.iter().find(|(k, _)| k.as_str() == key).map(|(_, v)| v),
        }
    }

    #[inline(never)]
    fn get_known(&self, at: u8) -> Option<&Value> {
        self.0.iter().find(|(k, _)| matches!(k, Key::Known(k) if *k == at)).map(|(_, v)| v)
    }

    #[inline]
    pub(crate) fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Key, &Value)> {
        self.0.iter().map(|(k, v)| (k, v))
    }
}

impl Value {
    #[inline]
    pub(crate) fn as_object(&self) -> Option<&Map> {
        match self {
            Value::Object(map) => Some(map),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn as_array(&self) -> Option<&Vec<Value>> {
        match self {
            Value::Array(items) => Some(items),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn as_u64(&self) -> Option<u64> {
        match self {
            Value::Number(n) => Some(*n),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            Value::String(s) => Some(s),
            _ => None,
        }
    }

    /// The member `key` of an object.
    #[inline(always)]
    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        self.as_object()?.get(key)
    }
}

/// As for `serde_json::Value`: `Null` for a missing key or a non-object.
impl std::ops::Index<&str> for Value {
    type Output = Value;

    #[inline(always)]
    fn index(&self, key: &str) -> &Value {
        self.get(key).unwrap_or(&NULL)
    }
}

/// As for `serde_json::Value`: `Null` past the end or for a non-array.
impl std::ops::Index<usize> for Value {
    type Output = Value;

    #[inline]
    fn index(&self, at: usize) -> &Value {
        self.as_array().and_then(|items| items.get(at)).unwrap_or(&NULL)
    }
}

impl<'de> Deserialize<'de> for Value {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct AnyValue;

        impl<'de> Visitor<'de> for AnyValue {
            type Value = Value;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a JSON value")
            }

            fn visit_unit<E>(self) -> Result<Value, E> {
                Ok(Value::Null)
            }

            fn visit_bool<E>(self, b: bool) -> Result<Value, E> {
                Ok(Value::Bool(b))
            }

            fn visit_u64<E>(self, n: u64) -> Result<Value, E> {
                Ok(Value::Number(n))
            }

            fn visit_i64<E>(self, _: i64) -> Result<Value, E> {
                Ok(Value::OtherNumber)
            }

            fn visit_f64<E>(self, _: f64) -> Result<Value, E> {
                Ok(Value::OtherNumber)
            }

            fn visit_str<E>(self, s: &str) -> Result<Value, E> {
                Ok(Value::String(s.to_owned()))
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
                let mut items = Vec::new();
                while let Some(item) = seq.next_element()? {
                    items.push(item);
                }
                Ok(Value::Array(items))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
                let mut members = Vec::new();
                let mut seen = crate::hash::HashSet::default();
                while let Some(name) = map.next_key::<String>()? {
                    if !seen.insert(name.clone()) {
                        return Err(A::Error::custom(format_args!("duplicate key `{name}`")));
                    }
                    members.push((Key::from(name), map.next_value()?));
                }
                Ok(Value::Object(Map(members)))
            }
        }

        deserializer.deserialize_any(AnyValue)
    }
}

/// The keys of lean4export records.
const KEYS: [&str; 41] = [
    "all",
    "axiom",
    "cidx",
    "ctor",
    "ctors",
    "def",
    "hasEta",
    "hasLargeElim",
    "hasProjections",
    "hints",
    "ie",
    "il",
    "in",
    "induct",
    "inductive",
    "isImpredicative",
    "isK",
    "isRec",
    "isReflexive",
    "isUnsafe",
    "k",
    "kind",
    "levelParams",
    "name",
    "nfields",
    "numFields",
    "numIndices",
    "numMinors",
    "numMotives",
    "numNested",
    "numParams",
    "opaque",
    "quot",
    "recs",
    "rhs",
    "rules",
    "safety",
    "thm",
    "type",
    "types",
    "value",
];

/// The place of a key in [`KEYS`].
#[inline(always)]
fn known(name: &[u8]) -> Option<u8> {
    Some(match name {
        b"all" => 0,
        b"axiom" => 1,
        b"cidx" => 2,
        b"ctor" => 3,
        b"ctors" => 4,
        b"def" => 5,
        b"hasEta" => 6,
        b"hasLargeElim" => 7,
        b"hasProjections" => 8,
        b"hints" => 9,
        b"ie" => 10,
        b"il" => 11,
        b"in" => 12,
        b"induct" => 13,
        b"inductive" => 14,
        b"isImpredicative" => 15,
        b"isK" => 16,
        b"isRec" => 17,
        b"isReflexive" => 18,
        b"isUnsafe" => 19,
        b"k" => 20,
        b"kind" => 21,
        b"levelParams" => 22,
        b"name" => 23,
        b"nfields" => 24,
        b"numFields" => 25,
        b"numIndices" => 26,
        b"numMinors" => 27,
        b"numMotives" => 28,
        b"numNested" => 29,
        b"numParams" => 30,
        b"opaque" => 31,
        b"quot" => 32,
        b"recs" => 33,
        b"rhs" => 34,
        b"rules" => 35,
        b"safety" => 36,
        b"thm" => 37,
        b"type" => 38,
        b"types" => 39,
        b"value" => 40,
        _ => return None,
    })
}

struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    #[inline(always)]
    fn space(&mut self) {
        if self.bytes.get(self.at).is_some_and(|&b| b > b' ') {
            return;
        }
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.bytes.get(self.at) {
            self.at += 1;
        }
    }

    #[inline(always)]
    fn eat(&mut self, byte: u8) -> Option<()> {
        (self.bytes.get(self.at) == Some(&byte)).then(|| self.at += 1)
    }

    /// The bytes of a string without escapes, control or non-ASCII bytes.
    #[inline]
    fn string(&mut self) -> Option<&[u8]> {
        self.eat(b'"')?;
        let start = self.at;
        #[cfg(target_arch = "x86_64")]
        if let Some(chunk) = self.bytes.get(start..start + 16) {
            use std::arch::x86_64::*;
            // SAFETY: SSE2 is part of x86-64, and `chunk` holds 16 bytes.
            let (quote, special) = unsafe {
                let v = _mm_loadu_si128(chunk.as_ptr().cast());
                let is = |byte: u8| _mm_cmpeq_epi8(v, _mm_set1_epi8(byte as i8));
                // Bytes from 0x80 are negative, so below 0x20 as well.
                let low = _mm_cmplt_epi8(v, _mm_set1_epi8(0x20));
                (
                    _mm_movemask_epi8(is(b'"')) as u32,
                    _mm_movemask_epi8(_mm_or_si128(low, is(b'\\'))) as u32,
                )
            };
            // The first quote, with nothing special before it.
            if quote != 0 && (special & (quote ^ (quote - 1))) == 0 {
                let len = quote.trailing_zeros() as usize;
                self.at = start + len + 1;
                return Some(&chunk[..len]);
            }
        }
        loop {
            match *self.bytes.get(self.at)? {
                b'"' => break,
                b'\\' | 0..=0x1f | 0x80.. => return None,
                _ => self.at += 1,
            }
        }
        self.at += 1;
        Some(&self.bytes[start..self.at - 1])
    }

    fn value(&mut self, depth: u32) -> Option<Value> {
        match *self.bytes.get(self.at)? {
            b'{' => {
                if depth == 0 {
                    return None;
                }
                self.at += 1;
                self.space();
                if self.eat(b'}').is_some() {
                    return Some(Value::Object(Map(Vec::new())));
                }
                // An inductive block has one member, that three, its types,
                // constructors and recursors 9 to 16, and the rules three.
                let mut members: Vec<(Key, Value)> = Vec::with_capacity(match DEPTH - depth {
                    0 => 1,
                    1 | 5.. => 3,
                    _ => 16,
                });
                let mut seen = 0u64;
                loop {
                    self.space();
                    let name = self.string()?;
                    let name = match known(name) {
                        Some(at) => {
                            if seen & (1 << at) != 0 {
                                return None;
                            }
                            seen |= 1 << at;
                            Key::Known(at)
                        }
                        None => {
                            // ASCII, by `string`.
                            let name = std::str::from_utf8(name).ok()?;
                            if members.iter().any(|(k, _)| k.as_str() == name) {
                                return None;
                            }
                            Key::Other(name.into())
                        }
                    };
                    self.space();
                    self.eat(b':')?;
                    self.space();
                    let value = self.value(depth - 1)?;
                    members.push((name, value));
                    self.space();
                    if self.eat(b',').is_none() {
                        self.eat(b'}')?;
                        return Some(Value::Object(Map(members)));
                    }
                }
            }
            b'[' => {
                if depth == 0 {
                    return None;
                }
                self.at += 1;
                self.space();
                if self.eat(b']').is_some() {
                    return Some(Value::Array(Vec::new()));
                }
                let mut items = Vec::with_capacity(2);
                loop {
                    self.space();
                    items.push(self.value(depth - 1)?);
                    self.space();
                    if self.eat(b',').is_none() {
                        self.eat(b']')?;
                        return Some(Value::Array(items));
                    }
                }
            }
            b'"' => {
                let s = self.string()?;
                Some(Value::String(std::str::from_utf8(s).ok()?.to_owned()))
            }
            b't' => self.word(b"true", Value::Bool(true)),
            b'f' => self.word(b"false", Value::Bool(false)),
            b'n' => self.word(b"null", Value::Null),
            b'0'..=b'9' => {
                let start = self.at;
                let mut n = 0u64;
                while let Some(d @ b'0'..=b'9') = self.bytes.get(self.at) {
                    n = n.checked_mul(10)?.checked_add(u64::from(d - b'0'))?;
                    self.at += 1;
                }
                // A leading zero, a fraction or an exponent is for `serde_json`.
                if (self.bytes[start] == b'0' && self.at - start > 1)
                    || matches!(self.bytes.get(self.at), Some(b'.' | b'e' | b'E'))
                {
                    return None;
                }
                Some(Value::Number(n))
            }
            _ => None,
        }
    }

    fn word(&mut self, word: &[u8], value: Value) -> Option<Value> {
        self.bytes[self.at..].starts_with(word).then(|| {
            self.at += word.len();
            value
        })
    }
}

/// Nesting allowed, below the recursion limit of `serde_json` (128).
const DEPTH: u32 = 64;

fn plain(bytes: &[u8]) -> Option<Value> {
    let mut parser = Parser { bytes, at: 0 };
    parser.space();
    let value = parser.value(DEPTH)?;
    parser.space();
    (parser.at == bytes.len()).then_some(value)
}

/// The value of one JSON text, as `serde_json::from_slice` reads it, or an
/// error if an object in it has a key twice.
pub(crate) fn from_slice(bytes: &[u8]) -> serde_json::Result<Value> {
    match plain(bytes) {
        Some(value) => Ok(value),
        None => serde_json::from_slice(bytes),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Members in key order, as `serde_json` keeps them.
    fn sorted(value: Value) -> Value {
        match value {
            Value::Array(items) => Value::Array(items.into_iter().map(sorted).collect()),
            Value::Object(Map(mut members)) => {
                members.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
                Value::Object(Map(members.into_iter().map(|(k, v)| (k, sorted(v))).collect()))
            }
            other => other,
        }
    }

    /// What `serde_json` makes of a text, except for duplicate keys.
    fn theirs(text: &str) -> Option<Value> {
        fn convert(value: serde_json::Value) -> Value {
            match value {
                serde_json::Value::Null => Value::Null,
                serde_json::Value::Bool(b) => Value::Bool(b),
                serde_json::Value::Number(n) => n.as_u64().map_or(Value::OtherNumber, Value::Number),
                serde_json::Value::String(s) => Value::String(s),
                serde_json::Value::Array(items) => {
                    Value::Array(items.into_iter().map(convert).collect())
                }
                serde_json::Value::Object(map) => Value::Object(Map(
                    map.into_iter().map(|(k, v)| (Key::from(k), convert(v))).collect(),
                )),
            }
        }
        serde_json::from_str(text).ok().map(convert)
    }

    #[test]
    fn keys_are_numbered_in_order() {
        assert!(KEYS.len() <= 64);
        for (at, key) in KEYS.iter().enumerate() {
            assert_eq!(known(key.as_bytes()), Some(at as u8), "{key}");
        }
    }

    /// Both decoders agree, and the plain one takes what it should.
    #[test]
    fn agrees_with_serde_json() {
        let plain_texts: &[&str] = &[
            r#"{"inductive":{"types":[{"name":3,"levelParams":[],"isUnsafe":false,"numNested":0}],"ctors":[],"recs":[{"k":true,"rules":[{"ctor":1,"nfields":0,"rhs":7}]}]}}"#,
            r#" { "a" : [ 1 , 2 , { } , [ ] , null , true , false , "x y" ] , "ie" : 18446744073709551615 } "#,
            "0",
            r#""""#,
            r#""fifteen letters""#,
            r#"["exactly sixteen.", "a string longer than sixteen", "x", 7]"#,
            r#"{"unknown":{"name":{"name":1,"other":2}},"name":"known"}"#,
        ];
        for text in plain_texts {
            let ours = plain(text.as_bytes()).expect(text);
            assert_eq!(Some(sorted(ours)), theirs(text), "{text}");
            let general: Value = serde_json::from_str(text).expect(text);
            assert_eq!(Some(sorted(general)), theirs(text), "{text}");
        }
        let other_texts: &[&str] = &[
            r#"{"b":[{"c":-1}],"a":"\n padding to sixteen bytes"}"#,
            "{\"a\":\"x\u{7f}\u{80} padding to sixteen\"}",
            r#"{"a":"\u0041"}"#,
            r#"{"a":"é"}"#,
            r#"{"a":-1}"#,
            r#"{"a":1.5}"#,
            r#"{"a":1e3}"#,
            r#"{"a":18446744073709551616}"#,
            r#"{"a":01}"#,
            r#"{"a":1}x"#,
            r#"{"a":1,}"#,
            r#"{"a" 1}"#,
            "{\"a\":\"\x01\"}",
            "",
            "tru",
        ];
        for text in other_texts {
            assert!(plain(text.as_bytes()).is_none(), "{text}");
            assert_eq!(from_slice(text.as_bytes()).ok().map(sorted), theirs(text), "{text}");
        }
        assert!(from_slice(br#"{"a":-1}"#).unwrap()["a"].as_u64().is_none());
        assert!(from_slice(b"{}").unwrap()["missing"]["deeper"].as_u64().is_none());
    }
    #[test]
    fn duplicate_keys_are_errors() {
        for text in [
            r#"{"a":1,"a":2}"#,
            r#"{"a":1,"a":1}"#,
            r#"{"name":1,"name":2}"#,
            r#"{"a":1,"\u0061":2}"#,
            r#"{"thm":{"name":1,"type":[{"b":0,"b":0}]}}"#,
        ] {
            assert!(theirs(text).is_some(), "{text}");
            let error = from_slice(text.as_bytes()).unwrap_err().to_string();
            assert!(error.contains("duplicate key"), "{text}: {error}");
        }
        assert!(from_slice(br#"[{"a":1},{"a":{"a":2}}]"#).is_ok());
    }
}
