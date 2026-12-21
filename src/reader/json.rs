//! A JSON value for export records that the line scanners do not decode
//! (inductive blocks mostly), with the accessors of `serde_json::Value`.
//!
//! `serde_json::Value` allocates a `BTreeMap` node and a `String` per key:
//! on small exports that was a fifth of all instructions. This one keeps an
//! object as a vector of pairs with the keys of the export format borrowed
//! from a table.
//!
//! [`from_slice`] decodes plain records itself: objects without duplicate
//! keys, arrays, unescaped ASCII strings, unsigned 64-bit integers, `true`,
//! `false` and `null`. Any other input goes through `serde_json`, which
//! decides whether it is JSON at all and what it means, so both paths give
//! the value `serde_json` would.

use std::borrow::Cow;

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

/// An object key: borrowed when the export format names it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Key(Cow<'static, str>);

impl Key {
    #[inline]
    pub(crate) fn as_str(&self) -> &str {
        &self.0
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
        f.write_str(&self.0)
    }
}

#[derive(Clone, Debug, PartialEq, Default)]
pub(crate) struct Map(Vec<(Key, Value)>);

impl Map {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        self.0.iter().find(|(k, _)| k.as_str() == key).map(|(_, v)| v)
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
    #[inline]
    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        self.as_object()?.get(key)
    }
}

/// As for `serde_json::Value`: `Null` for a missing key or a non-object.
impl std::ops::Index<&str> for Value {
    type Output = Value;

    #[inline]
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

impl From<serde_json::Value> for Value {
    fn from(value: serde_json::Value) -> Self {
        match value {
            serde_json::Value::Null => Value::Null,
            serde_json::Value::Bool(b) => Value::Bool(b),
            serde_json::Value::Number(n) => n.as_u64().map_or(Value::OtherNumber, Value::Number),
            serde_json::Value::String(s) => Value::String(s),
            serde_json::Value::Array(items) => {
                Value::Array(items.into_iter().map(Value::from).collect())
            }
            serde_json::Value::Object(map) => Value::Object(Map(map
                .into_iter()
                .map(|(k, v)| (Key(key(k.as_bytes()).unwrap_or(Cow::Owned(k))), Value::from(v)))
                .collect())),
        }
    }
}

/// The keys of lean4export records, to borrow instead of allocating.
#[inline]
fn key(bytes: &[u8]) -> Option<Cow<'static, str>> {
    Some(Cow::Borrowed(match bytes {
        b"all" => "all",
        b"axiom" => "axiom",
        b"cidx" => "cidx",
        b"ctor" => "ctor",
        b"ctors" => "ctors",
        b"def" => "def",
        b"hasEta" => "hasEta",
        b"hasLargeElim" => "hasLargeElim",
        b"hasProjections" => "hasProjections",
        b"hints" => "hints",
        b"ie" => "ie",
        b"il" => "il",
        b"in" => "in",
        b"induct" => "induct",
        b"inductive" => "inductive",
        b"isImpredicative" => "isImpredicative",
        b"isK" => "isK",
        b"isRec" => "isRec",
        b"isReflexive" => "isReflexive",
        b"isUnsafe" => "isUnsafe",
        b"k" => "k",
        b"kind" => "kind",
        b"levelParams" => "levelParams",
        b"name" => "name",
        b"nfields" => "nfields",
        b"numFields" => "numFields",
        b"numIndices" => "numIndices",
        b"numMinors" => "numMinors",
        b"numMotives" => "numMotives",
        b"numNested" => "numNested",
        b"numParams" => "numParams",
        b"opaque" => "opaque",
        b"quot" => "quot",
        b"recs" => "recs",
        b"rhs" => "rhs",
        b"rules" => "rules",
        b"safety" => "safety",
        b"thm" => "thm",
        b"type" => "type",
        b"types" => "types",
        b"value" => "value",
        _ => return None,
    }))
}

struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    #[inline]
    fn space(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.bytes.get(self.at) {
            self.at += 1;
        }
    }

    #[inline]
    fn eat(&mut self, byte: u8) -> Option<()> {
        (self.bytes.get(self.at) == Some(&byte)).then(|| self.at += 1)
    }

    /// The bytes of a string without escapes, control or non-ASCII bytes.
    fn string(&mut self) -> Option<&[u8]> {
        self.eat(b'"')?;
        let start = self.at;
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
                let mut members: Vec<(Key, Value)> = Vec::new();
                self.space();
                if self.eat(b'}').is_some() {
                    return Some(Value::Object(Map(members)));
                }
                loop {
                    self.space();
                    let name = self.string()?;
                    if members.iter().any(|(k, _)| k.as_str().as_bytes() == name) {
                        return None;
                    }
                    let name = match key(name) {
                        Some(k) => k,
                        // ASCII, by `string`.
                        None => Cow::Owned(std::str::from_utf8(name).ok()?.to_owned()),
                    };
                    self.space();
                    self.eat(b':')?;
                    self.space();
                    let value = self.value(depth - 1)?;
                    members.push((Key(name), value));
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
                let mut items = Vec::new();
                self.space();
                if self.eat(b']').is_some() {
                    return Some(Value::Array(items));
                }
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

fn plain(bytes: &[u8]) -> Option<Value> {
    let mut parser = Parser { bytes, at: 0 };
    parser.space();
    // Below the recursion limit of `serde_json` (128).
    let value = parser.value(64)?;
    parser.space();
    (parser.at == bytes.len()).then_some(value)
}

/// The value of one JSON text, as `serde_json::from_slice` reads it.
pub(crate) fn from_slice(bytes: &[u8]) -> serde_json::Result<Value> {
    match plain(bytes) {
        Some(value) => Ok(value),
        None => serde_json::from_slice::<serde_json::Value>(bytes).map(Value::from),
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

    /// Both decoders agree, and the plain one takes what it should.
    #[test]
    fn agrees_with_serde_json() {
        let plain_texts: &[&str] = &[
            r#"{"inductive":{"types":[{"name":3,"levelParams":[],"isUnsafe":false,"numNested":0}],"ctors":[],"recs":[{"k":true,"rules":[{"ctor":1,"nfields":0,"rhs":7}]}]}}"#,
            r#" { "a" : [ 1 , 2 , { } , [ ] , null , true , false , "x y" ] , "ie" : 18446744073709551615 } "#,
            "0",
            r#""""#,
        ];
        for text in plain_texts {
            let ours = plain(text.as_bytes()).expect(text);
            let theirs: serde_json::Value = serde_json::from_str(text).expect(text);
            assert_eq!(sorted(ours), Value::from(theirs), "{text}");
        }
        let other_texts: &[&str] = &[
            r#"{"a":1,"a":2}"#,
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
            let theirs = serde_json::from_str::<serde_json::Value>(text).ok().map(Value::from);
            assert_eq!(from_slice(text.as_bytes()).ok(), theirs, "{text}");
        }
        let dup = from_slice(br#"{"a":1,"a":2}"#).unwrap();
        assert_eq!(dup["a"].as_u64(), Some(2));
        assert_eq!(dup.as_object().unwrap().len(), 1);
        assert!(from_slice(br#"{"a":-1}"#).unwrap()["a"].as_u64().is_none());
        assert!(from_slice(b"{}").unwrap()["missing"]["deeper"].as_u64().is_none());
    }
}
