//! Order-preserving JSON for host configuration files and Python-compatible printing.
//!
//! `serde_json::Value` sorts object keys in this crate, so rewriting a host's settings through it
//! would reorder the user's entries. [`Node`] keeps keys in document order and numbers as written.

use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{MapAccess, SeqAccess, Visitor},
    ser::{SerializeMap, SerializeSeq},
};
use serde_json::{Number, Value, value::RawValue};
use std::fmt;

/// The key under which `serde_json` with `arbitrary_precision` hands a number to a visitor.
const PRIVATE_NUMBER: &str = "$serde_json::private::Number";

/// A JSON value whose objects keep their keys in document order.
#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    Null,
    Bool(bool),
    Number(Number),
    String(String),
    Array(Vec<Node>),
    Object(Vec<(String, Node)>),
}

impl Node {
    pub fn parse(text: &[u8]) -> serde_json::Result<Self> {
        let raw: &RawValue = serde_json::from_slice(text)?;
        Self::from_raw(raw)
    }

    fn from_raw(raw: &RawValue) -> serde_json::Result<Self> {
        let text = raw.get().trim();
        match text.as_bytes().first().copied() {
            Some(b'{') => {
                struct RawObject;
                impl<'de> Visitor<'de> for RawObject {
                    type Value = Vec<(String, &'de RawValue)>;
                    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                        f.write_str("a JSON object")
                    }
                    fn visit_map<A: MapAccess<'de>>(
                        self,
                        mut map: A,
                    ) -> Result<Self::Value, A::Error> {
                        let mut pairs = Vec::new();
                        while let Some((k, v)) = map.next_entry::<String, &'de RawValue>()? {
                            pairs.push((k, v));
                        }
                        Ok(pairs)
                    }
                }
                struct Pairs<'a>(Vec<(String, &'a RawValue)>);
                impl<'de: 'a, 'a> Deserialize<'de> for Pairs<'a> {
                    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                        d.deserialize_map(RawObject).map(Self)
                    }
                }
                let Pairs(pairs) = serde_json::from_str::<Pairs<'_>>(text)?;
                let mut out = Vec::with_capacity(pairs.len());
                for (k, v) in pairs {
                    out.push((k, Self::from_raw(v)?));
                }
                Ok(Self::Object(out))
            }
            Some(b'[') => {
                let items: Vec<&RawValue> = serde_json::from_str(text)?;
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(Self::from_raw(item)?);
                }
                Ok(Self::Array(out))
            }
            Some(b'"') => Ok(Self::String(serde_json::from_str(text)?)),
            Some(b't') => Ok(Self::Bool(true)),
            Some(b'f') => Ok(Self::Bool(false)),
            Some(b'n') => Ok(Self::Null),
            Some(_) => Ok(Self::Number(Number::from_string_unchecked(text.to_owned()))),
            None => serde_json::from_str(text),
        }
    }

    pub fn str(text: impl Into<String>) -> Self {
        Self::String(text.into())
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&Node> {
        match self {
            Self::Object(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut Node> {
        match self {
            Self::Object(pairs) => pairs.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    /// Set a key, replacing its first occurrence in place or appending it.
    pub fn set(&mut self, key: &str, value: Node) {
        if let Self::Object(pairs) = self {
            match pairs.iter_mut().find(|(k, _)| k == key) {
                Some((_, v)) => *v = value,
                None => pairs.push((key.to_owned(), value)),
            }
        }
    }

    /// Remove every occurrence of a key.
    pub fn remove(&mut self, key: &str) {
        if let Self::Object(pairs) = self {
            pairs.retain(|(k, _)| k != key);
        }
    }

    /// A sorted-key `serde_json::Value` as a node, with the named keys first at the top level.
    pub fn ordered(value: &Value, first: &[&str]) -> Self {
        let mut node = Self::from(value);
        if let Self::Object(pairs) = &mut node {
            pairs.sort_by_key(|(k, _)| first.iter().position(|f| f == k).unwrap_or(first.len()));
        }
        node
    }

    /// Text as Python `json.dumps(value, indent=2, ensure_ascii=False)` prints it.
    pub fn pretty(&self) -> String {
        serde_json::to_string_pretty(self).expect("a node always serializes")
    }

    /// Text as Python `json.dumps(value, ensure_ascii=...)` prints it with default separators.
    pub fn dumps(&self, ensure_ascii: bool) -> String {
        let mut out = String::new();
        self.write_compact(&mut out, ensure_ascii);
        out
    }

    fn write_compact(&self, out: &mut String, ensure_ascii: bool) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Number(n) => out.push_str(&n.to_string()),
            Self::String(s) => write_str(out, s, ensure_ascii),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    item.write_compact(out, ensure_ascii);
                }
                out.push(']');
            }
            Self::Object(pairs) => {
                out.push('{');
                for (i, (k, v)) in pairs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    write_str(out, k, ensure_ascii);
                    out.push_str(": ");
                    v.write_compact(out, ensure_ascii);
                }
                out.push('}');
            }
        }
    }
}

/// A JSON string literal with Python's escapes.
fn write_str(out: &mut String, text: &str, ensure_ascii: bool) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if !ensure_ascii || (' '..='~').contains(&c) => out.push(c),
            c => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

impl From<&Value> for Node {
    fn from(value: &Value) -> Self {
        match value {
            Value::Null => Self::Null,
            Value::Bool(b) => Self::Bool(*b),
            Value::Number(n) => Self::Number(n.clone()),
            Value::String(s) => Self::String(s.clone()),
            Value::Array(items) => Self::Array(items.iter().map(Self::from).collect()),
            Value::Object(map) => Self::Object(
                map.iter()
                    .map(|(k, v)| (k.clone(), Self::from(v)))
                    .collect(),
            ),
        }
    }
}

impl Serialize for Node {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Null => serializer.serialize_unit(),
            Self::Bool(b) => serializer.serialize_bool(*b),
            Self::Number(n) => n.serialize(serializer),
            Self::String(s) => serializer.serialize_str(s),
            Self::Array(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(item)?;
                }
                seq.end()
            }
            Self::Object(pairs) => {
                let mut map = serializer.serialize_map(Some(pairs.len()))?;
                for (k, v) in pairs {
                    map.serialize_entry(k, v)?;
                }
                map.end()
            }
        }
    }
}

impl<'de> Deserialize<'de> for Node {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(NodeVisitor)
    }
}

struct NodeVisitor;

impl<'de> Visitor<'de> for NodeVisitor {
    type Value = Node;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a JSON value")
    }
    fn visit_unit<E>(self) -> Result<Node, E> {
        Ok(Node::Null)
    }
    fn visit_none<E>(self) -> Result<Node, E> {
        Ok(Node::Null)
    }
    fn visit_bool<E>(self, b: bool) -> Result<Node, E> {
        Ok(Node::Bool(b))
    }
    fn visit_i64<E>(self, n: i64) -> Result<Node, E> {
        Ok(Node::Number(n.into()))
    }
    fn visit_u64<E>(self, n: u64) -> Result<Node, E> {
        Ok(Node::Number(n.into()))
    }
    fn visit_f64<E: serde::de::Error>(self, n: f64) -> Result<Node, E> {
        Number::from_f64(n)
            .map(Node::Number)
            .ok_or_else(|| E::custom("non-finite number"))
    }
    fn visit_str<E>(self, s: &str) -> Result<Node, E> {
        Ok(Node::String(s.to_owned()))
    }
    fn visit_string<E>(self, s: String) -> Result<Node, E> {
        Ok(Node::String(s))
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Node, A::Error> {
        let mut items = Vec::new();
        while let Some(item) = seq.next_element()? {
            items.push(item);
        }
        Ok(Node::Array(items))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Node, A::Error> {
        let mut pairs: Vec<(String, Node)> = Vec::new();
        while let Some(key) = map.next_key::<String>()? {
            if pairs.is_empty() && key == PRIVATE_NUMBER {
                let raw: String = map.next_value()?;
                let number = raw.parse::<Number>().map_err(serde::de::Error::custom)?;
                return Ok(Node::Number(number));
            }
            let value: Node = map.next_value()?;
            pairs.push((key, value));
        }
        Ok(Node::Object(pairs))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_keeps_key_order_and_number_text() {
        let text = r#"{"b":1,"a":1.50,"c":1e3,"d":[true,null,{"z":"é","y":-2}]}"#;
        let node = Node::parse(text.as_bytes()).unwrap();
        assert_eq!(
            serde_json::to_string(&node).unwrap(),
            r#"{"b":1,"a":1.50,"c":1e3,"d":[true,null,{"z":"é","y":-2}]}"#
        );
    }

    #[test]
    fn python_dumps_separators_and_escapes() {
        let node = Node::parse(r#"{"k":"é😀\u0001\n","n":[1,2]}"#.as_bytes()).unwrap();
        assert_eq!(
            node.dumps(true),
            r#"{"k": "\u00e9\ud83d\ude00\u0001\n", "n": [1, 2]}"#
        );
        assert_eq!(
            node.dumps(false),
            "{\"k\": \"é😀\\u0001\\n\", \"n\": [1, 2]}"
        );
        assert_eq!(Node::Array(vec![]).pretty(), "[]");
    }

    #[test]
    fn ordered_puts_named_keys_first() {
        let v = serde_json::json!({"a": 1, "saved": 2, "changed_threads": 3});
        assert_eq!(
            Node::ordered(&v, &["saved", "changed_threads"]).dumps(true),
            r#"{"saved": 2, "changed_threads": 3, "a": 1}"#
        );
    }
}
