//! Decode a CLI document with the frozen decoder's error positions. serde_json
//! decodes scalar values; tracking container state here preserves the argparse
//! CLI's diagnostics and fixed nesting budget without changing MCP's parser.
use crate::domain::{StoreError, StoreResult};
use serde_json::{Map, Value};

const MAX_DEPTH: usize = 256;

pub(super) fn parse(text: &str) -> StoreResult<Value> {
    let mut doc = Document { text, pos: 0 };
    if text.starts_with('\u{feff}') {
        return Err(doc.error("Unexpected UTF-8 BOM (decode using utf-8-sig)"));
    }
    let value = doc.value(0)?;
    doc.whitespace();
    if doc.pos != text.len() {
        return Err(doc.error("Extra data"));
    }
    Ok(value)
}

struct Document<'a> {
    text: &'a str,
    pos: usize,
}
impl Document<'_> {
    fn at(&self) -> Option<u8> {
        self.text.as_bytes().get(self.pos).copied()
    }
    fn take(&mut self, b: u8) -> bool {
        if self.at() == Some(b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn whitespace(&mut self) {
        while matches!(self.at(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }
    fn error(&self, message: &str) -> StoreError {
        self.error_at(message, self.pos)
    }
    fn error_at(&self, message: &str, pos: usize) -> StoreError {
        let prefix = &self.text[..pos];
        let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
        let column = 1 + prefix.rsplit('\n').next().unwrap_or("").chars().count();
        StoreError::json(format!(
            "{message}: line {line} column {column} (char {})",
            prefix.chars().count()
        ))
    }
    fn value(&mut self, depth: usize) -> StoreResult<Value> {
        self.whitespace();
        if depth >= MAX_DEPTH && matches!(self.at(), Some(b'[' | b'{')) {
            return Err(StoreError::invalid("JSON nesting exceeds 256 levels"));
        }
        match self.at() {
            Some(b'[') => self.array(depth + 1),
            Some(b'{') => self.object(depth + 1),
            Some(b'"') => self.string().map(Value::String),
            Some(b'n') => self.literal("null", Value::Null),
            Some(b't') => self.literal("true", true.into()),
            Some(b'f') => self.literal("false", false.into()),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => Err(self.error("Expecting value")),
        }
    }
    fn literal(&mut self, token: &str, value: Value) -> StoreResult<Value> {
        if !self.text[self.pos..].starts_with(token) {
            return Err(self.error("Expecting value"));
        }
        self.pos += token.len();
        Ok(value)
    }
    fn array(&mut self, depth: usize) -> StoreResult<Value> {
        self.pos += 1;
        self.whitespace();
        let mut values = Vec::new();
        if !self.take(b']') {
            loop {
                values.push(self.value(depth)?);
                self.whitespace();
                if self.take(b']') {
                    break;
                }
                if !self.take(b',') {
                    return Err(self.error("Expecting ',' delimiter"));
                }
            }
        }
        Ok(Value::Array(values))
    }
    fn object(&mut self, depth: usize) -> StoreResult<Value> {
        self.pos += 1;
        self.whitespace();
        let mut object = Map::new();
        if !self.take(b'}') {
            loop {
                if self.at() != Some(b'"') {
                    return Err(self.error("Expecting property name enclosed in double quotes"));
                }
                let key = self.string()?;
                self.whitespace();
                if !self.take(b':') {
                    return Err(self.error("Expecting ':' delimiter"));
                }
                object.insert(key, self.value(depth)?);
                self.whitespace();
                if self.take(b'}') {
                    break;
                }
                if !self.take(b',') {
                    return Err(self.error("Expecting ',' delimiter"));
                }
                self.whitespace();
            }
        }
        Ok(Value::Object(object))
    }
    fn string(&mut self) -> StoreResult<String> {
        let start = self.pos;
        self.pos += 1;
        while let Some(byte) = self.at() {
            match byte {
                b'"' => {
                    self.pos += 1;
                    return serde_json::from_str(&self.text[start..self.pos])
                        .map_err(|_| self.error_at("Invalid Unicode surrogate", start));
                }
                b'\\' => {
                    let slash = self.pos;
                    self.pos += 1;
                    match self.at() {
                        Some(b'u') => {
                            let hex = self.text.as_bytes().get(self.pos + 1..self.pos + 5);
                            if !hex.is_some_and(|h| h.iter().all(u8::is_ascii_hexdigit)) {
                                return Err(self.error("Invalid \\uXXXX escape"));
                            }
                            self.pos += 5;
                        }
                        Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => {
                            self.pos += 1
                        }
                        None => break,
                        _ => return Err(self.error_at("Invalid \\escape", slash)),
                    }
                }
                0..=31 => return Err(self.error("Invalid control character at")),
                _ => self.pos += 1,
            }
        }
        Err(self.error_at("Unterminated string starting at", start))
    }
    fn number(&mut self) -> StoreResult<Value> {
        let start = self.pos;
        self.take(b'-');
        if !self.take(b'0') {
            let before = self.pos;
            self.digits();
            if self.pos == before {
                return Err(self.error_at("Expecting value", start));
            }
        }
        let integer_end = self.pos;
        if self.take(b'.') && !self.digits() {
            self.pos = integer_end;
        }
        let fraction_end = self.pos;
        if self.take(b'e') || self.take(b'E') {
            if self.at().is_some_and(|b| b == b'+' || b == b'-') {
                self.pos += 1;
            }
            if !self.digits() {
                self.pos = fraction_end;
            }
        }
        serde_json::from_str(&self.text[start..self.pos])
            .map_err(|e| StoreError::json(e.to_string()))
    }
    fn digits(&mut self) -> bool {
        let before = self.pos;
        while self.at().is_some_and(|n| n.is_ascii_digit()) {
            self.pos += 1;
        }
        self.pos != before
    }
}
