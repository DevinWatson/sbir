//! The lean4export JSON subset. Integers retain their decimal spelling.
use crate::{bad, R};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone, Debug, PartialEq)]
pub enum J {
    Obj(BTreeMap<String, J>),
    Arr(Vec<J>),
    Str(String),
    Num(String),
    Bool(bool),
    Null,
}
impl J {
    pub fn field(&self, k: &str) -> R<&J> {
        self.obj()?
            .get(k)
            .ok_or_else(|| bad(format!("missing {k}")))
    }
    pub fn obj(&self) -> R<&BTreeMap<String, J>> {
        if let Self::Obj(v) = self {
            Ok(v)
        } else {
            Err(bad("expected object"))
        }
    }
    pub fn arr(&self) -> R<&[J]> {
        if let Self::Arr(v) = self {
            Ok(v)
        } else {
            Err(bad("expected array"))
        }
    }
    pub fn string(&self) -> R<&str> {
        if let Self::Str(v) = self {
            Ok(v)
        } else {
            Err(bad("expected string"))
        }
    }
    pub fn nat(&self) -> R<u32> {
        if let Self::Num(v) = self {
            v.parse().map_err(|_| bad("expected u32"))
        } else {
            Err(bad("expected natural"))
        }
    }
    pub fn num(n: u32) -> Self {
        Self::Num(n.to_string())
    }
    pub fn render(&self, s: &mut String) {
        match self {
            Self::Obj(m) => {
                s.push('{');
                for (i, (k, v)) in m.iter().enumerate() {
                    if i > 0 {
                        s.push(',')
                    }
                    quote(s, k);
                    s.push(':');
                    v.render(s)
                }
                s.push('}')
            }
            Self::Arr(a) => {
                s.push('[');
                for (i, v) in a.iter().enumerate() {
                    if i > 0 {
                        s.push(',')
                    }
                    v.render(s)
                }
                s.push(']')
            }
            Self::Str(v) => quote(s, v),
            Self::Num(v) => s.push_str(v),
            Self::Bool(b) => s.push_str(if *b { "true" } else { "false" }),
            Self::Null => s.push_str("null"),
        }
    }
}
pub fn quote(s: &mut String, v: &str) {
    s.push('"');
    for c in v.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\r' => s.push_str("\\r"),
            '\t' => s.push_str("\\t"),
            c if c < ' ' => write!(s, "\\u{:04x}", c as u32).unwrap(),
            c => s.push(c),
        }
    }
    s.push('"')
}
struct Parser<'a> {
    s: &'a [u8],
    left: usize,
}
impl Parser<'_> {
    fn ws(&mut self) {
        while self.s.first().is_some_and(u8::is_ascii_whitespace) {
            self.s = &self.s[1..]
        }
    }
    fn take(&mut self, c: u8) -> bool {
        if self.s.first() == Some(&c) {
            self.s = &self.s[1..];
            true
        } else {
            false
        }
    }
    fn need(&mut self, c: u8) -> R<()> {
        if self.take(c) {
            Ok(())
        } else {
            Err(bad("unexpected JSON delimiter"))
        }
    }
    fn string(&mut self) -> R<String> {
        self.need(b'"')?;
        let mut out = String::new();
        loop {
            let n = self
                .s
                .iter()
                .position(|&c| c == b'"' || c == b'\\' || c < 32)
                .ok_or_else(|| bad("unterminated string"))?;
            out.push_str(std::str::from_utf8(&self.s[..n]).map_err(bad)?);
            self.s = &self.s[n..];
            if self.take(b'"') {
                return Ok(out);
            }
            self.need(b'\\')?;
            let (&c, rest) = self.s.split_first().ok_or_else(|| bad("bad escape"))?;
            self.s = rest;
            out.push(match c {
                b'"' => '"',
                b'\\' => '\\',
                b'/' => '/',
                b'b' => '\x08',
                b'f' => '\x0c',
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'u' => {
                    let mut u = self.hex()?;
                    if (0xd800..=0xdbff).contains(&u) {
                        self.need(b'\\')?;
                        self.need(b'u')?;
                        let lo = self.hex()?;
                        if !(0xdc00..=0xdfff).contains(&lo) {
                            return Err(bad("invalid surrogate"));
                        }
                        u = 0x10000 + (u - 0xd800) * 1024 + lo - 0xdc00
                    }
                    char::from_u32(u).ok_or_else(|| bad("invalid Unicode scalar"))?
                }
                _ => return Err(bad("invalid escape")),
            })
        }
    }
    fn hex(&mut self) -> R<u32> {
        let b = self.s.get(..4).ok_or_else(|| bad("short Unicode escape"))?;
        let s = std::str::from_utf8(b).map_err(bad)?;
        if !b.iter().all(u8::is_ascii_hexdigit) {
            return Err(bad("invalid hex"));
        }
        self.s = &self.s[4..];
        u32::from_str_radix(s, 16).map_err(bad)
    }
    fn value(&mut self, depth: u8) -> R<J> {
        if depth > 48 || self.left == 0 {
            return Err(bad("JSON record exceeds nesting/token budget"));
        }
        self.left -= 1;
        self.ws();
        if self.take(b'{') {
            let mut m = BTreeMap::new();
            self.ws();
            if !self.take(b'}') {
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.ws();
                    self.need(b':')?;
                    if m.insert(k, self.value(depth + 1)?).is_some() {
                        return Err(bad("duplicate JSON key"));
                    }
                    self.ws();
                    if self.take(b'}') {
                        break;
                    }
                    self.need(b',')?
                }
            }
            return Ok(J::Obj(m));
        }
        if self.take(b'[') {
            let mut v = Vec::new();
            self.ws();
            if !self.take(b']') {
                loop {
                    v.push(self.value(depth + 1)?);
                    self.ws();
                    if self.take(b']') {
                        break;
                    }
                    self.need(b',')?
                }
            }
            return Ok(J::Arr(v));
        }
        if self.s.first() == Some(&b'"') {
            return self.string().map(J::Str);
        }
        for (k, v) in [
            (b"true".as_slice(), J::Bool(true)),
            (b"false", J::Bool(false)),
            (b"null", J::Null),
        ] {
            if let Some(t) = self.s.strip_prefix(k) {
                self.s = t;
                return Ok(v);
            }
        }
        let n = self.s.iter().take_while(|c| c.is_ascii_digit()).count();
        if n == 0 || n > 1 && self.s[0] == b'0' {
            return Err(bad("expected JSON natural"));
        }
        let v = String::from_utf8(self.s[..n].to_vec()).map_err(bad)?;
        self.s = &self.s[n..];
        Ok(J::Num(v))
    }
}
pub fn parse(s: &[u8], tokens: usize) -> R<J> {
    let mut p = Parser { s, left: tokens };
    let j = p.value(0)?;
    p.ws();
    if !p.s.is_empty() {
        return Err(bad("trailing JSON"));
    }
    Ok(j)
}
