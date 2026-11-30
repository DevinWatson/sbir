//! # `arena_compress` — lossless, fail-closed proof-DAG compressor
//!
//! Zero-dependency (`std` only) compressor for `lean4export` v3.1.0 NDJSON
//! streams (the input format of `sbir-cli --arena`). Five passes:
//!
//! 1. **Exact reachability slicing** from root declarations (inductive groups
//!    kept atomically, `Quot` kept as a unit together with `Eq`, `Nat` /
//!    `String` support declarations kept whenever literals survive).
//! 2. **Global hash-consed DAG deduplication** of `Name` / `Level` / `Expr`
//!    with dense topological renumbering (exact structural sharing).
//! 3. **Proof-preserving β/ζ + identity-wrapper reduction**, applied *only* to
//!    theorem values (proof terms): unused `let` (ζ), `(fun _ => b) a`,
//!    `(fun x => x) a`, β with atomic arguments, `@id α a`,
//!    `Eq.mpr/Eq.mp/cast (Eq.refl _ | rfl) a`, `mdata` stripping and binder
//!    name/info erasure inside proofs. Statements, definitions, inductives,
//!    axioms and quotients are never touched.
//! 4. **`Prop` proof-irrelevance deduplication**: theorems whose statements
//!    are syntactically `Prop`-valued and alpha-equivalent (modulo binder
//!    names and positional universe renaming) are merged; references inside
//!    theorem values are redirected to the earliest representative (optionally
//!    receiving the smallest witness), then the file is re-sliced.
//! 5. **Canonical compact binary (`.zfc`)**: LEB128 varints, flat
//!    name/level/expr/decl tables, backward-delta expression references, and
//!    a SHA-256 trailer, with a strict, fail-closed decoder that round-trips
//!    to byte-identical canonical NDJSON.
//!
//! Soundness model: the compressor is *untrusted*. Every output is meant to be
//! re-checked by the kernel (`sbir-cli --arena`), and [`verify_preservation`]
//! independently certifies that every surviving statement (and, for passes
//! 1–2, every value) is structurally identical to the input. Any unknown
//! record kind, field, forward reference or malformed value is a hard error.
#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

/// Result type used throughout the compressor (errors are human-readable).
pub type CResult<T> = Result<T, String>;

const UNSET: u32 = u32::MAX;

// ============================================================================
// Minimal ordered JSON
// ============================================================================

/// Ordered JSON value (object key order is preserved for lossless rewriting).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum J {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    /// Field lookup on an object.
    pub fn get(&self, k: &str) -> Option<&J> {
        match self {
            J::Obj(m) => m.iter().find(|(kk, _)| kk == k).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Non-negative integer view.
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            J::Int(i) if *i >= 0 => Some(*i as u64),
            _ => None,
        }
    }
    /// String view.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }
    /// Array view.
    pub fn as_arr(&self) -> Option<&[J]> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
}

fn jint(x: u64) -> CResult<J> {
    i64::try_from(x).map(J::Int).map_err(|_| "integer exceeds i64".to_string())
}

/// Parse one JSON document (integers only; floats are rejected fail-closed).
pub fn parse_json(src: &str) -> CResult<J> {
    let mut p = JParser { b: src.as_bytes(), i: 0 };
    let v = p.val(0)?;
    p.ws();
    if p.i != p.b.len() {
        return Err("trailing characters after JSON value".into());
    }
    Ok(v)
}

struct JParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl JParser<'_> {
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn val(&mut self, depth: usize) -> CResult<J> {
        if depth > 512 {
            return Err("JSON nesting too deep".into());
        }
        self.ws();
        match self.b.get(self.i).copied() {
            None => Err("unexpected end of JSON".into()),
            Some(b'{') => self.obj(depth + 1),
            Some(b'[') => self.arr(depth + 1),
            Some(b'"') => Ok(J::Str(self.string()?)),
            Some(b't') => self.lit(b"true", J::Bool(true)),
            Some(b'f') => self.lit(b"false", J::Bool(false)),
            Some(b'n') => self.lit(b"null", J::Null),
            Some(b'-' | b'0'..=b'9') => self.int(),
            Some(c) => Err(format!("unexpected byte 0x{:02x} in JSON", c)),
        }
    }
    fn lit(&mut self, s: &[u8], v: J) -> CResult<J> {
        if self.b[self.i..].starts_with(s) {
            self.i += s.len();
            Ok(v)
        } else {
            Err("malformed JSON literal".into())
        }
    }
    fn int(&mut self) -> CResult<J> {
        let start = self.i;
        if self.b[self.i] == b'-' {
            self.i += 1;
        }
        let ds = self.i;
        while self.i < self.b.len() && self.b[self.i].is_ascii_digit() {
            self.i += 1;
        }
        if self.i == ds {
            return Err("malformed JSON number".into());
        }
        if matches!(self.b.get(self.i), Some(b'.' | b'e' | b'E')) {
            return Err("non-integer JSON number (fail-closed)".into());
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "bad utf8".to_string())?;
        s.parse::<i64>()
            .map(J::Int)
            .map_err(|_| "JSON integer out of i64 range".to_string())
    }
    fn hex4(&mut self) -> CResult<u32> {
        let d = self
            .b
            .get(self.i..self.i + 4)
            .ok_or_else(|| "truncated \\u escape".to_string())?;
        let mut v = 0u32;
        for &c in d {
            v = v * 16 + (c as char).to_digit(16).ok_or_else(|| "bad hex digit".to_string())?;
        }
        self.i += 4;
        Ok(v)
    }
    fn string(&mut self) -> CResult<String> {
        self.i += 1; // opening quote
        let mut out: Vec<u8> = Vec::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            match c {
                b'"' => return String::from_utf8(out).map_err(|_| "invalid utf8 in string".into()),
                b'\\' => {
                    let e = *self.b.get(self.i).ok_or_else(|| "truncated escape".to_string())?;
                    self.i += 1;
                    match e {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'/' => out.push(b'/'),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0c),
                        b'u' => {
                            let hi = self.hex4()?;
                            let scalar = if (0xD800..0xDC00).contains(&hi) {
                                if self.b.get(self.i) != Some(&b'\\') || self.b.get(self.i + 1) != Some(&b'u') {
                                    return Err("lone high surrogate".into());
                                }
                                self.i += 2;
                                let lo = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&lo) {
                                    return Err("invalid low surrogate".into());
                                }
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else if (0xDC00..0xE000).contains(&hi) {
                                return Err("lone low surrogate".into());
                            } else {
                                hi
                            };
                            let ch = char::from_u32(scalar).ok_or_else(|| "invalid unicode scalar".to_string())?;
                            let mut tmp = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
                        }
                        _ => return Err("invalid JSON escape".into()),
                    }
                }
                c if c < 0x20 => return Err("unescaped control character in string".into()),
                c => out.push(c),
            }
        }
        Err("unterminated string".into())
    }
    fn arr(&mut self, depth: usize) -> CResult<J> {
        self.i += 1;
        let mut out = Vec::new();
        self.ws();
        if self.b.get(self.i) == Some(&b']') {
            self.i += 1;
            return Ok(J::Arr(out));
        }
        loop {
            out.push(self.val(depth)?);
            self.ws();
            match self.b.get(self.i) {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(J::Arr(out));
                }
                _ => return Err("expected ',' or ']'".into()),
            }
        }
    }
    fn obj(&mut self, depth: usize) -> CResult<J> {
        self.i += 1;
        let mut out: Vec<(String, J)> = Vec::new();
        self.ws();
        if self.b.get(self.i) == Some(&b'}') {
            self.i += 1;
            return Ok(J::Obj(out));
        }
        loop {
            self.ws();
            if self.b.get(self.i) != Some(&b'"') {
                return Err("expected object key".into());
            }
            let k = self.string()?;
            self.ws();
            if self.b.get(self.i) != Some(&b':') {
                return Err("expected ':'".into());
            }
            self.i += 1;
            let v = self.val(depth)?;
            if out.iter().any(|(kk, _)| *kk == k) {
                return Err(format!("duplicate JSON key '{}'", k));
            }
            out.push((k, v));
            self.ws();
            match self.b.get(self.i) {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(J::Obj(out));
                }
                _ => return Err("expected ',' or '}'".into()),
            }
        }
    }
}

fn write_jstr(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Serialize a JSON value compactly (canonical: preserves key order).
pub fn write_json(out: &mut String, j: &J) {
    match j {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Int(i) => {
            let _ = write!(out, "{}", i);
        }
        J::Str(s) => write_jstr(out, s),
        J::Arr(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_json(out, x);
            }
            out.push(']');
        }
        J::Obj(m) => {
            out.push('{');
            for (i, (k, v)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_jstr(out, k);
                out.push(':');
                write_json(out, v);
            }
            out.push('}');
        }
    }
}

// ============================================================================
// IR
// ============================================================================

/// Binder annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bi {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

impl Bi {
    fn parse(s: &str) -> CResult<Bi> {
        match s {
            "default" => Ok(Bi::Default),
            "implicit" => Ok(Bi::Implicit),
            "strictImplicit" => Ok(Bi::StrictImplicit),
            "instImplicit" => Ok(Bi::InstImplicit),
            _ => Err(format!("unknown binderInfo '{}'", s)),
        }
    }
    fn as_str(self) -> &'static str {
        match self {
            Bi::Default => "default",
            Bi::Implicit => "implicit",
            Bi::StrictImplicit => "strictImplicit",
            Bi::InstImplicit => "instImplicit",
        }
    }
    fn code(self) -> u8 {
        match self {
            Bi::Default => 0,
            Bi::Implicit => 1,
            Bi::StrictImplicit => 2,
            Bi::InstImplicit => 3,
        }
    }
    fn from_code(c: u8) -> Bi {
        match c & 3 {
            0 => Bi::Default,
            1 => Bi::Implicit,
            2 => Bi::StrictImplicit,
            _ => Bi::InstImplicit,
        }
    }
}

/// Hierarchical name node (index 0 is always the anonymous name).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NameN {
    Anon,
    Str(u32, String),
    Num(u32, u64),
}

/// Universe level node (index 0 is always `zero`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelN {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Expression node; children always have strictly smaller indices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprN {
    BVar(u64),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32, u32, Bi),
    Pi(u32, u32, u32, Bi),
    Let(u32, u32, u32, u32, Option<bool>),
    Proj(u32, u64, u32),
    MData(J, u32),
    NatLit(String),
    StrLit(String),
}

impl ExprN {
    fn children(&self) -> Vec<u32> {
        match self {
            ExprN::App(f, a) => vec![*f, *a],
            ExprN::Lam(_, t, b, _) | ExprN::Pi(_, t, b, _) => vec![*t, *b],
            ExprN::Let(_, t, v, b, _) => vec![*t, *v, *b],
            ExprN::Proj(_, _, s) => vec![*s],
            ExprN::MData(_, e) => vec![*e],
            _ => Vec::new(),
        }
    }
}

/// Declaration record kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeclKind {
    Axiom,
    Def,
    Thm,
    Opaque,
    Quot,
    Inductive,
}

const DECL_KINDS: [(&str, DeclKind); 6] = [
    ("axiom", DeclKind::Axiom),
    ("def", DeclKind::Def),
    ("thm", DeclKind::Thm),
    ("opaque", DeclKind::Opaque),
    ("quot", DeclKind::Quot),
    ("inductive", DeclKind::Inductive),
];

impl DeclKind {
    /// NDJSON record key.
    pub fn as_str(self) -> &'static str {
        DECL_KINDS.iter().find(|(_, k)| *k == self).map(|(s, _)| *s).unwrap_or("?")
    }
    fn code(self) -> u8 {
        DECL_KINDS.iter().position(|(_, k)| *k == self).unwrap_or(0) as u8
    }
}

/// A declaration record: the kind plus its body object, whose name / expr
/// reference fields hold *internal* indices.
#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub kind: DeclKind,
    pub body: J,
}

/// Whole-file intermediate representation.
#[derive(Clone, Debug)]
pub struct Ir {
    pub names: Vec<NameN>,
    pub levels: Vec<LevelN>,
    pub exprs: Vec<ExprN>,
    pub decls: Vec<Decl>,
    pub meta: Option<J>,
}

impl Default for Ir {
    fn default() -> Self {
        Ir::new()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefKind {
    Name,
    Expr,
}

enum FieldClass {
    NameRef,
    NameArr,
    ExprRef,
    Nested,
    Scalar,
}

fn field_class(key: &str, v: &J) -> CResult<FieldClass> {
    Ok(match key {
        "name" | "induct" | "ctor" => FieldClass::NameRef,
        "levelParams" | "all" => FieldClass::NameArr,
        "type" | "value" | "rhs" => FieldClass::ExprRef,
        "types" | "recs" | "rules" => FieldClass::Nested,
        "ctors" => match v {
            J::Arr(items) if !items.is_empty() && items.iter().all(|x| matches!(x, J::Obj(_))) => FieldClass::Nested,
            J::Arr(items) if items.iter().all(|x| matches!(x, J::Int(_))) => FieldClass::NameArr,
            _ => return Err("malformed 'ctors' field".into()),
        },
        "numParams" | "numIndices" | "numMotives" | "numMinors" | "numFields" | "nfields" | "cidx"
        | "isProp" | "allowsLargeElim" | "k" | "isUnsafe" | "isRec" | "isReflexive" | "numNested"
        | "safety" | "hints" | "kind" => FieldClass::Scalar,
        _ => return Err(format!("unknown declaration field '{}' (fail-closed)", key)),
    })
}

fn validate_scalar(key: &str, v: &J) -> CResult<()> {
    match v {
        J::Int(_) | J::Bool(_) | J::Str(_) => Ok(()),
        J::Obj(m) if key == "hints" && m.iter().all(|(_, x)| matches!(x, J::Int(_) | J::Str(_))) => Ok(()),
        _ => Err(format!("malformed scalar field '{}'", key)),
    }
}

/// Rewrite every reference field of a declaration body into a JSON value.
/// `f(field_key, kind, id)` produces the replacement.
pub fn map_body_j(body: &J, f: &mut dyn FnMut(&str, RefKind, u64) -> CResult<J>) -> CResult<J> {
    let fields = match body {
        J::Obj(m) => m,
        _ => return Err("declaration body is not an object".into()),
    };
    let mut out = Vec::with_capacity(fields.len());
    for (k, v) in fields {
        let nv = match field_class(k, v)? {
            FieldClass::NameRef => f(k, RefKind::Name, v.as_u64().ok_or_else(|| format!("field '{}' is not a name id", k))?)?,
            FieldClass::ExprRef => f(k, RefKind::Expr, v.as_u64().ok_or_else(|| format!("field '{}' is not an expr id", k))?)?,
            FieldClass::NameArr => {
                let arr = v.as_arr().ok_or_else(|| format!("field '{}' is not an array", k))?;
                let mut o = Vec::with_capacity(arr.len());
                for x in arr {
                    o.push(f(k, RefKind::Name, x.as_u64().ok_or_else(|| format!("field '{}' has a non-id element", k))?)?);
                }
                J::Arr(o)
            }
            FieldClass::Nested => {
                let arr = v.as_arr().ok_or_else(|| format!("field '{}' is not an array", k))?;
                let mut o = Vec::with_capacity(arr.len());
                for x in arr {
                    o.push(map_body_j(x, f)?);
                }
                J::Arr(o)
            }
            FieldClass::Scalar => {
                validate_scalar(k, v)?;
                v.clone()
            }
        };
        out.push((k.clone(), nv));
    }
    Ok(J::Obj(out))
}

/// Rewrite every reference id of a declaration body.
pub fn map_body(body: &J, f: &mut dyn FnMut(&str, RefKind, u64) -> CResult<u64>) -> CResult<J> {
    map_body_j(body, &mut |k, kind, x| jint(f(k, kind, x)?))
}

impl Decl {
    fn field_u32(&self, k: &str) -> Option<u32> {
        self.body.get(k).and_then(|v| v.as_u64()).map(|x| x as u32)
    }
    /// Declared type (non-inductive records).
    pub fn ty(&self) -> Option<u32> {
        self.field_u32("type")
    }
    /// Declared value (def / thm / opaque).
    pub fn val(&self) -> Option<u32> {
        self.field_u32("value")
    }
    /// Universe parameter name ids.
    pub fn lps(&self) -> Vec<u32> {
        let src = match self.kind {
            DeclKind::Inductive => self
                .body
                .get("types")
                .and_then(|t| t.as_arr())
                .and_then(|a| a.first())
                .and_then(|t| t.get("levelParams")),
            _ => self.body.get("levelParams"),
        };
        src.and_then(|v| v.as_arr())
            .map(|a| a.iter().filter_map(|x| x.as_u64()).map(|x| x as u32).collect())
            .unwrap_or_default()
    }
    /// `(name, type)` for every constant this record declares.
    pub fn typed_names(&self) -> CResult<Vec<(u32, u32)>> {
        let get = |o: &J| -> CResult<(u32, u32)> {
            let n = o.get("name").and_then(|v| v.as_u64()).ok_or("record without name")?;
            let t = o.get("type").and_then(|v| v.as_u64()).ok_or("record without type")?;
            Ok((n as u32, t as u32))
        };
        match self.kind {
            DeclKind::Inductive => {
                let mut out = Vec::new();
                for key in ["types", "ctors", "recs"] {
                    if let Some(arr) = self.body.get(key).and_then(|v| v.as_arr()) {
                        for o in arr {
                            out.push(get(o)?);
                        }
                    }
                }
                if out.is_empty() {
                    return Err("inductive record declares nothing".into());
                }
                Ok(out)
            }
            _ => Ok(vec![get(&self.body)?]),
        }
    }
    /// Declared name ids.
    pub fn declared(&self) -> CResult<Vec<u32>> {
        Ok(self.typed_names()?.into_iter().map(|(n, _)| n).collect())
    }
    /// Expression references of the record.
    pub fn expr_refs(&self) -> CResult<Vec<u32>> {
        let mut v = Vec::new();
        map_body(&self.body, &mut |_, k, x| {
            if k == RefKind::Expr {
                v.push(x as u32);
            }
            Ok(x)
        })?;
        Ok(v)
    }
}

impl Ir {
    /// Empty IR with the implicit anonymous name and zero level.
    pub fn new() -> Ir {
        Ir { names: vec![NameN::Anon], levels: vec![LevelN::Zero], exprs: Vec::new(), decls: Vec::new(), meta: None }
    }

    /// Dotted rendering of a name (same convention as `sbir-cli`).
    pub fn name_string(&self, id: u32) -> String {
        let mut comps: Vec<String> = Vec::new();
        let mut cur = id;
        let mut guard = 0usize;
        while guard <= self.names.len() {
            guard += 1;
            match self.names.get(cur as usize) {
                Some(NameN::Str(p, s)) => {
                    comps.push(s.clone());
                    cur = *p;
                }
                Some(NameN::Num(p, i)) => {
                    comps.push(i.to_string());
                    cur = *p;
                }
                _ => break,
            }
        }
        comps.reverse();
        comps.join(".")
    }

    /// Indexes of declarations by declared name id and by name string.
    pub fn decl_index(&self) -> CResult<(HashMap<u32, usize>, HashMap<String, usize>)> {
        let mut by_id = HashMap::new();
        let mut by_str = HashMap::new();
        for (i, d) in self.decls.iter().enumerate() {
            for n in d.declared()? {
                let s = self.name_string(n);
                if s.is_empty() {
                    return Err("declaration with the anonymous name".into());
                }
                if by_str.insert(s.clone(), i).is_some() {
                    return Err(format!("duplicate declaration '{}'", s));
                }
                by_id.insert(n, i);
            }
        }
        Ok((by_id, by_str))
    }

    /// Number of constants (types + ctors + recs count individually).
    pub fn constant_count(&self) -> usize {
        self.decls.iter().map(|d| d.declared().map(|v| v.len()).unwrap_or(0)).sum()
    }
}

// ============================================================================
// NDJSON parsing (fail-closed) and canonical writing
// ============================================================================

fn lerr(ln: usize, msg: &str) -> String {
    format!("line {}: {}", ln + 1, msg)
}

fn check_keys(v: &J, req: &[&str], opt: &[&str]) -> CResult<()> {
    let m = match v {
        J::Obj(m) => m,
        _ => return Err("expected an object".into()),
    };
    for (k, _) in m {
        if !req.contains(&k.as_str()) && !opt.contains(&k.as_str()) {
            return Err(format!("unexpected field '{}' (fail-closed)", k));
        }
    }
    for r in req {
        if v.get(r).is_none() {
            return Err(format!("missing field '{}'", r));
        }
    }
    Ok(())
}

struct IdMaps {
    n: HashMap<u64, u32>,
    l: HashMap<u64, u32>,
    e: HashMap<u64, u32>,
}

impl IdMaps {
    fn name(&self, v: Option<&J>) -> CResult<u32> {
        let x = v.and_then(|x| x.as_u64()).ok_or("missing or non-integer name ref")?;
        self.n.get(&x).copied().ok_or_else(|| format!("name {} not defined earlier", x))
    }
    fn level(&self, v: Option<&J>) -> CResult<u32> {
        let x = v.and_then(|x| x.as_u64()).ok_or("missing or non-integer level ref")?;
        self.l.get(&x).copied().ok_or_else(|| format!("level {} not defined earlier", x))
    }
    fn expr(&self, v: Option<&J>) -> CResult<u32> {
        let x = v.and_then(|x| x.as_u64()).ok_or("missing or non-integer expr ref")?;
        self.e.get(&x).copied().ok_or_else(|| format!("expr {} not defined earlier", x))
    }
}

fn single_payload(j: &J, id_key: &str) -> CResult<(String, J)> {
    let m = match j {
        J::Obj(m) => m,
        _ => return Err("record is not an object".into()),
    };
    if m.len() != 2 {
        return Err("ambiguous or malformed indexed record".into());
    }
    let (k, v) = m.iter().find(|(k, _)| k != id_key).ok_or("indexed record without payload")?;
    Ok((k.clone(), v.clone()))
}

/// Parse a `lean4export` v3.1.0 NDJSON stream (fail-closed).
pub fn parse_ndjson(text: &str) -> CResult<Ir> {
    let mut ir = Ir::new();
    let mut maps = IdMaps { n: HashMap::new(), l: HashMap::new(), e: HashMap::new() };
    maps.n.insert(0, 0);
    maps.l.insert(0, 0);
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let j = parse_json(line).map_err(|e| lerr(ln, &format!("NDJSON parse error: {}", e)))?;
        let nkeys = match &j {
            J::Obj(m) => m.len(),
            _ => return Err(lerr(ln, "record is not a JSON object")),
        };
        if let Some(idv) = j.get("in") {
            let id = idv.as_u64().ok_or_else(|| lerr(ln, "non-integer name id"))?;
            if maps.n.contains_key(&id) {
                return Err(lerr(ln, &format!("name id {} defined twice", id)));
            }
            let (k, p) = single_payload(&j, "in").map_err(|e| lerr(ln, &e))?;
            let node = match k.as_str() {
                "str" => {
                    check_keys(&p, &["pre", "str"], &[]).map_err(|e| lerr(ln, &e))?;
                    let s = p.get("str").and_then(|v| v.as_str()).ok_or_else(|| lerr(ln, "name component is not a string"))?;
                    NameN::Str(maps.name(p.get("pre")).map_err(|e| lerr(ln, &e))?, s.to_string())
                }
                "num" => {
                    check_keys(&p, &["pre", "i"], &[]).map_err(|e| lerr(ln, &e))?;
                    let i = p.get("i").and_then(|v| v.as_u64()).ok_or_else(|| lerr(ln, "bad numeric name component"))?;
                    NameN::Num(maps.name(p.get("pre")).map_err(|e| lerr(ln, &e))?, i)
                }
                _ => return Err(lerr(ln, "name record without 'str' or 'num'")),
            };
            maps.n.insert(id, ir.names.len() as u32);
            ir.names.push(node);
            continue;
        }
        if let Some(idv) = j.get("il") {
            let id = idv.as_u64().ok_or_else(|| lerr(ln, "non-integer level id"))?;
            if maps.l.contains_key(&id) {
                return Err(lerr(ln, &format!("level id {} defined twice", id)));
            }
            let (k, p) = single_payload(&j, "il").map_err(|e| lerr(ln, &e))?;
            let pair = |p: &J| -> CResult<(u32, u32)> {
                let a = p.as_arr().filter(|a| a.len() == 2).ok_or("bad level pair")?;
                Ok((maps.level(Some(&a[0]))?, maps.level(Some(&a[1]))?))
            };
            let node = match k.as_str() {
                "succ" => LevelN::Succ(maps.level(Some(&p)).map_err(|e| lerr(ln, &e))?),
                "max" => {
                    let (a, b) = pair(&p).map_err(|e| lerr(ln, &e))?;
                    LevelN::Max(a, b)
                }
                "imax" => {
                    let (a, b) = pair(&p).map_err(|e| lerr(ln, &e))?;
                    LevelN::IMax(a, b)
                }
                "param" => LevelN::Param(maps.name(Some(&p)).map_err(|e| lerr(ln, &e))?),
                _ => return Err(lerr(ln, "unknown level kind")),
            };
            maps.l.insert(id, ir.levels.len() as u32);
            ir.levels.push(node);
            continue;
        }
        if let Some(idv) = j.get("ie") {
            let id = idv.as_u64().ok_or_else(|| lerr(ln, "non-integer expr id"))?;
            if maps.e.contains_key(&id) {
                return Err(lerr(ln, &format!("expr id {} defined twice", id)));
            }
            let (k, p) = single_payload(&j, "ie").map_err(|e| lerr(ln, &e))?;
            let node = parse_expr_payload(&k, &p, &maps).map_err(|e| lerr(ln, &e))?;
            maps.e.insert(id, ir.exprs.len() as u32);
            ir.exprs.push(node);
            continue;
        }
        if nkeys != 1 {
            return Err(lerr(ln, "ambiguous or malformed top-level record"));
        }
        if let Some(m) = j.get("meta") {
            ir.meta = Some(m.clone());
            continue;
        }
        let (kind, body) = match DECL_KINDS.iter().find_map(|(s, k)| j.get(s).map(|b| (*k, b))) {
            Some(x) => x,
            None => return Err(lerr(ln, "unsupported record kind (fail-closed)")),
        };
        let body = map_body(body, &mut |_, rk, x| {
            let jv = jint(x)?;
            Ok(match rk {
                RefKind::Name => maps.name(Some(&jv))?,
                RefKind::Expr => maps.expr(Some(&jv))?,
            } as u64)
        })
        .map_err(|e| lerr(ln, &e))?;
        let d = Decl { kind, body };
        d.typed_names().map_err(|e| lerr(ln, &e))?;
        ir.decls.push(d);
    }
    ir.decl_index()?;
    Ok(ir)
}

fn parse_expr_payload(k: &str, p: &J, m: &IdMaps) -> CResult<ExprN> {
    Ok(match k {
        "bvar" => ExprN::BVar(p.as_u64().ok_or("non-integer bvar index")?),
        "sort" => ExprN::Sort(m.level(Some(p))?),
        "const" => {
            check_keys(p, &["name"], &["us"])?;
            let mut us = Vec::new();
            if let Some(a) = p.get("us") {
                for u in a.as_arr().ok_or("'us' is not an array")? {
                    us.push(m.level(Some(u))?);
                }
            }
            ExprN::Const(m.name(p.get("name"))?, us)
        }
        "app" => {
            check_keys(p, &["fn", "arg"], &[])?;
            ExprN::App(m.expr(p.get("fn"))?, m.expr(p.get("arg"))?)
        }
        "lam" | "forallE" => {
            check_keys(p, &["name", "type", "body", "binderInfo"], &[])?;
            let bi = Bi::parse(p.get("binderInfo").and_then(|v| v.as_str()).ok_or("binderInfo is not a string")?)?;
            let (n, t, b) = (m.name(p.get("name"))?, m.expr(p.get("type"))?, m.expr(p.get("body"))?);
            if k == "lam" {
                ExprN::Lam(n, t, b, bi)
            } else {
                ExprN::Pi(n, t, b, bi)
            }
        }
        "letE" => {
            check_keys(p, &["name", "type", "value", "body"], &["nondep"])?;
            let nd = match p.get("nondep") {
                None => None,
                Some(J::Bool(b)) => Some(*b),
                Some(_) => return Err("nondep is not a boolean".into()),
            };
            ExprN::Let(m.name(p.get("name"))?, m.expr(p.get("type"))?, m.expr(p.get("value"))?, m.expr(p.get("body"))?, nd)
        }
        "proj" => {
            check_keys(p, &["typeName", "idx", "struct"], &[])?;
            let idx = p.get("idx").and_then(|v| v.as_u64()).ok_or("bad proj idx")?;
            ExprN::Proj(m.name(p.get("typeName"))?, idx, m.expr(p.get("struct"))?)
        }
        "mdata" => {
            check_keys(p, &["expr"], &["data"])?;
            ExprN::MData(p.get("data").cloned().unwrap_or(J::Null), m.expr(p.get("expr"))?)
        }
        "natVal" => {
            let s = p.as_str().ok_or("natVal is not a string")?;
            if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
                return Err("malformed natVal decimal literal".into());
            }
            ExprN::NatLit(s.to_string())
        }
        "strVal" => ExprN::StrLit(p.as_str().ok_or("strVal is not a string")?.to_string()),
        _ => return Err(format!("unknown expr kind '{}' (fail-closed)", k)),
    })
}

struct NdWriter<'a> {
    ir: &'a Ir,
    out: String,
    n_up: u32,
    l_up: u32,
    e_up: u32,
    lines: usize,
}

impl NdWriter<'_> {
    fn ensure_name(&mut self, n: u32) {
        while self.n_up <= n && (self.n_up as usize) < self.ir.names.len() {
            let i = self.n_up;
            self.n_up += 1;
            match &self.ir.names[i as usize] {
                NameN::Anon => {}
                NameN::Str(p, s) => {
                    let _ = write!(self.out, "{{\"in\":{},\"str\":{{\"pre\":{},\"str\":", i, p);
                    write_jstr(&mut self.out, s);
                    self.out.push_str("}}\n");
                    self.lines += 1;
                }
                NameN::Num(p, k) => {
                    let _ = writeln!(self.out, "{{\"in\":{},\"num\":{{\"pre\":{},\"i\":{}}}}}", i, p, k);
                    self.lines += 1;
                }
            }
        }
    }
    fn ensure_level(&mut self, l: u32) {
        while self.l_up <= l && (self.l_up as usize) < self.ir.levels.len() {
            let i = self.l_up;
            self.l_up += 1;
            let node = self.ir.levels[i as usize];
            match node {
                LevelN::Zero => continue,
                LevelN::Succ(a) => {
                    let _ = writeln!(self.out, "{{\"il\":{},\"succ\":{}}}", i, a);
                }
                LevelN::Max(a, b) => {
                    let _ = writeln!(self.out, "{{\"il\":{},\"max\":[{},{}]}}", i, a, b);
                }
                LevelN::IMax(a, b) => {
                    let _ = writeln!(self.out, "{{\"il\":{},\"imax\":[{},{}]}}", i, a, b);
                }
                LevelN::Param(n) => {
                    self.ensure_name(n);
                    let _ = writeln!(self.out, "{{\"il\":{},\"param\":{}}}", i, n);
                }
            }
            self.lines += 1;
        }
    }
    fn ensure_expr(&mut self, e: u32) {
        while self.e_up <= e && (self.e_up as usize) < self.ir.exprs.len() {
            let i = self.e_up;
            self.e_up += 1;
            let ir = self.ir;
            match &ir.exprs[i as usize] {
                ExprN::BVar(k) => {
                    let _ = writeln!(self.out, "{{\"ie\":{},\"bvar\":{}}}", i, k);
                }
                ExprN::Sort(l) => {
                    self.ensure_level(*l);
                    let _ = writeln!(self.out, "{{\"ie\":{},\"sort\":{}}}", i, l);
                }
                ExprN::Const(n, us) => {
                    self.ensure_name(*n);
                    for &u in us {
                        self.ensure_level(u);
                    }
                    let us_s: Vec<String> = us.iter().map(|u| u.to_string()).collect();
                    let _ = writeln!(self.out, "{{\"ie\":{},\"const\":{{\"name\":{},\"us\":[{}]}}}}", i, n, us_s.join(","));
                }
                ExprN::App(f, a) => {
                    let _ = writeln!(self.out, "{{\"ie\":{},\"app\":{{\"fn\":{},\"arg\":{}}}}}", i, f, a);
                }
                ExprN::Lam(n, t, b, bi) | ExprN::Pi(n, t, b, bi) => {
                    self.ensure_name(*n);
                    let k = if matches!(ir.exprs[i as usize], ExprN::Lam(..)) { "lam" } else { "forallE" };
                    let _ = writeln!(
                        self.out,
                        "{{\"ie\":{},\"{}\":{{\"name\":{},\"type\":{},\"body\":{},\"binderInfo\":\"{}\"}}}}",
                        i,
                        k,
                        n,
                        t,
                        b,
                        bi.as_str()
                    );
                }
                ExprN::Let(n, t, v, b, nd) => {
                    self.ensure_name(*n);
                    let nds = match nd {
                        None => String::new(),
                        Some(x) => format!(",\"nondep\":{}", x),
                    };
                    let _ = writeln!(
                        self.out,
                        "{{\"ie\":{},\"letE\":{{\"name\":{},\"type\":{},\"value\":{},\"body\":{}{}}}}}",
                        i, n, t, v, b, nds
                    );
                }
                ExprN::Proj(n, idx, s) => {
                    self.ensure_name(*n);
                    let _ = writeln!(self.out, "{{\"ie\":{},\"proj\":{{\"typeName\":{},\"idx\":{},\"struct\":{}}}}}", i, n, idx, s);
                }
                ExprN::MData(d, e) => {
                    let _ = write!(self.out, "{{\"ie\":{},\"mdata\":{{\"expr\":{}", i, e);
                    if *d != J::Null {
                        self.out.push_str(",\"data\":");
                        write_json(&mut self.out, d);
                    }
                    self.out.push_str("}}\n");
                }
                ExprN::NatLit(s) => {
                    let _ = write!(self.out, "{{\"ie\":{},\"natVal\":", i);
                    write_jstr(&mut self.out, s);
                    self.out.push_str("}\n");
                }
                ExprN::StrLit(s) => {
                    let _ = write!(self.out, "{{\"ie\":{},\"strVal\":", i);
                    write_jstr(&mut self.out, s);
                    self.out.push_str("}\n");
                }
            }
            self.lines += 1;
        }
    }
}

/// Canonical NDJSON writer. Definitions are emitted lazily right before their
/// first use, so every reference points to an earlier line.
pub fn write_ndjson(ir: &Ir) -> CResult<(String, usize)> {
    let mut w = NdWriter { ir, out: String::new(), n_up: 1, l_up: 1, e_up: 0, lines: 0 };
    let meta = ir.meta.clone().unwrap_or_else(|| {
        J::Obj(vec![("format".into(), J::Str("lean4export".into())), ("version".into(), J::Str("3.1.0".into()))])
    });
    w.out.push_str("{\"meta\":");
    write_json(&mut w.out, &meta);
    w.out.push_str("}\n");
    w.lines += 1;
    for d in &ir.decls {
        map_body(&d.body, &mut |_, k, x| {
            match k {
                RefKind::Name => {
                    if x as usize >= ir.names.len() {
                        return Err("dangling name ref in declaration".into());
                    }
                    w.ensure_name(x as u32)
                }
                RefKind::Expr => {
                    if x as usize >= ir.exprs.len() {
                        return Err("dangling expr ref in declaration".into());
                    }
                    w.ensure_expr(x as u32)
                }
            }
            Ok(x)
        })?;
        w.out.push_str("{\"");
        w.out.push_str(d.kind.as_str());
        w.out.push_str("\":");
        write_json(&mut w.out, &d.body);
        w.out.push_str("}\n");
        w.lines += 1;
    }
    Ok((w.out, w.lines))
}

// ============================================================================
// Builder: rebuild a (sub-)IR with optional hash-consing
// ============================================================================

struct Builder<'a> {
    src: &'a Ir,
    dedup: bool,
    out: Ir,
    nm: Vec<u32>,
    lm: Vec<u32>,
    em: Vec<u32>,
    nh: HashMap<NameN, u32>,
    lh: HashMap<LevelN, u32>,
    eh: HashMap<ExprN, u32>,
}

impl<'a> Builder<'a> {
    fn new(src: &'a Ir, dedup: bool) -> Builder<'a> {
        let mut out = Ir::new();
        out.meta = src.meta.clone();
        let mut nm = vec![UNSET; src.names.len()];
        let mut lm = vec![UNSET; src.levels.len()];
        nm[0] = 0;
        lm[0] = 0;
        let mut nh = HashMap::new();
        nh.insert(NameN::Anon, 0);
        let mut lh = HashMap::new();
        lh.insert(LevelN::Zero, 0);
        Builder { src, dedup, out, nm, lm, em: vec![UNSET; src.exprs.len()], nh, lh, eh: HashMap::new() }
    }
    fn push_name(&mut self, n: NameN) -> u32 {
        if self.dedup {
            if let Some(&i) = self.nh.get(&n) {
                return i;
            }
        }
        let id = self.out.names.len() as u32;
        if self.dedup {
            self.nh.insert(n.clone(), id);
        }
        self.out.names.push(n);
        id
    }
    fn push_level(&mut self, l: LevelN) -> u32 {
        if l == LevelN::Zero {
            return 0;
        }
        if self.dedup {
            if let Some(&i) = self.lh.get(&l) {
                return i;
            }
        }
        let id = self.out.levels.len() as u32;
        if self.dedup {
            self.lh.insert(l, id);
        }
        self.out.levels.push(l);
        id
    }
    fn push_expr(&mut self, e: ExprN) -> u32 {
        if self.dedup {
            if let Some(&i) = self.eh.get(&e) {
                return i;
            }
        }
        let id = self.out.exprs.len() as u32;
        if self.dedup {
            self.eh.insert(e.clone(), id);
        }
        self.out.exprs.push(e);
        id
    }
    fn name(&mut self, s: u32) -> u32 {
        let m = self.nm[s as usize];
        if m != UNSET {
            return m;
        }
        let node = match &self.src.names[s as usize] {
            NameN::Anon => NameN::Anon,
            NameN::Str(p, x) => {
                let (p, x) = (*p, x.clone());
                NameN::Str(self.name(p), x)
            }
            NameN::Num(p, i) => {
                let (p, i) = (*p, *i);
                NameN::Num(self.name(p), i)
            }
        };
        let id = self.push_name(node);
        self.nm[s as usize] = id;
        id
    }
    fn level(&mut self, s: u32) -> u32 {
        let m = self.lm[s as usize];
        if m != UNSET {
            return m;
        }
        let node = match self.src.levels[s as usize] {
            LevelN::Zero => LevelN::Zero,
            LevelN::Succ(a) => LevelN::Succ(self.level(a)),
            LevelN::Max(a, b) => {
                let a = self.level(a);
                LevelN::Max(a, self.level(b))
            }
            LevelN::IMax(a, b) => {
                let a = self.level(a);
                LevelN::IMax(a, self.level(b))
            }
            LevelN::Param(n) => LevelN::Param(self.name(n)),
        };
        let id = self.push_level(node);
        self.lm[s as usize] = id;
        id
    }
    fn expr(&mut self, s: u32) -> u32 {
        let m = self.em[s as usize];
        if m != UNSET {
            return m;
        }
        let src = self.src;
        let node = match &src.exprs[s as usize] {
            ExprN::BVar(k) => ExprN::BVar(*k),
            ExprN::Sort(l) => ExprN::Sort(self.level(*l)),
            ExprN::Const(n, us) => {
                let n = self.name(*n);
                ExprN::Const(n, us.iter().map(|&u| self.level(u)).collect())
            }
            ExprN::App(f, a) => {
                let f = self.expr(*f);
                ExprN::App(f, self.expr(*a))
            }
            ExprN::Lam(n, t, b, bi) => {
                let t = self.expr(*t);
                let b = self.expr(*b);
                ExprN::Lam(self.name(*n), t, b, *bi)
            }
            ExprN::Pi(n, t, b, bi) => {
                let t = self.expr(*t);
                let b = self.expr(*b);
                ExprN::Pi(self.name(*n), t, b, *bi)
            }
            ExprN::Let(n, t, v, b, nd) => {
                let t = self.expr(*t);
                let v = self.expr(*v);
                let b = self.expr(*b);
                ExprN::Let(self.name(*n), t, v, b, *nd)
            }
            ExprN::Proj(n, i, x) => {
                let x = self.expr(*x);
                ExprN::Proj(self.name(*n), *i, x)
            }
            ExprN::MData(d, x) => ExprN::MData(d.clone(), self.expr(*x)),
            ExprN::NatLit(v) => ExprN::NatLit(v.clone()),
            ExprN::StrLit(v) => ExprN::StrLit(v.clone()),
        };
        let id = self.push_expr(node);
        self.em[s as usize] = id;
        id
    }
    fn decl(&mut self, d: &Decl) -> CResult<()> {
        let body = map_body(&d.body, &mut |_, k, x| {
            Ok(match k {
                RefKind::Name => self.name(x as u32),
                RefKind::Expr => self.expr(x as u32),
            } as u64)
        })?;
        self.out.decls.push(Decl { kind: d.kind, body });
        Ok(())
    }
}

/// Canonical rebuild of the whole IR (hash-consed when `dedup`).
pub fn rebuild(ir: &Ir, keep: Option<&[bool]>, dedup: bool) -> CResult<Ir> {
    let mut b = Builder::new(ir, dedup);
    for (i, d) in ir.decls.iter().enumerate() {
        if keep.is_none_or(|k| k[i]) {
            b.decl(d)?;
        }
    }
    Ok(b.out)
}

// ============================================================================
// Pass 1: reachability slicing
// ============================================================================

/// Slicing summary.
#[derive(Clone, Debug, Default)]
pub struct SliceInfo {
    pub roots: Vec<String>,
    pub kept_decls: usize,
    pub dropped_decls: usize,
    pub external_refs: usize,
    pub support_roots: Vec<String>,
}

/// Terminal declarations: those no *other* declaration references.
pub fn auto_roots(ir: &Ir) -> CResult<Vec<String>> {
    let (by_id, _) = ir.decl_index()?;
    let mut referenced = vec![false; ir.decls.len()];
    let mut stamp = vec![usize::MAX; ir.exprs.len()];
    for (d, decl) in ir.decls.iter().enumerate() {
        let mut st = decl.expr_refs()?;
        while let Some(x) = st.pop() {
            if stamp[x as usize] == d {
                continue;
            }
            stamp[x as usize] = d;
            let node = &ir.exprs[x as usize];
            if let ExprN::Const(n, _) | ExprN::Proj(n, _, _) = node {
                if let Some(&o) = by_id.get(n) {
                    if o != d {
                        referenced[o] = true;
                    }
                }
            }
            st.extend(node.children());
        }
    }
    let mut out = Vec::new();
    for (i, d) in ir.decls.iter().enumerate() {
        if !referenced[i] {
            let n = d.declared()?[0];
            out.push(ir.name_string(n));
        }
    }
    Ok(out)
}

/// Compute the set of declarations reachable from `roots`.
pub fn slice_keep(ir: &Ir, roots: &[String]) -> CResult<(Vec<bool>, SliceInfo)> {
    let (by_id, by_str) = ir.decl_index()?;
    let mut keep = vec![false; ir.decls.len()];
    let mut work: Vec<usize> = Vec::new();
    for r in roots {
        let &d = by_str.get(r).ok_or_else(|| format!("root '{}' not declared in the export", r))?;
        work.push(d);
    }
    let mut seen = vec![false; ir.exprs.len()];
    let mut ext: HashSet<u32> = HashSet::new();
    let (mut has_nat, mut has_str, mut quot) = (false, false, false);
    let (mut nat_done, mut str_done) = (false, false);
    let mut support: Vec<String> = Vec::new();
    loop {
        while let Some(d) = work.pop() {
            if keep[d] {
                continue;
            }
            keep[d] = true;
            if ir.decls[d].kind == DeclKind::Quot && !quot {
                quot = true;
                for (j, dj) in ir.decls.iter().enumerate() {
                    if dj.kind == DeclKind::Quot {
                        work.push(j);
                    }
                }
                if let Some(&e) = by_str.get("Eq") {
                    work.push(e);
                    support.push("Eq".into());
                }
            }
            let mut st = ir.decls[d].expr_refs()?;
            while let Some(x) = st.pop() {
                if seen[x as usize] {
                    continue;
                }
                seen[x as usize] = true;
                let node = &ir.exprs[x as usize];
                match node {
                    ExprN::Const(n, _) | ExprN::Proj(n, _, _) => match by_id.get(n) {
                        Some(&o) => work.push(o),
                        None => {
                            ext.insert(*n);
                        }
                    },
                    ExprN::NatLit(_) => has_nat = true,
                    ExprN::StrLit(_) => has_str = true,
                    _ => {}
                }
                st.extend(node.children());
            }
        }
        let mut more = false;
        if has_nat && !nat_done {
            nat_done = true;
            if let Some(&n) = by_str.get("Nat") {
                work.push(n);
                support.push("Nat".into());
                more = true;
            }
        }
        if has_str && !str_done {
            str_done = true;
            for s in ["String", "Char", "List", "String.ofList", "Char.ofNat"] {
                if let Some(&n) = by_str.get(s) {
                    work.push(n);
                    support.push(s.into());
                    more = true;
                }
            }
        }
        if !more && work.is_empty() {
            break;
        }
    }
    let kept = keep.iter().filter(|&&k| k).count();
    let info = SliceInfo {
        roots: roots.to_vec(),
        kept_decls: kept,
        dropped_decls: ir.decls.len() - kept,
        external_refs: ext.len(),
        support_roots: support,
    };
    Ok((keep, info))
}

/// Pass 1: exact reachability slicing (no sharing changes: pure pruning).
pub fn pass1(ir: &Ir, roots: &[String]) -> CResult<(Ir, SliceInfo)> {
    let (keep, info) = slice_keep(ir, roots)?;
    Ok((rebuild(ir, Some(&keep), false)?, info))
}

/// Pass 2: global hash-consed DAG deduplication with dense renumbering.
pub fn pass2(ir: &Ir) -> CResult<Ir> {
    rebuild(ir, None, true)
}

// ============================================================================
// Pass 3: proof-preserving beta / zeta / identity-wrapper reduction
// ============================================================================

/// Pass 3 switches.
#[derive(Clone, Copy, Debug)]
pub struct P3Opts {
    pub zeta: bool,
    pub beta: bool,
    pub wrappers: bool,
    pub strip_mdata: bool,
    pub erase_binders: bool,
}

impl Default for P3Opts {
    fn default() -> Self {
        P3Opts { zeta: true, beta: true, wrappers: true, strip_mdata: true, erase_binders: true }
    }
}

/// Pass 3 rewrite counters.
#[derive(Clone, Debug, Default)]
pub struct P3Stats {
    pub zeta_unused_let: usize,
    pub beta_const: usize,
    pub beta_id: usize,
    pub beta_atomic: usize,
    pub id_wrapper: usize,
    pub eq_mpr_refl: usize,
    pub eq_mp_refl: usize,
    pub cast_refl: usize,
    pub mdata_stripped: usize,
    pub binders_erased: usize,
    pub theorem_values_changed: usize,
    pub wrappers_enabled: Vec<String>,
}

#[derive(Clone, Copy, Default)]
struct Known {
    id: Option<u32>,
    eq_mpr: Option<u32>,
    eq_mp: Option<u32>,
    cast: Option<u32>,
    eq_refl: Option<u32>,
    rfl: Option<u32>,
}

fn strip_mdata(ir: &Ir, mut e: u32) -> u32 {
    while let ExprN::MData(_, x) = &ir.exprs[e as usize] {
        e = *x;
    }
    e
}

fn count_pis(ir: &Ir, mut e: u32) -> usize {
    let mut n = 0;
    loop {
        e = strip_mdata(ir, e);
        match &ir.exprs[e as usize] {
            ExprN::Pi(_, _, b, _) => {
                n += 1;
                e = *b;
            }
            _ => return n,
        }
    }
}

fn id_shape_ok(ir: &Ir, d: &Decl) -> Option<bool> {
    let v = strip_mdata(ir, d.val()?);
    if let ExprN::Lam(_, t, b, _) = &ir.exprs[v as usize] {
        let lp = *d.lps().first()?;
        let t_ok = matches!(&ir.exprs[*t as usize], ExprN::Sort(l) if ir.levels[*l as usize] == LevelN::Param(lp));
        if let ExprN::Lam(_, t2, b2, _) = &ir.exprs[*b as usize] {
            let ok2 = ir.exprs[*t2 as usize] == ExprN::BVar(0) && ir.exprs[*b2 as usize] == ExprN::BVar(0);
            return Some(t_ok && ok2);
        }
    }
    Some(false)
}

/// Identify `id`, `Eq.mpr`, `Eq.mp`, `cast`, `Eq.refl`, `rfl` and check their
/// shapes (fail-closed: anything unexpected disables the corresponding rule).
fn find_known(ir: &Ir) -> CResult<Known> {
    let (_, by_str) = ir.decl_index()?;
    let mut k = Known::default();
    let def_with = |name: &str, lps: usize, arity: usize| -> Option<u32> {
        let &d = by_str.get(name)?;
        let decl = &ir.decls[d];
        if decl.kind != DeclKind::Def || decl.lps().len() != lps || count_pis(ir, decl.ty()?) != arity {
            return None;
        }
        decl.body.get("name").and_then(|v| v.as_u64()).map(|x| x as u32)
    };
    // `id.{u} : {α : Sort u} → α → α := fun α a => a`
    if let Some(n) = def_with("id", 1, 2) {
        let d = &ir.decls[by_str["id"]];
        let ok = id_shape_ok(ir, d).unwrap_or(false);
        if ok {
            k.id = Some(n);
        }
    }
    k.eq_mpr = def_with("Eq.mpr", 1, 4);
    k.eq_mp = def_with("Eq.mp", 1, 4);
    k.cast = def_with("cast", 1, 4);
    k.rfl = def_with("rfl", 1, 2);
    if let Some(&d) = by_str.get("Eq.refl") {
        let decl = &ir.decls[d];
        let is_eq_ctor = decl.kind == DeclKind::Inductive
            && decl
                .body
                .get("types")
                .and_then(|t| t.as_arr())
                .and_then(|a| a.first())
                .and_then(|t| t.get("name"))
                .and_then(|v| v.as_u64())
                .is_some_and(|n| ir.name_string(n as u32) == "Eq");
        if is_eq_ctor {
            if let Some((n, _)) = decl.typed_names()?.into_iter().find(|(n, _)| ir.name_string(*n) == "Eq.refl") {
                k.eq_refl = Some(n);
            }
        }
    }
    Ok(k)
}

struct P3<'a> {
    b: Builder<'a>,
    opts: P3Opts,
    st: P3Stats,
    known: Known,
    memo: HashMap<u32, u32>,
    rng: Vec<u32>,
    uses_m: HashMap<(u32, u64), bool>,
    shift_m: HashMap<(u32, u64), u32>,
    inst_m: HashMap<(u32, u64, u32), u32>,
}

impl P3<'_> {
    fn node(&self, e: u32) -> &ExprN {
        &self.b.out.exprs[e as usize]
    }
    fn known_new(&self, src: Option<u32>) -> Option<u32> {
        let s = src?;
        let n = self.b.nm[s as usize];
        if n == UNSET {
            None
        } else {
            Some(n)
        }
    }
    fn is_const(&self, e: u32, which: Option<u32>) -> bool {
        match (self.node(e), self.known_new(which)) {
            (ExprN::Const(n, _), Some(k)) => *n == k,
            _ => false,
        }
    }
    /// Loose bound-variable range (like Lean's `looseBVarRange`), new space.
    fn range(&mut self, e: u32) -> u64 {
        if (e as usize) >= self.rng.len() {
            self.rng.resize(self.b.out.exprs.len().max(e as usize + 1), UNSET);
        }
        if self.rng[e as usize] != UNSET {
            return self.rng[e as usize] as u64;
        }
        let node = self.node(e).clone();
        let r: u64 = match node {
            ExprN::BVar(k) => k.saturating_add(1),
            ExprN::App(f, a) => self.range(f).max(self.range(a)),
            ExprN::Lam(_, t, b, _) | ExprN::Pi(_, t, b, _) => self.range(t).max(self.range(b).saturating_sub(1)),
            ExprN::Let(_, t, v, b, _) => self.range(t).max(self.range(v)).max(self.range(b).saturating_sub(1)),
            ExprN::Proj(_, _, s) | ExprN::MData(_, s) => self.range(s),
            _ => 0,
        };
        // Ranges beyond u32 are clamped (never smaller than the truth).
        self.rng[e as usize] = r.min((UNSET - 1) as u64) as u32;
        r
    }
    fn uses(&mut self, e: u32, k: u64) -> bool {
        if self.range(e) <= k {
            return false;
        }
        if let Some(&r) = self.uses_m.get(&(e, k)) {
            return r;
        }
        let node = self.node(e).clone();
        let r = match node {
            ExprN::BVar(i) => i == k,
            ExprN::App(f, a) => self.uses(f, k) || self.uses(a, k),
            ExprN::Lam(_, t, b, _) | ExprN::Pi(_, t, b, _) => self.uses(t, k) || self.uses(b, k + 1),
            ExprN::Let(_, t, v, b, _) => self.uses(t, k) || self.uses(v, k) || self.uses(b, k + 1),
            ExprN::Proj(_, _, s) | ExprN::MData(_, s) => self.uses(s, k),
            _ => false,
        };
        self.uses_m.insert((e, k), r);
        r
    }
    /// Remove binder `d` (which must be unused): bvars `> d` drop by one.
    fn shift_down(&mut self, e: u32, d: u64) -> u32 {
        if self.range(e) <= d {
            return e;
        }
        if let Some(&r) = self.shift_m.get(&(e, d)) {
            return r;
        }
        let node = self.node(e).clone();
        let new = match node {
            ExprN::BVar(i) => ExprN::BVar(if i > d { i - 1 } else { i }),
            ExprN::App(f, a) => {
                let f = self.shift_down(f, d);
                ExprN::App(f, self.shift_down(a, d))
            }
            ExprN::Lam(n, t, b, bi) => {
                let t = self.shift_down(t, d);
                ExprN::Lam(n, t, self.shift_down(b, d + 1), bi)
            }
            ExprN::Pi(n, t, b, bi) => {
                let t = self.shift_down(t, d);
                ExprN::Pi(n, t, self.shift_down(b, d + 1), bi)
            }
            ExprN::Let(n, t, v, b, nd) => {
                let t = self.shift_down(t, d);
                let v = self.shift_down(v, d);
                ExprN::Let(n, t, v, self.shift_down(b, d + 1), nd)
            }
            ExprN::Proj(n, i, s) => ExprN::Proj(n, i, self.shift_down(s, d)),
            ExprN::MData(m, s) => ExprN::MData(m, self.shift_down(s, d)),
            other => other,
        };
        let r = self.b.push_expr(new);
        self.shift_m.insert((e, d), r);
        r
    }
    /// `e[bvar d := arg]` for an *atomic* `arg` (bvar or closed leaf).
    fn instantiate(&mut self, e: u32, d: u64, arg: u32) -> Option<u32> {
        if self.range(e) <= d {
            return Some(e);
        }
        if let Some(&r) = self.inst_m.get(&(e, d, arg)) {
            return Some(r);
        }
        let node = self.node(e).clone();
        let new = match node {
            ExprN::BVar(i) => match i.cmp(&d) {
                std::cmp::Ordering::Equal => match self.node(arg).clone() {
                    ExprN::BVar(k) => ExprN::BVar(k.checked_add(d)?),
                    _ => {
                        self.inst_m.insert((e, d, arg), arg);
                        return Some(arg);
                    }
                },
                std::cmp::Ordering::Greater => ExprN::BVar(i - 1),
                std::cmp::Ordering::Less => ExprN::BVar(i),
            },
            ExprN::App(f, a) => {
                let f = self.instantiate(f, d, arg)?;
                ExprN::App(f, self.instantiate(a, d, arg)?)
            }
            ExprN::Lam(n, t, b, bi) => {
                let t = self.instantiate(t, d, arg)?;
                ExprN::Lam(n, t, self.instantiate(b, d + 1, arg)?, bi)
            }
            ExprN::Pi(n, t, b, bi) => {
                let t = self.instantiate(t, d, arg)?;
                ExprN::Pi(n, t, self.instantiate(b, d + 1, arg)?, bi)
            }
            ExprN::Let(n, t, v, b, nd) => {
                let t = self.instantiate(t, d, arg)?;
                let v = self.instantiate(v, d, arg)?;
                ExprN::Let(n, t, v, self.instantiate(b, d + 1, arg)?, nd)
            }
            ExprN::Proj(n, i, s) => ExprN::Proj(n, i, self.instantiate(s, d, arg)?),
            ExprN::MData(m, s) => ExprN::MData(m, self.instantiate(s, d, arg)?),
            other => other,
        };
        let r = self.b.push_expr(new);
        self.inst_m.insert((e, d, arg), r);
        Some(r)
    }
    fn is_atomic(&self, e: u32) -> bool {
        matches!(self.node(e), ExprN::BVar(_) | ExprN::Const(..) | ExprN::Sort(_) | ExprN::NatLit(_) | ExprN::StrLit(_))
    }
    /// Spine `head a1 .. an` (new space), up to `max` args.
    fn spine(&self, mut e: u32, max: usize) -> (u32, Vec<u32>) {
        let mut args = Vec::new();
        while let ExprN::App(f, a) = self.node(e) {
            if args.len() >= max {
                break;
            }
            args.push(*a);
            e = *f;
        }
        args.reverse();
        (e, args)
    }
    fn is_refl_proof(&self, h: u32) -> bool {
        let (hd, args) = self.spine(h, 3);
        args.len() == 2 && (self.is_const(hd, self.known.eq_refl) || self.is_const(hd, self.known.rfl))
    }
    fn mk_app(&mut self, f: u32, a: u32) -> u32 {
        if self.opts.beta {
            if let ExprN::Lam(_, _, body, _) = self.node(f).clone() {
                if *self.node(body) == ExprN::BVar(0) {
                    self.st.beta_id += 1;
                    return a;
                }
                if !self.uses(body, 0) {
                    self.st.beta_const += 1;
                    return self.shift_down(body, 0);
                }
                if self.is_atomic(a) {
                    if let Some(r) = self.instantiate(body, 0, a) {
                        self.st.beta_atomic += 1;
                        return r;
                    }
                }
            }
        }
        if self.opts.wrappers {
            // `@id α a` -> `a`
            if let ExprN::App(hd, _) = self.node(f).clone() {
                if self.is_const(hd, self.known.id) {
                    self.st.id_wrapper += 1;
                    return a;
                }
            }
            // `@Eq.mpr α β h b`, `@Eq.mp α β h b`, `@cast α β h b` with `h` reflexivity.
            let (hd, args) = self.spine(f, 3);
            if args.len() == 3 && self.is_refl_proof(args[2]) {
                if self.is_const(hd, self.known.eq_mpr) {
                    self.st.eq_mpr_refl += 1;
                    return a;
                }
                if self.is_const(hd, self.known.eq_mp) {
                    self.st.eq_mp_refl += 1;
                    return a;
                }
                if self.is_const(hd, self.known.cast) {
                    self.st.cast_refl += 1;
                    return a;
                }
            }
        }
        self.b.push_expr(ExprN::App(f, a))
    }
    fn rw(&mut self, s: u32) -> u32 {
        if let Some(&r) = self.memo.get(&s) {
            return r;
        }
        let src = self.b.src;
        let r = match &src.exprs[s as usize] {
            ExprN::MData(d, x) => {
                if self.opts.strip_mdata {
                    self.st.mdata_stripped += 1;
                    self.rw(*x)
                } else {
                    let x = self.rw(*x);
                    self.b.push_expr(ExprN::MData(d.clone(), x))
                }
            }
            ExprN::App(f, a) => {
                let f = self.rw(*f);
                let a = self.rw(*a);
                self.mk_app(f, a)
            }
            ExprN::Lam(n, t, bd, bi) | ExprN::Pi(n, t, bd, bi) => {
                let is_lam = matches!(src.exprs[s as usize], ExprN::Lam(..));
                let t = self.rw(*t);
                let bd = self.rw(*bd);
                let (nn, nbi) = if self.opts.erase_binders {
                    if *n != 0 || *bi != Bi::Default {
                        self.st.binders_erased += 1;
                    }
                    (0, Bi::Default)
                } else {
                    (self.b.name(*n), *bi)
                };
                self.b.push_expr(if is_lam { ExprN::Lam(nn, t, bd, nbi) } else { ExprN::Pi(nn, t, bd, nbi) })
            }
            ExprN::Let(n, t, v, bd, nd) => {
                let t2 = self.rw(*t);
                let bd2 = self.rw(*bd);
                if self.opts.zeta && !self.uses(bd2, 0) {
                    self.st.zeta_unused_let += 1;
                    self.shift_down(bd2, 0)
                } else {
                    let v2 = self.rw(*v);
                    let (nn, nd2) = if self.opts.erase_binders {
                        if *n != 0 {
                            self.st.binders_erased += 1;
                        }
                        (0, *nd)
                    } else {
                        (self.b.name(*n), *nd)
                    };
                    self.b.push_expr(ExprN::Let(nn, t2, v2, bd2, nd2))
                }
            }
            ExprN::Proj(n, i, x) => {
                let x = self.rw(*x);
                let n = self.b.name(*n);
                self.b.push_expr(ExprN::Proj(n, *i, x))
            }
            _ => self.b.expr(s),
        };
        self.memo.insert(s, r);
        r
    }
}

/// Pass 3: rewrite theorem values only; everything else is copied verbatim.
pub fn pass3(ir: &Ir, opts: P3Opts) -> CResult<(Ir, P3Stats)> {
    let known = find_known(ir)?;
    let mut p = P3 {
        b: Builder::new(ir, true),
        opts,
        st: P3Stats::default(),
        known,
        memo: HashMap::new(),
        rng: Vec::new(),
        uses_m: HashMap::new(),
        shift_m: HashMap::new(),
        inst_m: HashMap::new(),
    };
    for (nm, k) in [
        ("id", known.id),
        ("Eq.mpr", known.eq_mpr),
        ("Eq.mp", known.eq_mp),
        ("cast", known.cast),
        ("Eq.refl", known.eq_refl),
        ("rfl", known.rfl),
    ] {
        if k.is_some() {
            p.st.wrappers_enabled.push(nm.to_string());
        }
    }
    // Intern well-known names first so `known_new` resolves even before use.
    for k in [known.id, known.eq_mpr, known.eq_mp, known.cast, known.eq_refl, known.rfl].into_iter().flatten() {
        p.b.name(k);
    }
    for d in &ir.decls {
        if d.kind == DeclKind::Thm {
            let body = map_body(&d.body, &mut |key, k, x| {
                Ok(match (key, k) {
                    ("value", RefKind::Expr) => p.rw(x as u32),
                    (_, RefKind::Name) => p.b.name(x as u32),
                    (_, RefKind::Expr) => p.b.expr(x as u32),
                } as u64)
            })?;
            p.b.out.decls.push(Decl { kind: d.kind, body });
        } else {
            p.b.decl(d)?;
        }
    }
    let st = p.st;
    // Garbage collection: keep only nodes reachable from the declarations.
    let out = rebuild(&p.b.out, None, true)?;
    Ok((out, st))
}

// ============================================================================
// Structural keys (exact / alpha-modulo-binders)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum KL {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
    Pos(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum KN {
    BVar(u64),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(u32, u32, u32, u8),
    Pi(u32, u32, u32, u8),
    Let(u32, u32, u32, u32, u8),
    Proj(u32, u64, u32),
    MData(u32, u32),
    Nat(String),
    Str(String),
}

/// Shared hash-cons table of structural keys (comparable across IRs).
#[derive(Default)]
pub struct KeyTable {
    strs: HashMap<String, u32>,
    lv: HashMap<KL, u32>,
    ex: HashMap<KN, u32>,
}

impl KeyTable {
    fn s(&mut self, s: String) -> u32 {
        let n = self.strs.len() as u32;
        *self.strs.entry(s).or_insert(n)
    }
    fn l(&mut self, k: KL) -> u32 {
        let n = self.lv.len() as u32;
        *self.lv.entry(k).or_insert(n)
    }
    fn e(&mut self, k: KN) -> u32 {
        let n = self.ex.len() as u32;
        *self.ex.entry(k).or_insert(n)
    }
}

/// Per-IR keying session.
pub struct Keyer<'a> {
    ir: &'a Ir,
    exact: bool,
    name_memo: Vec<u32>,
}

impl<'a> Keyer<'a> {
    /// `exact = true`: binder names / info / mdata / level param names all
    /// matter. `exact = false`: alpha-equivalence with positional universes.
    pub fn new(ir: &'a Ir, exact: bool) -> Keyer<'a> {
        Keyer { ir, exact, name_memo: vec![UNSET; ir.names.len()] }
    }
    fn name(&mut self, t: &mut KeyTable, n: u32) -> u32 {
        if self.name_memo[n as usize] == UNSET {
            self.name_memo[n as usize] = t.s(self.ir.name_string(n));
        }
        self.name_memo[n as usize]
    }
    fn level(&mut self, t: &mut KeyTable, l: u32, lps: &[u32], memo: &mut HashMap<u32, u32>) -> u32 {
        if let Some(&k) = memo.get(&l) {
            return k;
        }
        let k = match self.ir.levels[l as usize] {
            LevelN::Zero => KL::Zero,
            LevelN::Succ(a) => KL::Succ(self.level(t, a, lps, memo)),
            LevelN::Max(a, b) => {
                let a = self.level(t, a, lps, memo);
                KL::Max(a, self.level(t, b, lps, memo))
            }
            LevelN::IMax(a, b) => {
                let a = self.level(t, a, lps, memo);
                KL::IMax(a, self.level(t, b, lps, memo))
            }
            LevelN::Param(n) => match (self.exact, lps.iter().position(|&x| x == n)) {
                (false, Some(i)) => KL::Pos(i as u32),
                _ => KL::Param(self.name(t, n)),
            },
        };
        let r = t.l(k);
        memo.insert(l, r);
        r
    }
    /// Structural key of an expression.
    pub fn expr(&mut self, t: &mut KeyTable, e: u32, lps: &[u32], memo: &mut HashMap<u32, u32>, lmemo: &mut HashMap<u32, u32>) -> u32 {
        if let Some(&k) = memo.get(&e) {
            return k;
        }
        let ir = self.ir;
        let k = match &ir.exprs[e as usize] {
            ExprN::BVar(i) => KN::BVar(*i),
            ExprN::Sort(l) => KN::Sort(self.level(t, *l, lps, lmemo)),
            ExprN::Const(n, us) => {
                let n = self.name(t, *n);
                KN::Const(n, us.iter().map(|&u| self.level(t, u, lps, lmemo)).collect())
            }
            ExprN::App(f, a) => {
                let f = self.expr(t, *f, lps, memo, lmemo);
                KN::App(f, self.expr(t, *a, lps, memo, lmemo))
            }
            ExprN::Lam(n, ty, b, bi) | ExprN::Pi(n, ty, b, bi) => {
                let ty = self.expr(t, *ty, lps, memo, lmemo);
                let b = self.expr(t, *b, lps, memo, lmemo);
                let (nk, bk) = if self.exact { (self.name(t, *n), bi.code()) } else { (UNSET, 0) };
                if matches!(ir.exprs[e as usize], ExprN::Lam(..)) {
                    KN::Lam(nk, ty, b, bk)
                } else {
                    KN::Pi(nk, ty, b, bk)
                }
            }
            ExprN::Let(n, ty, v, b, nd) => {
                let ty = self.expr(t, *ty, lps, memo, lmemo);
                let v = self.expr(t, *v, lps, memo, lmemo);
                let b = self.expr(t, *b, lps, memo, lmemo);
                let (nk, ndk) = if self.exact {
                    (self.name(t, *n), match nd { None => 0, Some(false) => 1, Some(true) => 2 })
                } else {
                    (UNSET, 0)
                };
                KN::Let(nk, ty, v, b, ndk)
            }
            ExprN::Proj(n, i, s) => {
                let n = self.name(t, *n);
                KN::Proj(n, *i, self.expr(t, *s, lps, memo, lmemo))
            }
            ExprN::MData(d, s) => {
                let inner = self.expr(t, *s, lps, memo, lmemo);
                if !self.exact {
                    memo.insert(e, inner);
                    return inner;
                }
                let mut ds = String::new();
                write_json(&mut ds, d);
                KN::MData(t.s(ds), inner)
            }
            ExprN::NatLit(v) => KN::Nat(v.clone()),
            ExprN::StrLit(v) => KN::Str(v.clone()),
        };
        let r = t.e(k);
        memo.insert(e, r);
        r
    }
    /// Key of a whole declaration record (names as strings, exprs as keys).
    /// When `skip_value`, the `value` field is replaced by `null`.
    pub fn record(&mut self, t: &mut KeyTable, d: &Decl, skip_value: bool) -> CResult<J> {
        let mut memo = HashMap::new();
        let mut lmemo = HashMap::new();
        let lps: Vec<u32> = Vec::new();
        map_body_j(&d.body, &mut |key, k, x| {
            Ok(match k {
                RefKind::Name => J::Str(self.ir.name_string(x as u32)),
                RefKind::Expr => {
                    if skip_value && key == "value" {
                        J::Null
                    } else {
                        J::Int(self.expr(t, x as u32, &lps, &mut memo, &mut lmemo) as i64)
                    }
                }
            })
        })
    }
}

// ============================================================================
// Pass 4: Prop proof-irrelevance deduplication
// ============================================================================

/// Pass 4 counters.
#[derive(Clone, Debug, Default)]
pub struct P4Stats {
    pub prop_theorems: usize,
    pub duplicate_classes: usize,
    pub theorems_merged: usize,
    pub roots_aliased: usize,
    pub witness_swaps: usize,
    pub refs_redirected: usize,
    pub subterms_replaced_by_thm: usize,
    pub subterms_deduped: usize,
    pub decls_dropped_after_reslice: usize,
}

/// Sound syntactic `Prop` test: after stripping `∀` binders, the statement
/// body is `h a1 .. an` where the (checked) type of `h` has at least `n`
/// leading `∀`s ending in literally `Sort 0`. Anything else returns `false`.
pub fn is_prop_type(ir: &Ir, ty: u32, cty: &HashMap<u32, u32>) -> bool {
    let mut ctx: Vec<u32> = Vec::new();
    let mut e = ty;
    loop {
        e = strip_mdata(ir, e);
        match &ir.exprs[e as usize] {
            ExprN::Pi(_, t, b, _) => {
                ctx.push(*t);
                e = *b;
            }
            _ => break,
        }
    }
    let mut nargs = 0usize;
    loop {
        e = strip_mdata(ir, e);
        match &ir.exprs[e as usize] {
            ExprN::App(f, _) => {
                nargs += 1;
                e = *f;
            }
            _ => break,
        }
    }
    let head_ty = match &ir.exprs[e as usize] {
        ExprN::Const(n, _) => match cty.get(n) {
            Some(&t) => t,
            None => return false,
        },
        ExprN::BVar(i) => {
            let i = *i as usize;
            if i >= ctx.len() {
                return false;
            }
            ctx[ctx.len() - 1 - i]
        }
        _ => return false,
    };
    let mut t = head_ty;
    for _ in 0..nargs {
        t = strip_mdata(ir, t);
        match &ir.exprs[t as usize] {
            ExprN::Pi(_, _, b, _) => t = *b,
            _ => return false,
        }
    }
    t = strip_mdata(ir, t);
    matches!(&ir.exprs[t as usize], ExprN::Sort(l) if ir.levels[*l as usize] == LevelN::Zero)
}

fn dag_size(ir: &Ir, root: u32) -> usize {
    let mut seen: HashSet<u32> = HashSet::new();
    let mut st = vec![root];
    while let Some(x) = st.pop() {
        if seen.insert(x) {
            st.extend(ir.exprs[x as usize].children());
        }
    }
    seen.len()
}

fn const_refs(ir: &Ir, root: u32) -> HashSet<u32> {
    let mut seen: HashSet<u32> = HashSet::new();
    let mut out = HashSet::new();
    let mut st = vec![root];
    while let Some(x) = st.pop() {
        if seen.insert(x) {
            let n = &ir.exprs[x as usize];
            if let ExprN::Const(c, _) | ExprN::Proj(c, _, _) = n {
                out.insert(*c);
            }
            st.extend(n.children());
        }
    }
    out
}

struct Redirector<'a, 'b> {
    b: &'b mut Builder<'a>,
    redirect: &'b HashMap<u32, u32>,
    memo: HashMap<u32, u32>,
    count: usize,
}

impl Redirector<'_, '_> {
    fn rd(&mut self, s: u32) -> u32 {
        if let Some(&r) = self.memo.get(&s) {
            return r;
        }
        let src = self.b.src;
        let r = match &src.exprs[s as usize] {
            ExprN::Const(n, us) => match self.redirect.get(n) {
                Some(&tgt) => {
                    self.count += 1;
                    let nn = self.b.name(tgt);
                    let us2: Vec<u32> = us.iter().map(|&u| self.b.level(u)).collect();
                    self.b.push_expr(ExprN::Const(nn, us2))
                }
                None => self.b.expr(s),
            },
            ExprN::App(f, a) => {
                let f = self.rd(*f);
                let a = self.rd(*a);
                self.b.push_expr(ExprN::App(f, a))
            }
            ExprN::Lam(n, t, bd, bi) | ExprN::Pi(n, t, bd, bi) => {
                let is_lam = matches!(src.exprs[s as usize], ExprN::Lam(..));
                let t = self.rd(*t);
                let bd = self.rd(*bd);
                let n = self.b.name(*n);
                self.b.push_expr(if is_lam { ExprN::Lam(n, t, bd, *bi) } else { ExprN::Pi(n, t, bd, *bi) })
            }
            ExprN::Let(n, t, v, bd, nd) => {
                let t = self.rd(*t);
                let v = self.rd(*v);
                let bd = self.rd(*bd);
                let n = self.b.name(*n);
                self.b.push_expr(ExprN::Let(n, t, v, bd, *nd))
            }
            ExprN::Proj(n, i, x) => {
                let x = self.rd(*x);
                let n = self.b.name(*n);
                self.b.push_expr(ExprN::Proj(n, *i, x))
            }
            ExprN::MData(d, x) => {
                let x = self.rd(*x);
                self.b.push_expr(ExprN::MData(d.clone(), x))
            }
            _ => self.b.expr(s),
        };
        self.memo.insert(s, r);
        r
    }
}

/// Pass 4: merge alpha-equivalent `Prop` theorems, redirect proof references,
/// then re-slice from `roots`.
pub fn pass4(ir: &Ir, roots: &[String]) -> CResult<(Ir, P4Stats)> {
    let (by_id, by_str) = ir.decl_index()?;
    let mut cty: HashMap<u32, u32> = HashMap::new();
    for d in &ir.decls {
        for (n, t) in d.typed_names()? {
            cty.insert(n, t);
        }
    }
    let mut root_set: HashSet<usize> = HashSet::new();
    for r in roots {
        root_set.insert(*by_str.get(r).ok_or_else(|| format!("root '{}' not declared", r))?);
    }
    let mut st = P4Stats::default();
    let mut table = KeyTable::default();
    let mut keyer = Keyer::new(ir, false);
    let mut groups: HashMap<(u32, usize), Vec<usize>> = HashMap::new();
    let mut order: Vec<(u32, usize)> = Vec::new();
    for (i, d) in ir.decls.iter().enumerate() {
        if d.kind != DeclKind::Thm {
            continue;
        }
        let ty = d.ty().ok_or("theorem without type")?;
        if !is_prop_type(ir, ty, &cty) {
            continue;
        }
        st.prop_theorems += 1;
        let lps = d.lps();
        let k = keyer.expr(&mut table, ty, &lps, &mut HashMap::new(), &mut HashMap::new());
        let g = groups.entry((k, lps.len())).or_default();
        if g.is_empty() {
            order.push((k, lps.len()));
        }
        g.push(i);
    }
    let name_of = |i: usize| -> u32 { ir.decls[i].body.get("name").and_then(|v| v.as_u64()).unwrap_or(0) as u32 };
    let mut redirect: HashMap<u32, u32> = HashMap::new();
    for key in &order {
        let g = &groups[key];
        if g.len() < 2 {
            continue;
        }
        st.duplicate_classes += 1;
        for &m in &g[1..] {
            redirect.insert(name_of(m), name_of(g[0]));
            st.theorems_merged += 1;
        }
    }
    // Smallest-witness donation (only when universe parameter lists coincide
    // and every reference of the donor resolves strictly before the rep).
    let mut donor: HashMap<usize, usize> = HashMap::new();
    for key in &order {
        let g = &groups[key];
        if g.len() < 2 {
            continue;
        }
        let rep = g[0];
        let mut best = rep;
        let mut best_sz = dag_size(ir, ir.decls[rep].val().ok_or("theorem without value")?);
        for &m in &g[1..] {
            let sz = dag_size(ir, ir.decls[m].val().ok_or("theorem without value")?);
            if sz < best_sz {
                best = m;
                best_sz = sz;
            }
        }
        if best == rep || ir.decls[best].lps() != ir.decls[rep].lps() {
            continue;
        }
        let refs = const_refs(ir, ir.decls[best].val().unwrap_or(0));
        let ok = refs.iter().all(|c| {
            let c2 = redirect.get(c).copied().unwrap_or(*c);
            match by_id.get(&c2) {
                Some(&pos) => pos < rep,
                None => false,
            }
        });
        if ok {
            donor.insert(rep, best);
            st.witness_swaps += 1;
        }
    }
    let mut b = Builder::new(ir, true);
    let mut red_memo: HashMap<u32, u32> = HashMap::new();
    for (i, d) in ir.decls.iter().enumerate() {
        if d.kind != DeclKind::Thm {
            b.decl(d)?;
            continue;
        }
        let self_name = name_of(i);
        let alias = if root_set.contains(&i) { redirect.get(&self_name).copied() } else { None };
        if alias.is_some() {
            st.roots_aliased += 1;
        }
        let donor_val = donor.get(&i).and_then(|&dn| ir.decls[dn].val());
        let lps = d.lps();
        let mut count = 0usize;
        let body = map_body(&d.body, &mut |key, k, x| {
            Ok(match (key, k) {
                ("value", RefKind::Expr) => {
                    if let Some(tgt) = alias {
                        let nn = b.name(tgt);
                        let us: Vec<u32> = lps
                            .iter()
                            .map(|&lp| {
                                let lpn = b.name(lp);
                                b.push_level(LevelN::Param(lpn))
                            })
                            .collect();
                        b.push_expr(ExprN::Const(nn, us))
                    } else {
                        let v = donor_val.unwrap_or(x as u32);
                        let mut r = Redirector { b: &mut b, redirect: &redirect, memo: std::mem::take(&mut red_memo), count: 0 };
                        let out = r.rd(v);
                        count += r.count;
                        red_memo = r.memo;
                        out
                    }
                }
                (_, RefKind::Name) => b.name(x as u32),
                (_, RefKind::Expr) => b.expr(x as u32),
            } as u64)
        })?;
        st.refs_redirected += count;
        b.out.decls.push(Decl { kind: d.kind, body });
    }
    let merged = b.out;
    let (keep0, info0) = slice_keep(&merged, roots)?;
    let live = rebuild(&merged, Some(&keep0), true)?;
    let sub = pass4_subterms(&live, &mut st)?;
    let (keep, info) = slice_keep(&sub, roots)?;
    st.decls_dropped_after_reslice = info0.dropped_decls + info.dropped_decls;
    Ok((rebuild(&sub, Some(&keep), true)?, st))
}

struct PropSig {
    lps: Vec<u32>,
    num_pis: usize,
    ret_body: u32,
}

fn collect_prop_sigs(ir: &Ir) -> CResult<(HashMap<u32, u32>, HashMap<u32, PropSig>)> {
    let mut cty: HashMap<u32, u32> = HashMap::new();
    for d in &ir.decls {
        for (n, t) in d.typed_names()? {
            cty.insert(n, t);
        }
    }
    let mut sigs: HashMap<u32, PropSig> = HashMap::new();
    for d in &ir.decls {
        let lps = d.lps();
        let pairs: Vec<(u32, u32)> = match d.kind {
            DeclKind::Inductive => {
                // Include constructors only (their level params match `d.lps()`).
                let mut v = Vec::new();
                if let Some(arr) = d.body.get("ctors").and_then(|x| x.as_arr()) {
                    for o in arr {
                        if let (Some(n), Some(t)) = (
                            o.get("name").and_then(|x| x.as_u64()),
                            o.get("type").and_then(|x| x.as_u64()),
                        ) {
                            v.push((n as u32, t as u32));
                        }
                    }
                }
                v
            }
            DeclKind::Axiom | DeclKind::Thm | DeclKind::Def | DeclKind::Opaque | DeclKind::Quot => {
                d.typed_names()?
            }
        };
        for (n, ty) in pairs {
            if !is_prop_type(ir, ty, &cty) {
                continue;
            }
            let mut cur = ty;
            let mut np = 0usize;
            loop {
                cur = strip_mdata(ir, cur);
                match &ir.exprs[cur as usize] {
                    ExprN::Pi(_, _, b, _) => {
                        np += 1;
                        cur = *b;
                    }
                    _ => break,
                }
            }
            sigs.insert(n, PropSig { lps: lps.clone(), num_pis: np, ret_body: cur });
        }
    }
    Ok((cty, sigs))
}

#[allow(clippy::too_many_arguments)]
fn subst_level_key(
    ir: &Ir,
    keyer: &mut Keyer,
    t: &mut KeyTable,
    l: u32,
    sig_lps: &[u32],
    us: &[u32],
    cur_lps: &[u32],
    lmemo: &mut HashMap<u32, u32>,
) -> Option<u32> {
    let k = match ir.levels[l as usize] {
        LevelN::Zero => KL::Zero,
        LevelN::Succ(a) => KL::Succ(subst_level_key(ir, keyer, t, a, sig_lps, us, cur_lps, lmemo)?),
        LevelN::Max(a, b) => {
            let ka = subst_level_key(ir, keyer, t, a, sig_lps, us, cur_lps, lmemo)?;
            let kb = subst_level_key(ir, keyer, t, b, sig_lps, us, cur_lps, lmemo)?;
            KL::Max(ka, kb)
        }
        LevelN::IMax(a, b) => {
            let ka = subst_level_key(ir, keyer, t, a, sig_lps, us, cur_lps, lmemo)?;
            let kb = subst_level_key(ir, keyer, t, b, sig_lps, us, cur_lps, lmemo)?;
            KL::IMax(ka, kb)
        }
        LevelN::Param(p) => {
            let idx = sig_lps.iter().position(|&x| x == p)?;
            let u = *us.get(idx)?;
            return Some(keyer.level(t, u, cur_lps, lmemo));
        }
    };
    Some(t.l(k))
}

#[allow(clippy::too_many_arguments)]
fn subst_expr_key(
    ir: &Ir,
    keyer: &mut Keyer,
    t: &mut KeyTable,
    e: u32,
    depth: u64,
    sig_lps: &[u32],
    us: &[u32],
    args: &[u32],
    cur_lps: &[u32],
    ememo: &mut HashMap<u32, u32>,
    lmemo: &mut HashMap<u32, u32>,
    smemo: &mut HashMap<(u32, u64), u32>,
) -> Option<u32> {
    if depth > 512 {
        return None;
    }
    if let Some(&r) = smemo.get(&(e, depth)) {
        return Some(r);
    }
    let k = match &ir.exprs[e as usize] {
        ExprN::BVar(i) => {
            if *i < depth {
                KN::BVar(*i)
            } else {
                let rel = (*i - depth) as usize;
                if rel >= args.len() {
                    return None;
                }
                let a = args[args.len() - 1 - rel];
                let r = keyer.expr(t, a, cur_lps, ememo, lmemo);
                smemo.insert((e, depth), r);
                return Some(r);
            }
        }
        ExprN::Sort(l) => KN::Sort(subst_level_key(ir, keyer, t, *l, sig_lps, us, cur_lps, lmemo)?),
        ExprN::Const(n, cus) => {
            let nk = keyer.name(t, *n);
            let mut ks = Vec::with_capacity(cus.len());
            for &u in cus {
                ks.push(subst_level_key(ir, keyer, t, u, sig_lps, us, cur_lps, lmemo)?);
            }
            KN::Const(nk, ks)
        }
        ExprN::App(f, a) => {
            let kf = subst_expr_key(ir, keyer, t, *f, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            let ka = subst_expr_key(ir, keyer, t, *a, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            KN::App(kf, ka)
        }
        ExprN::Lam(_, ty, bd, _) => {
            let kt = subst_expr_key(ir, keyer, t, *ty, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            let kb = subst_expr_key(ir, keyer, t, *bd, depth + 1, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            KN::Lam(UNSET, kt, kb, 0)
        }
        ExprN::Pi(_, ty, bd, _) => {
            let kt = subst_expr_key(ir, keyer, t, *ty, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            let kb = subst_expr_key(ir, keyer, t, *bd, depth + 1, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            KN::Pi(UNSET, kt, kb, 0)
        }
        ExprN::Let(_, ty, v, bd, _) => {
            let kt = subst_expr_key(ir, keyer, t, *ty, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            let kv = subst_expr_key(ir, keyer, t, *v, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            let kb = subst_expr_key(ir, keyer, t, *bd, depth + 1, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            KN::Let(UNSET, kt, kv, kb, 0)
        }
        ExprN::Proj(n, idx, s) => {
            let nk = keyer.name(t, *n);
            let ks = subst_expr_key(ir, keyer, t, *s, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            KN::Proj(nk, *idx, ks)
        }
        ExprN::MData(_, s) => {
            let r = subst_expr_key(ir, keyer, t, *s, depth, sig_lps, us, args, cur_lps, ememo, lmemo, smemo)?;
            smemo.insert((e, depth), r);
            return Some(r);
        }
        ExprN::NatLit(s) => KN::Nat(s.clone()),
        ExprN::StrLit(s) => KN::Str(s.clone()),
    };
    let r = t.e(k);
    smemo.insert((e, depth), r);
    Some(r)
}

#[allow(clippy::too_many_arguments)]
fn infer_closed_prop_type_key(
    ir: &Ir,
    e: u32,
    sigs: &HashMap<u32, PropSig>,
    keyer: &mut Keyer,
    t: &mut KeyTable,
    cur_lps: &[u32],
    ememo: &mut HashMap<u32, u32>,
    lmemo: &mut HashMap<u32, u32>,
) -> Option<u32> {
    let mut cur = e;
    let mut args: Vec<u32> = Vec::new();
    loop {
        cur = strip_mdata(ir, cur);
        match &ir.exprs[cur as usize] {
            ExprN::App(f, a) => {
                args.push(*a);
                cur = *f;
            }
            _ => break,
        }
    }
    let ExprN::Const(c, us) = &ir.exprs[cur as usize] else {
        return None;
    };
    let sig = sigs.get(c)?;
    if args.len() != sig.num_pis || us.len() != sig.lps.len() {
        return None;
    }
    args.reverse();
    let mut smemo = HashMap::new();
    subst_expr_key(ir, keyer, t, sig.ret_body, 0, &sig.lps, us, &args, cur_lps, ememo, lmemo, &mut smemo)
}

struct SubtermRewriter<'a, 'b> {
    b: &'b mut Builder<'a>,
    repl_expr: &'b HashMap<u32, u32>,
    repl_thm: &'b HashMap<u32, u32>,
    memo: HashMap<u32, u32>,
}

impl SubtermRewriter<'_, '_> {
    fn rw(&mut self, s: u32) -> u32 {
        if let Some(&r) = self.memo.get(&s) {
            return r;
        }
        if let Some(&thm_name) = self.repl_thm.get(&s) {
            let nn = self.b.name(thm_name);
            let r = self.b.push_expr(ExprN::Const(nn, Vec::new()));
            self.memo.insert(s, r);
            return r;
        }
        if let Some(&w) = self.repl_expr.get(&s) {
            let r = self.rw(w);
            self.memo.insert(s, r);
            return r;
        }
        let src = self.b.src;
        let r = match &src.exprs[s as usize] {
            ExprN::App(f, a) => {
                let f = self.rw(*f);
                let a = self.rw(*a);
                self.b.push_expr(ExprN::App(f, a))
            }
            ExprN::Lam(n, t, bd, bi) | ExprN::Pi(n, t, bd, bi) => {
                let is_lam = matches!(src.exprs[s as usize], ExprN::Lam(..));
                let t = self.rw(*t);
                let bd = self.rw(*bd);
                let n = self.b.name(*n);
                self.b.push_expr(if is_lam { ExprN::Lam(n, t, bd, *bi) } else { ExprN::Pi(n, t, bd, *bi) })
            }
            ExprN::Let(n, t, v, bd, nd) => {
                let t = self.rw(*t);
                let v = self.rw(*v);
                let bd = self.rw(*bd);
                let n = self.b.name(*n);
                self.b.push_expr(ExprN::Let(n, t, v, bd, *nd))
            }
            ExprN::Proj(n, i, x) => {
                let x = self.rw(*x);
                let n = self.b.name(*n);
                self.b.push_expr(ExprN::Proj(n, *i, x))
            }
            ExprN::MData(d, x) => {
                let x = self.rw(*x);
                self.b.push_expr(ExprN::MData(d.clone(), x))
            }
            _ => self.b.expr(s),
        };
        self.memo.insert(s, r);
        r
    }
}

/// Pass 4b: closed `Prop` proof-subterm deduplication inside theorem values.
fn pass4_subterms(ir: &Ir, st: &mut P4Stats) -> CResult<Ir> {
    let (cty, sigs) = collect_prop_sigs(ir)?;
    // Bottom-up loose-bvar range & subtree weight (bounded at 1_000_000).
    let nexpr = ir.exprs.len();
    let mut range: Vec<u64> = vec![0; nexpr];
    let mut weight: Vec<u32> = vec![1; nexpr];
    for i in 0..nexpr {
        let (r, w) = match &ir.exprs[i] {
            ExprN::BVar(k) => (k.saturating_add(1), 1u32),
            ExprN::App(f, a) => (
                range[*f as usize].max(range[*a as usize]),
                1u32.saturating_add(weight[*f as usize]).saturating_add(weight[*a as usize]).min(1_000_000),
            ),
            ExprN::Lam(_, t, b, _) | ExprN::Pi(_, t, b, _) => (
                range[*t as usize].max(range[*b as usize].saturating_sub(1)),
                1u32.saturating_add(weight[*t as usize]).saturating_add(weight[*b as usize]).min(1_000_000),
            ),
            ExprN::Let(_, t, v, b, _) => (
                range[*t as usize].max(range[*v as usize]).max(range[*b as usize].saturating_sub(1)),
                1u32.saturating_add(weight[*t as usize])
                    .saturating_add(weight[*v as usize])
                    .saturating_add(weight[*b as usize])
                    .min(1_000_000),
            ),
            ExprN::Proj(_, _, s) | ExprN::MData(_, s) => {
                (range[*s as usize], 1u32.saturating_add(weight[*s as usize]).min(1_000_000))
            }
            _ => (0, 1),
        };
        range[i] = r;
        weight[i] = w;
    }

    let mut table = KeyTable::default();
    let mut keyer = Keyer::new(ir, false);
    // Earlier 0-level-param Prop theorems: type_key -> theorem name id.
    let mut global_thm: HashMap<u32, u32> = HashMap::new();
    let mut b = Builder::new(ir, true);

    for d in &ir.decls {
        if d.kind != DeclKind::Thm {
            b.decl(d)?;
            continue;
        }
        let val = d.val().ok_or("theorem without value")?;
        let lps = d.lps();
        // Collect all reachable nodes inside this theorem's value.
        let mut nodes: Vec<u32> = Vec::new();
        let mut seen: HashSet<u32> = HashSet::new();
        let mut stack = vec![val];
        while let Some(x) = stack.pop() {
            if seen.insert(x) {
                nodes.push(x);
                stack.extend(ir.exprs[x as usize].children());
            }
        }
        let mut ememo: HashMap<u32, u32> = HashMap::new();
        let mut lmemo: HashMap<u32, u32> = HashMap::new();
        // Best local witness per canonical Prop type key: (weight, expr_id).
        let mut best_local: HashMap<u32, (u32, u32)> = HashMap::new();
        let mut node_tk: Vec<(u32, u32)> = Vec::new();
        for &e in &nodes {
            if range[e as usize] != 0 {
                continue;
            }
            if let Some(tk) = infer_closed_prop_type_key(ir, e, &sigs, &mut keyer, &mut table, &lps, &mut ememo, &mut lmemo) {
                node_tk.push((e, tk));
                let cand = (weight[e as usize], e);
                best_local
                    .entry(tk)
                    .and_modify(|cur| {
                        if cand < *cur {
                            *cur = cand;
                        }
                    })
                    .or_insert(cand);
            }
        }
        let mut repl_thm: HashMap<u32, u32> = HashMap::new();
        let mut repl_expr: HashMap<u32, u32> = HashMap::new();
        for &(e, tk) in &node_tk {
            if weight[e as usize] > 1 {
                if let Some(&tname) = global_thm.get(&tk) {
                    repl_thm.insert(e, tname);
                    st.subterms_replaced_by_thm += 1;
                    continue;
                }
            }
            if let Some(&(bw, be)) = best_local.get(&tk) {
                if be != e && (bw < weight[e as usize] || (bw == weight[e as usize] && be < e)) {
                    repl_expr.insert(e, be);
                    st.subterms_deduped += 1;
                }
            }
        }
        if repl_thm.is_empty() && repl_expr.is_empty() {
            b.decl(d)?;
        } else {
            let mut rw = SubtermRewriter {
                b: &mut b,
                repl_expr: &repl_expr,
                repl_thm: &repl_thm,
                memo: HashMap::new(),
            };
            let body = map_body(&d.body, &mut |key, k, x| {
                Ok(match (key, k) {
                    ("value", RefKind::Expr) => rw.rw(x as u32),
                    (_, RefKind::Name) => rw.b.name(x as u32),
                    (_, RefKind::Expr) => rw.b.expr(x as u32),
                } as u64)
            })?;
            b.out.decls.push(Decl { kind: d.kind, body });
        }
        // Register this theorem as a 1-node witness for later theorems if 0-level-param Prop.
        if lps.is_empty() {
            if let Some(ty) = d.ty() {
                if is_prop_type(ir, ty, &cty) {
                    let tk = keyer.expr(&mut table, ty, &[], &mut HashMap::new(), &mut HashMap::new());
                    let tname = d.body.get("name").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                    global_thm.entry(tk).or_insert(tname);
                }
            }
        }
    }
    Ok(b.out)
}

// ============================================================================
// Pass 5: canonical compact binary (.zfc)
// ============================================================================

/// File magic of the canonical binary arena format, version 1.
pub const SBIRC_MAGIC: &[u8; 8] = b"SBIRC\x00\x01\x00";

fn put_uv(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

fn put_bytes(out: &mut Vec<u8>, s: &[u8]) {
    put_uv(out, s.len() as u64);
    out.extend_from_slice(s);
}

struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}

impl Rd<'_> {
    fn u8(&mut self) -> CResult<u8> {
        let v = *self.b.get(self.i).ok_or("truncated .zfc")?;
        self.i += 1;
        Ok(v)
    }
    fn uv(&mut self) -> CResult<u64> {
        let mut v: u64 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.u8()?;
            if shift == 63 && (b & 0x7e) != 0 {
                return Err("varint overflow".into());
            }
            v |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                if b == 0 && shift > 0 {
                    return Err("non-canonical (overlong) varint".into());
                }
                return Ok(v);
            }
            shift += 7;
            if shift > 63 {
                return Err("varint too long".into());
            }
        }
    }
    fn u32v(&mut self) -> CResult<u32> {
        u32::try_from(self.uv()?).map_err(|_| "id exceeds u32".to_string())
    }
    fn bytes(&mut self) -> CResult<&[u8]> {
        let n = usize::try_from(self.uv()?).map_err(|_| "length overflow".to_string())?;
        let end = self.i.checked_add(n).ok_or("length overflow")?;
        let s = self.b.get(self.i..end).ok_or("truncated .zfc string")?;
        self.i = end;
        Ok(s)
    }
    fn string(&mut self) -> CResult<String> {
        String::from_utf8(self.bytes()?.to_vec()).map_err(|_| "invalid utf8 in .zfc".into())
    }
}

fn collect_keys(j: &J, keys: &mut Vec<String>, idx: &mut HashMap<String, u32>) {
    match j {
        J::Arr(a) => a.iter().for_each(|x| collect_keys(x, keys, idx)),
        J::Obj(m) => {
            for (k, v) in m {
                if !idx.contains_key(k) {
                    idx.insert(k.clone(), keys.len() as u32);
                    keys.push(k.clone());
                }
                collect_keys(v, keys, idx);
            }
        }
        _ => {}
    }
}

fn put_j(out: &mut Vec<u8>, j: &J, idx: &HashMap<String, u32>) {
    match j {
        J::Null => out.push(0),
        J::Bool(false) => out.push(1),
        J::Bool(true) => out.push(2),
        J::Int(i) if *i >= 0 => {
            out.push(3);
            put_uv(out, *i as u64);
        }
        J::Int(i) => {
            out.push(4);
            put_uv(out, !(*i as u64));
        }
        J::Str(s) => {
            out.push(5);
            put_bytes(out, s.as_bytes());
        }
        J::Arr(a) => {
            out.push(6);
            put_uv(out, a.len() as u64);
            a.iter().for_each(|x| put_j(out, x, idx));
        }
        J::Obj(m) => {
            out.push(7);
            put_uv(out, m.len() as u64);
            for (k, v) in m {
                put_uv(out, u64::from(idx[k]));
                put_j(out, v, idx);
            }
        }
    }
}

fn get_j(r: &mut Rd, keys: &[String], depth: usize) -> CResult<J> {
    if depth > 64 {
        return Err("JSON nesting too deep in .zfc".into());
    }
    Ok(match r.u8()? {
        0 => J::Null,
        1 => J::Bool(false),
        2 => J::Bool(true),
        3 => J::Int(i64::try_from(r.uv()?).map_err(|_| "int overflow")?),
        4 => {
            let v = r.uv()?;
            if v > i64::MAX as u64 {
                return Err("int overflow".into());
            }
            J::Int(!(v as i64))
        }
        5 => J::Str(r.string()?),
        6 => {
            let n = r.uv()?;
            let mut a = Vec::new();
            for _ in 0..n {
                a.push(get_j(r, keys, depth + 1)?);
            }
            J::Arr(a)
        }
        7 => {
            let n = r.uv()?;
            let mut m: Vec<(String, J)> = Vec::new();
            for _ in 0..n {
                let k = keys.get(r.uv()? as usize).ok_or("bad key index in .zfc")?.clone();
                if m.iter().any(|(kk, _)| *kk == k) {
                    return Err("duplicate key in .zfc object".into());
                }
                let v = get_j(r, keys, depth + 1)?;
                m.push((k, v));
            }
            J::Obj(m)
        }
        t => return Err(format!("bad JSON tag {} in .zfc", t)),
    })
}

/// Encode an IR as canonical `.zfc` bytes (with SHA-256 trailer).
pub fn encode_binary(ir: &Ir) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(SBIRC_MAGIC);
    put_uv(&mut out, (ir.names.len() - 1) as u64);
    put_uv(&mut out, (ir.levels.len() - 1) as u64);
    put_uv(&mut out, ir.exprs.len() as u64);
    put_uv(&mut out, ir.decls.len() as u64);
    let mut keys = Vec::new();
    let mut idx = HashMap::new();
    if let Some(m) = &ir.meta {
        collect_keys(m, &mut keys, &mut idx);
    }
    for d in &ir.decls {
        collect_keys(&d.body, &mut keys, &mut idx);
    }
    for e in &ir.exprs {
        if let ExprN::MData(d, _) = e {
            collect_keys(d, &mut keys, &mut idx);
        }
    }
    put_uv(&mut out, keys.len() as u64);
    for k in &keys {
        put_bytes(&mut out, k.as_bytes());
    }
    match &ir.meta {
        None => out.push(0),
        Some(m) => {
            out.push(1);
            put_j(&mut out, m, &idx);
        }
    }
    for n in &ir.names[1..] {
        match n {
            NameN::Str(p, s) => {
                out.push(0);
                put_uv(&mut out, u64::from(*p));
                put_bytes(&mut out, s.as_bytes());
            }
            NameN::Num(p, i) => {
                out.push(1);
                put_uv(&mut out, u64::from(*p));
                put_uv(&mut out, *i);
            }
            NameN::Anon => out.push(2),
        }
    }
    for l in &ir.levels[1..] {
        match *l {
            LevelN::Succ(a) => {
                out.push(0);
                put_uv(&mut out, u64::from(a));
            }
            LevelN::Max(a, b) => {
                out.push(1);
                put_uv(&mut out, u64::from(a));
                put_uv(&mut out, u64::from(b));
            }
            LevelN::IMax(a, b) => {
                out.push(2);
                put_uv(&mut out, u64::from(a));
                put_uv(&mut out, u64::from(b));
            }
            LevelN::Param(n) => {
                out.push(3);
                put_uv(&mut out, u64::from(n));
            }
            LevelN::Zero => out.push(4),
        }
    }
    for (i, e) in ir.exprs.iter().enumerate() {
        let i = i as u64;
        let d = |x: u32| i - u64::from(x);
        match e {
            ExprN::BVar(k) => {
                out.push(0);
                put_uv(&mut out, *k);
            }
            ExprN::Sort(l) => {
                out.push(1);
                put_uv(&mut out, u64::from(*l));
            }
            ExprN::Const(n, us) => {
                out.push(2);
                put_uv(&mut out, u64::from(*n));
                put_uv(&mut out, us.len() as u64);
                us.iter().for_each(|&u| put_uv(&mut out, u64::from(u)));
            }
            ExprN::App(f, a) => {
                out.push(3);
                put_uv(&mut out, d(*f));
                put_uv(&mut out, d(*a));
            }
            ExprN::Lam(n, t, b, bi) | ExprN::Pi(n, t, b, bi) => {
                let base = if matches!(e, ExprN::Lam(..)) { 4 } else { 8 };
                out.push(base + bi.code());
                put_uv(&mut out, u64::from(*n));
                put_uv(&mut out, d(*t));
                put_uv(&mut out, d(*b));
            }
            ExprN::Let(n, t, v, b, nd) => {
                out.push(match nd {
                    None => 12,
                    Some(false) => 13,
                    Some(true) => 14,
                });
                put_uv(&mut out, u64::from(*n));
                put_uv(&mut out, d(*t));
                put_uv(&mut out, d(*v));
                put_uv(&mut out, d(*b));
            }
            ExprN::Proj(n, k, s) => {
                out.push(15);
                put_uv(&mut out, u64::from(*n));
                put_uv(&mut out, *k);
                put_uv(&mut out, d(*s));
            }
            ExprN::MData(m, x) => {
                out.push(16);
                put_j(&mut out, m, &idx);
                put_uv(&mut out, d(*x));
            }
            ExprN::NatLit(s) => {
                out.push(17);
                put_bytes(&mut out, s.as_bytes());
            }
            ExprN::StrLit(s) => {
                out.push(18);
                put_bytes(&mut out, s.as_bytes());
            }
        }
    }
    for dcl in &ir.decls {
        out.push(dcl.kind.code());
        put_j(&mut out, &dcl.body, &idx);
    }
    let h = sha256(&out);
    out.extend_from_slice(&h);
    out
}

/// Strict, fail-closed `.zfc` decoder.
pub fn decode_binary(bytes: &[u8]) -> CResult<Ir> {
    if bytes.len() < SBIRC_MAGIC.len() + 32 || &bytes[..8] != SBIRC_MAGIC {
        return Err("not an .zfc v1 file (bad magic or too short)".into());
    }
    let (payload, trailer) = bytes.split_at(bytes.len() - 32);
    if sha256(payload)[..] != trailer[..] {
        return Err("SHA-256 integrity check failed (tampered or truncated .zfc)".into());
    }
    let mut r = Rd { b: payload, i: 8 };
    let nn = r.uv()? as usize;
    let nl = r.uv()? as usize;
    let ne = r.uv()? as usize;
    let nd = r.uv()? as usize;
    let cap = payload.len();
    if nn > cap || nl > cap || ne > cap || nd > cap {
        return Err("implausible table sizes in .zfc".into());
    }
    let nkeys = r.uv()? as usize;
    if nkeys > cap {
        return Err("implausible key table size".into());
    }
    let mut keys = Vec::with_capacity(nkeys);
    for _ in 0..nkeys {
        let k = r.string()?;
        if keys.contains(&k) {
            return Err("duplicate key in .zfc key table".into());
        }
        keys.push(k);
    }
    let mut ir = Ir::new();
    ir.meta = match r.u8()? {
        0 => None,
        1 => Some(get_j(&mut r, &keys, 0)?),
        _ => return Err("bad meta flag".into()),
    };
    for i in 1..=nn {
        let i = i as u32;
        let node = match r.u8()? {
            0 => {
                let p = r.u32v()?;
                if p >= i {
                    return Err("name prefix forward reference".into());
                }
                NameN::Str(p, r.string()?)
            }
            1 => {
                let p = r.u32v()?;
                if p >= i {
                    return Err("name prefix forward reference".into());
                }
                NameN::Num(p, r.uv()?)
            }
            _ => return Err("bad name tag".into()),
        };
        ir.names.push(node);
    }
    let names_len = ir.names.len() as u32;
    for i in 1..=nl {
        let i = i as u32;
        let lref = |x: u32| -> CResult<u32> {
            if x < i {
                Ok(x)
            } else {
                Err("level forward reference".into())
            }
        };
        let node = match r.u8()? {
            0 => LevelN::Succ(lref(r.u32v()?)?),
            1 => {
                let a = lref(r.u32v()?)?;
                LevelN::Max(a, lref(r.u32v()?)?)
            }
            2 => {
                let a = lref(r.u32v()?)?;
                LevelN::IMax(a, lref(r.u32v()?)?)
            }
            3 => {
                let n = r.u32v()?;
                if n >= names_len {
                    return Err("level param name out of range".into());
                }
                LevelN::Param(n)
            }
            _ => return Err("bad level tag".into()),
        };
        ir.levels.push(node);
    }
    let levels_len = ir.levels.len() as u32;
    let name_ok = |n: u32| -> CResult<u32> {
        if n < names_len {
            Ok(n)
        } else {
            Err("name ref out of range".into())
        }
    };
    let level_ok = |l: u32| -> CResult<u32> {
        if l < levels_len {
            Ok(l)
        } else {
            Err("level ref out of range".into())
        }
    };
    for i in 0..ne {
        let iu = i as u64;
        let tag = r.u8()?;
        let eref = |r: &mut Rd| -> CResult<u32> {
            let d = r.uv()?;
            if d == 0 || d > iu {
                return Err("expr backward-delta out of range".into());
            }
            Ok((iu - d) as u32)
        };
        let node = match tag {
            0 => ExprN::BVar(r.uv()?),
            1 => ExprN::Sort(level_ok(r.u32v()?)?),
            2 => {
                let n = name_ok(r.u32v()?)?;
                let k = r.uv()? as usize;
                if k > cap {
                    return Err("implausible universe list".into());
                }
                let mut us = Vec::with_capacity(k);
                for _ in 0..k {
                    us.push(level_ok(r.u32v()?)?);
                }
                ExprN::Const(n, us)
            }
            3 => {
                let f = eref(&mut r)?;
                ExprN::App(f, eref(&mut r)?)
            }
            4..=11 => {
                let n = name_ok(r.u32v()?)?;
                let t = eref(&mut r)?;
                let b = eref(&mut r)?;
                let bi = Bi::from_code(tag & 3);
                if tag < 8 {
                    ExprN::Lam(n, t, b, bi)
                } else {
                    ExprN::Pi(n, t, b, bi)
                }
            }
            12..=14 => {
                let n = name_ok(r.u32v()?)?;
                let t = eref(&mut r)?;
                let v = eref(&mut r)?;
                let b = eref(&mut r)?;
                let nd = match tag {
                    12 => None,
                    13 => Some(false),
                    _ => Some(true),
                };
                ExprN::Let(n, t, v, b, nd)
            }
            15 => {
                let n = name_ok(r.u32v()?)?;
                let k = r.uv()?;
                ExprN::Proj(n, k, eref(&mut r)?)
            }
            16 => {
                let m = get_j(&mut r, &keys, 0)?;
                ExprN::MData(m, eref(&mut r)?)
            }
            17 => {
                let s = r.string()?;
                if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
                    return Err("malformed natVal in .zfc".into());
                }
                ExprN::NatLit(s)
            }
            18 => ExprN::StrLit(r.string()?),
            _ => return Err("bad expr tag".into()),
        };
        ir.exprs.push(node);
    }
    let exprs_len = ir.exprs.len() as u64;
    for _ in 0..nd {
        let kc = r.u8()? as usize;
        let kind = DECL_KINDS.get(kc).ok_or("bad decl kind")?.1;
        let body = get_j(&mut r, &keys, 0)?;
        // Validate schema and reference ranges.
        map_body(&body, &mut |_, k, x| match k {
            RefKind::Name if x < u64::from(names_len) => Ok(x),
            RefKind::Expr if x < exprs_len => Ok(x),
            _ => Err("decl reference out of range".into()),
        })?;
        let d = Decl { kind, body };
        d.typed_names()?;
        ir.decls.push(d);
    }
    if r.i != payload.len() {
        return Err("trailing bytes in .zfc payload".into());
    }
    ir.decl_index()?;
    Ok(ir)
}

// ============================================================================
// SHA-256 (FIPS 180-4), std-only
// ============================================================================

/// SHA-256 digest.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks(64) {
        let mut w = [0u32; 64];
        for (i, wi) in w.iter_mut().take(16).enumerate() {
            *wi = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) = (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for (ki, wi) in K.iter().zip(w.iter()) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(*ki).wrapping_add(*wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 32];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

/// Lowercase hex rendering.
pub fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{:02x}", b);
    }
    s
}

// ============================================================================
// Preservation certificate & statistics
// ============================================================================

/// Independent structural preservation report (output vs. input).
#[derive(Clone, Debug, Default)]
pub struct Preservation {
    pub decls_checked: usize,
    pub statements_identical: usize,
    pub non_theorem_records_identical: usize,
    pub theorem_values_identical: usize,
    pub theorem_values_rewritten: usize,
    pub roots_present: usize,
    pub mismatches: Vec<String>,
}

impl Preservation {
    /// `true` iff no mismatch was found.
    pub fn ok(&self) -> bool {
        self.mismatches.is_empty()
    }
}

/// Certify that every output declaration exists in the input with the same
/// kind, an *exactly* identical statement (types, binder names, universe
/// parameter names) and — for every non-theorem record — an identical value
/// / constructor / recursor payload. Theorem values may differ only when
/// `allow_proof_rewrites` is set.
pub fn verify_preservation(input: &Ir, output: &Ir, roots: &[String], allow_proof_rewrites: bool) -> CResult<Preservation> {
    let (_, in_by_str) = input.decl_index()?;
    let (_, out_by_str) = output.decl_index()?;
    let mut t = KeyTable::default();
    let mut ki = Keyer::new(input, true);
    let mut ko = Keyer::new(output, true);
    let mut p = Preservation::default();
    for d in &output.decls {
        p.decls_checked += 1;
        let first = output.name_string(d.declared()?[0]);
        let Some(&ii) = in_by_str.get(&first) else {
            p.mismatches.push(format!("'{}' not present in input", first));
            continue;
        };
        let di = &input.decls[ii];
        if di.kind != d.kind {
            p.mismatches.push(format!("'{}' changed kind", first));
            continue;
        }
        let ro = ko.record(&mut t, d, true)?;
        let ri = ki.record(&mut t, di, true)?;
        if ro != ri {
            p.mismatches.push(format!("'{}' statement/record differs", first));
            continue;
        }
        p.statements_identical += 1;
        if d.kind == DeclKind::Thm {
            let fo = ko.record(&mut t, d, false)?;
            let fi = ki.record(&mut t, di, false)?;
            if fo == fi {
                p.theorem_values_identical += 1;
            } else if allow_proof_rewrites {
                p.theorem_values_rewritten += 1;
            } else {
                p.mismatches.push(format!("'{}' proof value differs in a lossless pass", first));
            }
        } else {
            let fo = ko.record(&mut t, d, false)?;
            let fi = ki.record(&mut t, di, false)?;
            if fo == fi {
                p.non_theorem_records_identical += 1;
            } else {
                p.mismatches.push(format!("'{}' non-theorem payload differs", first));
            }
        }
    }
    for r in roots {
        if out_by_str.contains_key(r) {
            p.roots_present += 1;
        } else {
            p.mismatches.push(format!("root '{}' missing from output", r));
        }
    }
    Ok(p)
}

/// Size statistics of one stage.
#[derive(Clone, Debug, Default)]
pub struct StageStats {
    pub stage: String,
    pub decls: usize,
    pub constants: usize,
    pub theorems: usize,
    pub names: usize,
    pub levels: usize,
    pub exprs: usize,
    pub ndjson_lines: usize,
    pub ndjson_bytes: usize,
    pub binary_bytes: usize,
}

/// Compute stage statistics (canonical NDJSON + canonical binary sizes).
pub fn stage_stats(stage: &str, ir: &Ir, ndjson_bytes: usize, ndjson_lines: usize) -> StageStats {
    StageStats {
        stage: stage.to_string(),
        decls: ir.decls.len(),
        constants: ir.constant_count(),
        theorems: ir.decls.iter().filter(|d| d.kind == DeclKind::Thm).count(),
        names: ir.names.len() - 1,
        levels: ir.levels.len() - 1,
        exprs: ir.exprs.len(),
        ndjson_lines,
        ndjson_bytes,
        binary_bytes: encode_binary(ir).len(),
    }
}

// ============================================================================
// Adversarial tamper generator (for kernel REJECT tests)
// ============================================================================

fn set_field(body: &mut J, key: &str, v: J) {
    if let J::Obj(m) = body {
        for (k, x) in m.iter_mut() {
            if k == key {
                *x = v;
                return;
            }
        }
    }
}

/// Produce semantically tampered variants of an export. Each one must be
/// REJECTed by a sound kernel. Returns `(label, ir)` pairs.
pub fn tamper_variants(ir: &Ir) -> CResult<Vec<(String, Ir)>> {
    let thms: Vec<usize> = ir.decls.iter().enumerate().filter(|(_, d)| d.kind == DeclKind::Thm).map(|(i, _)| i).collect();
    let Some(&last) = thms.last() else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    let ty = ir.decls[last].ty().ok_or("theorem without type")?;
    let val = ir.decls[last].val().ok_or("theorem without value")?;
    // M1: proof replaced by the statement itself.
    {
        let mut m = ir.clone();
        set_field(&mut m.decls[last].body, "value", jint(u64::from(ty))?);
        out.push(("m1_value_is_statement".to_string(), m));
    }
    // M2: proof applied to a loose bound variable.
    {
        let mut m = ir.clone();
        let bv = m.exprs.len() as u32;
        m.exprs.push(ExprN::BVar(7));
        let app = m.exprs.len() as u32;
        m.exprs.push(ExprN::App(val, bv));
        set_field(&mut m.decls[last].body, "value", jint(u64::from(app))?);
        out.push(("m2_loose_bvar".to_string(), m));
    }
    let mut table = KeyTable::default();
    let mut keyer = Keyer::new(ir, false);
    let last_key = keyer.expr(&mut table, ty, &[], &mut HashMap::new(), &mut HashMap::new());
    let other = thms.iter().rev().skip(1).copied().find(|&i| {
        ir.decls[i].lps().is_empty()
            && ir.decls[i].ty().is_some_and(|t| keyer.expr(&mut table, t, &[], &mut HashMap::new(), &mut HashMap::new()) != last_key)
    });
    if let Some(o) = other {
        // M3: proof of a different (earlier) theorem.
        let mut m = ir.clone();
        let ov = ir.decls[o].val().ok_or("theorem without value")?;
        set_field(&mut m.decls[last].body, "value", jint(u64::from(ov))?);
        out.push(("m3_foreign_proof".to_string(), m));
        // M4: forged statement (another theorem's statement, own proof kept).
        let mut m = ir.clone();
        let ot = ir.decls[o].ty().ok_or("theorem without type")?;
        set_field(&mut m.decls[last].body, "type", jint(u64::from(ot))?);
        out.push(("m4_forged_statement".to_string(), m));
    }
    // M5: a dependency of the final theorem is deleted.
    let (by_id, _) = ir.decl_index()?;
    let refs = const_refs(ir, val);
    if let Some(&dep) = refs.iter().filter_map(|c| by_id.get(c)).filter(|&&d| d != last).max() {
        let mut m = ir.clone();
        m.decls.remove(dep);
        out.push(("m5_missing_dependency".to_string(), m));
    }
    Ok(out)
}

// ============================================================================
// Driver
// ============================================================================

/// All artefacts of one compression run.
pub struct CompressRun {
    pub roots: Vec<String>,
    pub slice: SliceInfo,
    pub p3: P3Stats,
    pub p4: P4Stats,
    pub stages: Vec<StageStats>,
    pub ndjson: Vec<(String, String)>,
    pub binary: Vec<u8>,
    pub roundtrip_identical: bool,
    pub preservation: Vec<(String, Preservation)>,
    pub binary_sha256: String,
}

/// Run all five passes on an NDJSON text.
pub fn compress(text: &str, roots: Option<Vec<String>>, p3opts: P3Opts) -> CResult<CompressRun> {
    let raw = parse_ndjson(text)?;
    let roots = match roots {
        Some(r) if !r.is_empty() => r,
        _ => auto_roots(&raw)?,
    };
    let raw_lines = text.lines().filter(|l| !l.trim().is_empty()).count();
    let mut stages = vec![stage_stats("raw", &raw, text.len(), raw_lines)];
    let mut ndjson = Vec::new();
    let mut preservation = Vec::new();

    let (p1, slice) = pass1(&raw, &roots)?;
    let p2 = pass2(&p1)?;
    let (p3, p3s) = pass3(&p2, p3opts)?;
    let (p4, p4s) = pass4(&p3, &roots)?;
    for (label, ir, rewrites) in [("pass1", &p1, false), ("pass2", &p2, false), ("pass3", &p3, true), ("pass4", &p4, true)] {
        let (nd, lines) = write_ndjson(ir)?;
        stages.push(stage_stats(label, ir, nd.len(), lines));
        preservation.push((label.to_string(), verify_preservation(&raw, ir, &roots, rewrites)?));
        ndjson.push((label.to_string(), nd));
    }
    let binary = encode_binary(&p4);
    let decoded = decode_binary(&binary)?;
    let (nd5, lines5) = write_ndjson(&decoded)?;
    let roundtrip_identical = ndjson.last().is_some_and(|(_, s)| *s == nd5);
    let mut s5 = stage_stats("pass5", &decoded, nd5.len(), lines5);
    s5.binary_bytes = binary.len();
    stages.push(s5);
    preservation.push(("pass5".to_string(), verify_preservation(&raw, &decoded, &roots, true)?));
    ndjson.push(("pass5_roundtrip".to_string(), nd5));
    let binary_sha256 = hex(&sha256(&binary));
    let mut p3s = p3s;
    p3s.theorem_values_changed = preservation.get(2).map(|(_, p)| p.theorem_values_rewritten).unwrap_or(0);
    Ok(CompressRun { roots, slice, p3: p3s, p4: p4s, stages, ndjson, binary, roundtrip_identical, preservation, binary_sha256 })
}

fn jesc(s: &str) -> String {
    let mut o = String::new();
    write_jstr(&mut o, s);
    o
}

impl CompressRun {
    /// Telemetry as JSON.
    pub fn telemetry_json(&self, label: &str) -> String {
        let raw_nd = self.stages[0].ndjson_bytes.max(1) as f64;
        let mut s = String::new();
        let _ = write!(s, "{{\"label\":{},\"roots\":[", jesc(label));
        for (i, r) in self.roots.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&jesc(r));
        }
        let _ = write!(
            s,
            "],\"slice\":{{\"kept_decls\":{},\"dropped_decls\":{},\"external_refs\":{},\"support_roots\":{}}},",
            self.slice.kept_decls,
            self.slice.dropped_decls,
            self.slice.external_refs,
            self.slice.support_roots.len()
        );
        let p3 = &self.p3;
        let _ = write!(
            s,
            "\"pass3\":{{\"zeta_unused_let\":{},\"beta_const\":{},\"beta_id\":{},\"beta_atomic\":{},\"id_wrapper\":{},\"eq_mpr_refl\":{},\"eq_mp_refl\":{},\"cast_refl\":{},\"mdata_stripped\":{},\"binders_erased\":{},\"theorem_values_changed\":{}}},",
            p3.zeta_unused_let, p3.beta_const, p3.beta_id, p3.beta_atomic, p3.id_wrapper, p3.eq_mpr_refl, p3.eq_mp_refl, p3.cast_refl, p3.mdata_stripped, p3.binders_erased, p3.theorem_values_changed
        );
        let p4 = &self.p4;
        let _ = write!(
            s,
            "\"pass4\":{{\"prop_theorems\":{},\"duplicate_classes\":{},\"theorems_merged\":{},\"roots_aliased\":{},\"witness_swaps\":{},\"refs_redirected\":{},\"subterms_replaced_by_thm\":{},\"subterms_deduped\":{},\"decls_dropped_after_reslice\":{}}},",
            p4.prop_theorems, p4.duplicate_classes, p4.theorems_merged, p4.roots_aliased, p4.witness_swaps, p4.refs_redirected, p4.subterms_replaced_by_thm, p4.subterms_deduped, p4.decls_dropped_after_reslice
        );
        s.push_str("\"stages\":[");
        for (i, st) in self.stages.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(
                s,
                "{{\"stage\":{},\"decls\":{},\"constants\":{},\"theorems\":{},\"names\":{},\"levels\":{},\"exprs\":{},\"ndjson_lines\":{},\"ndjson_bytes\":{},\"binary_bytes\":{},\"ratio_ndjson\":{:.4},\"ratio_binary\":{:.4}}}",
                jesc(&st.stage), st.decls, st.constants, st.theorems, st.names, st.levels, st.exprs, st.ndjson_lines, st.ndjson_bytes, st.binary_bytes,
                raw_nd / st.ndjson_bytes.max(1) as f64, raw_nd / st.binary_bytes.max(1) as f64
            );
        }
        s.push_str("],\"preservation\":[");
        for (i, (lbl, p)) in self.preservation.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(
                s,
                "{{\"stage\":{},\"ok\":{},\"decls_checked\":{},\"statements_identical\":{},\"non_theorem_records_identical\":{},\"theorem_values_identical\":{},\"theorem_values_rewritten\":{},\"roots_present\":{},\"mismatches\":{}}}",
                jesc(lbl), p.ok(), p.decls_checked, p.statements_identical, p.non_theorem_records_identical, p.theorem_values_identical, p.theorem_values_rewritten, p.roots_present, p.mismatches.len()
            );
        }
        let _ = write!(s, "],\"roundtrip_identical\":{},\"binary_sha256\":\"{}\"}}", self.roundtrip_identical, self.binary_sha256);
        s
    }

    /// Telemetry as a Markdown table.
    pub fn telemetry_md(&self, label: &str) -> String {
        let raw_nd = self.stages[0].ndjson_bytes.max(1) as f64;
        let mut s = String::new();
        let _ = writeln!(s, "### {}\n", label);
        let _ = writeln!(s, "Roots: `{}`\n", self.roots.join("`, `"));
        let _ = writeln!(s, "| stage | decls | constants | thms | names | levels | exprs | NDJSON lines | NDJSON bytes | canonical binary bytes | NDJSON ratio | binary ratio |");
        let _ = writeln!(s, "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
        for st in &self.stages {
            let _ = writeln!(
                s,
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {:.2}x | {:.2}x |",
                st.stage, st.decls, st.constants, st.theorems, st.names, st.levels, st.exprs, st.ndjson_lines, st.ndjson_bytes, st.binary_bytes,
                raw_nd / st.ndjson_bytes.max(1) as f64, raw_nd / st.binary_bytes.max(1) as f64
            );
        }
        let p3 = &self.p3;
        let _ = writeln!(
            s,
            "\nPass 3: zeta {} | beta(const) {} | beta(id) {} | beta(atomic) {} | id {} | Eq.mpr-refl {} | Eq.mp-refl {} | cast-refl {} | mdata {} | binders erased {} | proofs changed {}",
            p3.zeta_unused_let, p3.beta_const, p3.beta_id, p3.beta_atomic, p3.id_wrapper, p3.eq_mpr_refl, p3.eq_mp_refl, p3.cast_refl, p3.mdata_stripped, p3.binders_erased, p3.theorem_values_changed
        );
        let p4 = &self.p4;
        let _ = writeln!(
            s,
            "Pass 4: Prop theorems {} | duplicate classes {} | merged {} | roots aliased {} | witness swaps {} | refs redirected {} | subterms->thm {} | subterms deduped {} | decls dropped on re-slice {}",
            p4.prop_theorems, p4.duplicate_classes, p4.theorems_merged, p4.roots_aliased, p4.witness_swaps, p4.refs_redirected, p4.subterms_replaced_by_thm, p4.subterms_deduped, p4.decls_dropped_after_reslice
        );
        for (lbl, p) in &self.preservation {
            let _ = writeln!(
                s,
                "Preservation {}: ok={} checked={} statements_identical={} non_thm_identical={} proofs_identical={} proofs_rewritten={} roots={}/{}",
                lbl, p.ok(), p.decls_checked, p.statements_identical, p.non_theorem_records_identical, p.theorem_values_identical, p.theorem_values_rewritten, p.roots_present, self.roots.len()
            );
        }
        let _ = writeln!(s, "Binary round-trip byte-identical: {} (sha256 {})", self.roundtrip_identical, self.binary_sha256);
        s
    }
}

// ============================================================================
// Lean 4 kernel-replay emitter (`sbir-cli emit-lean`)
// ============================================================================

/// Configuration for emitting a standalone Lean 4 kernel-replay `.lean` file.
#[derive(Clone, Debug)]
pub struct EmitLeanOpts {
    /// Optional Lean module to import as the base environment (e.g. `Statements`
    /// for a local RH slice with external Mathlib references). When `None`,
    /// replays into `Lean.mkEmptyEnvironment` (zero preloaded axioms or library).
    pub base_import: Option<String>,
    /// Root declaration names that must exist and pass strict axiom auditing.
    pub roots: Vec<String>,
    /// Entries per chunked Lean `Array` definition (keeps elaboration stack-safe).
    pub chunk_size: usize,
}

impl Default for EmitLeanOpts {
    fn default() -> Self {
        EmitLeanOpts { base_import: None, roots: Vec::new(), chunk_size: 400 }
    }
}

fn write_lean_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn fmt_nat_list(xs: &[u32]) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{}", x);
    }
    s.push(']');
    s
}

fn def_height(ir: &Ir, d: &Decl, heights: &HashMap<u32, u32>) -> String {
    if let Some(h) = d.body.get("hints") {
        match h {
            J::Str(s) if s == "abbrev" => return ".abbrev".to_string(),
            J::Str(s) if s == "opaque" => return ".opq".to_string(),
            J::Obj(_) => {
                if let Some(v) = h.get("regular").and_then(|x| x.as_u64()) {
                    return format!(".reg {}", v.min(u64::from(u32::MAX)));
                }
            }
            _ => {}
        }
    }
    let mut max_h = 0u32;
    if let Some(v) = d.val() {
        for c in const_refs(ir, v) {
            if let Some(&ch) = heights.get(&c) {
                max_h = max_h.max(ch);
            }
        }
    }
    format!(".reg {}", max_h.saturating_add(1))
}

type IndPartition = (Vec<u32>, u64, Vec<(u32, u32, Vec<(u32, u32)>)>);

fn partition_ind_ctors(ir: &Ir, body: &J) -> CResult<IndPartition> {
    let types = body
        .get("types")
        .and_then(|v| v.as_arr())
        .filter(|a| !a.is_empty())
        .ok_or("inductive missing non-empty 'types'")?;
    let mut lps: Vec<u32> = Vec::new();
    let mut nparams: u64 = 0;
    let mut t_info: Vec<(u32, u32, String, Option<Vec<u32>>)> = Vec::with_capacity(types.len());
    for (j, t) in types.iter().enumerate() {
        if matches!(t.get("isUnsafe"), Some(J::Bool(true))) {
            return Err("unsafe inductive refused by emit-lean (fail-closed)".into());
        }
        let nid = t.get("name").and_then(|v| v.as_u64()).ok_or("inductive type missing name")? as u32;
        let ty = t.get("type").and_then(|v| v.as_u64()).ok_or("inductive type missing type")? as u32;
        let np = t.get("numParams").and_then(|v| v.as_u64()).ok_or("inductive type missing numParams")?;
        let tlps: Vec<u32> = t
            .get("levelParams")
            .and_then(|v| v.as_arr())
            .map(|a| a.iter().filter_map(|x| x.as_u64()).map(|x| x as u32).collect())
            .unwrap_or_default();
        if j == 0 {
            lps = tlps;
            nparams = np;
        }
        let decl_ctors = t.get("ctors").and_then(|v| v.as_arr()).map(|a| {
            a.iter().filter_map(|x| x.as_u64()).map(|x| x as u32).collect::<Vec<u32>>()
        });
        t_info.push((nid, ty, ir.name_string(nid), decl_ctors));
    }
    let ctors_raw = body.get("ctors").and_then(|v| v.as_arr()).map(|a| a.to_vec()).unwrap_or_default();
    let mut by_type: Vec<Vec<(u32, u32)>> = vec![Vec::new(); t_info.len()];
    for c in &ctors_raw {
        if matches!(c.get("isUnsafe"), Some(J::Bool(true))) {
            return Err("unsafe constructor refused by emit-lean (fail-closed)".into());
        }
        let cn = c.get("name").and_then(|v| v.as_u64()).ok_or("ctor missing name")? as u32;
        let ct = c.get("type").and_then(|v| v.as_u64()).ok_or("ctor missing type")? as u32;
        let owner = if t_info.len() == 1 {
            0
        } else if let Some(ind_id) = c.get("induct").and_then(|v| v.as_u64()).map(|x| x as u32) {
            t_info
                .iter()
                .position(|(nid, _, _, _)| *nid == ind_id)
                .ok_or("ctor 'induct' not found in mutual inductive")?
        } else if let Some(pos) = t_info
            .iter()
            .position(|(_, _, _, cs)| cs.as_ref().is_some_and(|v| v.contains(&cn)))
        {
            pos
        } else {
            let cname = ir.name_string(cn);
            t_info
                .iter()
                .position(|(_, _, tname, _)| cname.starts_with(&format!("{}.", tname)))
                .ok_or_else(|| format!("cannot determine owner type for mutual constructor '{}'", cname))?
        };
        by_type[owner].push((cn, ct));
    }
    // Preserve declared constructor order when `t.ctors` is provided.
    for (j, (_, _, _, dc)) in t_info.iter().enumerate() {
        if let Some(expected) = dc {
            let mut ordered = Vec::with_capacity(expected.len());
            for &ec in expected {
                if let Some(pos) = by_type[j].iter().position(|(cn, _)| *cn == ec) {
                    ordered.push(by_type[j].remove(pos));
                }
            }
            ordered.append(&mut by_type[j]);
            by_type[j] = ordered;
        }
    }
    let out = t_info
        .into_iter()
        .zip(by_type)
        .map(|((nid, ty, _, _), cs)| (nid, ty, cs))
        .collect();
    Ok((lps, nparams, out))
}

/// Emit a standalone Lean 4 file that reconstructs the hash-consed DAG with
/// shared `Array` tables, replays every declaration directly through Lean 4's
/// real C++ kernel (`Environment.addDeclCore` with `doCheck := true`), checks
/// all root theorems exist, and asserts transitive axioms are strictly a subset
/// of `[propext, Classical.choice, Quot.sound]`.
pub fn emit_lean(ir: &Ir, opts: &EmitLeanOpts) -> CResult<String> {
    let chunk = opts.chunk_size.max(32);
    let roots = if opts.roots.is_empty() {
        auto_roots(ir)?
    } else {
        opts.roots.clone()
    };
    let mut out = String::new();
    out.push_str("import Lean\n");
    if let Some(ref m) = opts.base_import {
        for part in m.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            let _ = writeln!(out, "import {}", part);
        }
    }
    out.push_str("\n/-!\n");
    out.push_str("  Standalone Lean 4 kernel-replay certificate generated by `sbir-cli emit-lean`.\n");
    out.push_str("  Reconstructs the compressed hash-consed DAG (`Name` / `Level` / `Expr`)\n");
    out.push_str("  with O(1) structural sharing and submits every declaration directly to\n");
    out.push_str("  Lean 4's kernel (`Environment.addDeclCore ... doCheck := true`).\n");
    out.push_str("  All roots and transitive axioms are strictly verified.\n");
    out.push_str("-/\n\n");
    out.push_str("namespace SbirReplay\nopen Lean\n\n");
    out.push_str("private inductive NRec where\n  | s (p : Nat) (x : String)\n  | n (p : Nat) (i : Nat)\n\n");
    out.push_str("private inductive LRec where\n  | su (a : Nat)\n  | mx (a b : Nat)\n  | im (a b : Nat)\n  | pa (n : Nat)\n\n");
    out.push_str("private inductive EOp where\n  | bv (k : Nat)\n  | so (l : Nat)\n  | co (n : Nat) (us : List Nat)\n  | ap (f a : Nat)\n  | la (n t b bi : Nat)\n  | pi (n t b bi : Nat)\n  | lt (n t v b nd : Nat)\n  | pr (n i s : Nat)\n  | md (e : Nat)\n  | nl (n : Nat)\n  | sl (s : String)\n\n");
    out.push_str("private inductive HRec where\n  | abbrev\n  | opq\n  | reg (h : UInt32)\n\n");
    out.push_str("private inductive DRec where\n  | ax (n : Nat) (lps : List Nat) (ty : Nat)\n  | df (n : Nat) (lps : List Nat) (ty val : Nat) (h : HRec)\n  | th (n : Nat) (lps : List Nat) (ty val : Nat)\n  | op (n : Nat) (lps : List Nat) (ty val : Nat)\n  | qt (n : Nat)\n  | ind (lps : List Nat) (nparams : Nat) (types : List (Nat × Nat × List (Nat × Nat)))\n\n");

    // 1. Name table chunks (skip index 0 = Name.anonymous)
    let mut n_chunks = 0usize;
    for (ci, slice) in ir.names[1..].chunks(chunk).enumerate() {
        n_chunks += 1;
        let _ = writeln!(out, "private def nChunk{} : Array NRec := #[", ci);
        for (j, nm) in slice.iter().enumerate() {
            out.push_str("  ");
            match nm {
                NameN::Str(p, s) => {
                    let _ = write!(out, ".s {} ", p);
                    write_lean_str(&mut out, s);
                }
                NameN::Num(p, i) => {
                    let _ = write!(out, ".n {} {}", p, i);
                }
                NameN::Anon => out.push_str(".s 0 \"\""),
            }
            if j + 1 < slice.len() {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("]\n\n");
    }

    // 2. Level table chunks (skip index 0 = Level.zero)
    let mut l_chunks = 0usize;
    for (ci, slice) in ir.levels[1..].chunks(chunk).enumerate() {
        l_chunks += 1;
        let _ = writeln!(out, "private def lChunk{} : Array LRec := #[", ci);
        for (j, lv) in slice.iter().enumerate() {
            out.push_str("  ");
            match lv {
                LevelN::Succ(a) => {
                    let _ = write!(out, ".su {}", a);
                }
                LevelN::Max(a, b) => {
                    let _ = write!(out, ".mx {} {}", a, b);
                }
                LevelN::IMax(a, b) => {
                    let _ = write!(out, ".im {} {}", a, b);
                }
                LevelN::Param(n) => {
                    let _ = write!(out, ".pa {}", n);
                }
                LevelN::Zero => out.push_str(".su 0"),
            }
            if j + 1 < slice.len() {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("]\n\n");
    }

    // 3. Expression DAG chunks
    let mut e_chunks = 0usize;
    for (ci, slice) in ir.exprs.chunks(chunk).enumerate() {
        e_chunks += 1;
        let _ = writeln!(out, "private def eChunk{} : Array EOp := #[", ci);
        for (j, ex) in slice.iter().enumerate() {
            out.push_str("  ");
            match ex {
                ExprN::BVar(k) => {
                    let _ = write!(out, ".bv {}", k);
                }
                ExprN::Sort(l) => {
                    let _ = write!(out, ".so {}", l);
                }
                ExprN::Const(n, us) => {
                    let _ = write!(out, ".co {} {}", n, fmt_nat_list(us));
                }
                ExprN::App(f, a) => {
                    let _ = write!(out, ".ap {} {}", f, a);
                }
                ExprN::Lam(n, t, b, bi) => {
                    let _ = write!(out, ".la {} {} {} {}", n, t, b, bi.code());
                }
                ExprN::Pi(n, t, b, bi) => {
                    let _ = write!(out, ".pi {} {} {} {}", n, t, b, bi.code());
                }
                ExprN::Let(n, t, v, b, nd) => {
                    let ndc = if matches!(nd, Some(true)) { 1 } else { 0 };
                    let _ = write!(out, ".lt {} {} {} {} {}", n, t, v, b, ndc);
                }
                ExprN::Proj(n, idx, s) => {
                    let _ = write!(out, ".pr {} {} {}", n, idx, s);
                }
                ExprN::MData(_, e) => {
                    let _ = write!(out, ".md {}", e);
                }
                ExprN::NatLit(s) => {
                    let _ = write!(out, ".nl {}", s);
                }
                ExprN::StrLit(s) => {
                    out.push_str(".sl ");
                    write_lean_str(&mut out, s);
                }
            }
            if j + 1 < slice.len() {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("]\n\n");
    }

    // 4. Declarations chunks
    let mut heights: HashMap<u32, u32> = HashMap::new();
    let mut decl_strs: Vec<String> = Vec::with_capacity(ir.decls.len());
    for d in &ir.decls {
        if let Some(safety) = d.body.get("safety").and_then(|v| v.as_str()) {
            if safety != "safe" {
                return Err(format!("non-safe declaration ({}) refused by emit-lean (fail-closed)", safety));
            }
        }
        match d.kind {
            DeclKind::Axiom => {
                let n = d.body.get("name").and_then(|v| v.as_u64()).ok_or("axiom missing name")? as u32;
                let ty = d.ty().ok_or("axiom missing type")?;
                decl_strs.push(format!(".ax {} {} {}", n, fmt_nat_list(&d.lps()), ty));
            }
            DeclKind::Def => {
                let n = d.body.get("name").and_then(|v| v.as_u64()).ok_or("def missing name")? as u32;
                let ty = d.ty().ok_or("def missing type")?;
                let val = d.val().ok_or("def missing value")?;
                let hstr = def_height(ir, d, &heights);
                let hnum = hstr
                    .strip_prefix(".reg ")
                    .and_then(|x| x.parse::<u32>().ok())
                    .unwrap_or(0);
                heights.insert(n, hnum);
                decl_strs.push(format!(".df {} {} {} {} ({})", n, fmt_nat_list(&d.lps()), ty, val, hstr));
            }
            DeclKind::Thm => {
                let n = d.body.get("name").and_then(|v| v.as_u64()).ok_or("thm missing name")? as u32;
                let ty = d.ty().ok_or("thm missing type")?;
                let val = d.val().ok_or("thm missing value")?;
                decl_strs.push(format!(".th {} {} {} {}", n, fmt_nat_list(&d.lps()), ty, val));
            }
            DeclKind::Opaque => {
                let n = d.body.get("name").and_then(|v| v.as_u64()).ok_or("opaque missing name")? as u32;
                let ty = d.ty().ok_or("opaque missing type")?;
                let val = d.val().ok_or("opaque missing value")?;
                decl_strs.push(format!(".op {} {} {} {}", n, fmt_nat_list(&d.lps()), ty, val));
            }
            DeclKind::Quot => {
                let n = d.body.get("name").and_then(|v| v.as_u64()).ok_or("quot missing name")? as u32;
                decl_strs.push(format!(".qt {}", n));
            }
            DeclKind::Inductive => {
                let (lps, nparams, types) = partition_ind_ctors(ir, &d.body)?;
                let mut ts = String::from("[");
                for (ti, (nid, ty, cs)) in types.iter().enumerate() {
                    if ti > 0 {
                        ts.push_str(", ");
                    }
                    let _ = write!(ts, "({}, {}, [", nid, ty);
                    for (ci, (cn, ct)) in cs.iter().enumerate() {
                        if ci > 0 {
                            ts.push_str(", ");
                        }
                        let _ = write!(ts, "({}, {})", cn, ct);
                    }
                    ts.push_str("])");
                }
                ts.push(']');
                decl_strs.push(format!(".ind {} {} {}", fmt_nat_list(&lps), nparams, ts));
            }
        }
    }
    let mut d_chunks = 0usize;
    for (ci, slice) in decl_strs.chunks(chunk).enumerate() {
        d_chunks += 1;
        let _ = writeln!(out, "private def dChunk{} : Array DRec := #[", ci);
        for (j, ds) in slice.iter().enumerate() {
            out.push_str("  ");
            out.push_str(ds);
            if j + 1 < slice.len() {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("]\n\n");
    }

    // 5. Reconstruction + real kernel replay + strict axiom audit driver
    out.push_str("private def biOf : Nat → BinderInfo\n");
    out.push_str("  | 0 => .default\n  | 1 => .implicit\n  | 2 => .strictImplicit\n  | _ => .instImplicit\n\n");
    out.push_str("private def hintsOf : HRec → ReducibilityHints\n");
    out.push_str("  | .abbrev => .abbrev\n  | .opq => .opaque\n  | .reg h => .regular h\n\n");

    let emit_list = |prefix: &str, count: usize| -> String {
        let items: Vec<String> = (0..count).map(|i| format!("{}{}", prefix, i)).collect();
        format!("[{}]", items.join(", "))
    };
    let _ = writeln!(out, "private def buildNames : Array Name := Id.run do");
    let _ = writeln!(out, "  let mut ns : Array Name := Array.mkEmpty {}", ir.names.len());
    out.push_str("  ns := ns.push .anonymous\n");
    let _ = writeln!(out, "  for ch in ({} : List (Array NRec)) do", emit_list("nChunk", n_chunks));
    out.push_str("    for r in ch do\n      match r with\n      | .s p x => ns := ns.push (.str ns[p]! x)\n      | .n p i => ns := ns.push (.num ns[p]! i)\n  return ns\n\n");

    let _ = writeln!(out, "private def buildLevels (ns : Array Name) : Array Level := Id.run do");
    let _ = writeln!(out, "  let mut ls : Array Level := Array.mkEmpty {}", ir.levels.len());
    out.push_str("  ls := ls.push .zero\n");
    let _ = writeln!(out, "  for ch in ({} : List (Array LRec)) do", emit_list("lChunk", l_chunks));
    out.push_str("    for r in ch do\n      match r with\n      | .su a => ls := ls.push (.succ ls[a]!)\n      | .mx a b => ls := ls.push (.max ls[a]! ls[b]!)\n      | .im a b => ls := ls.push (.imax ls[a]! ls[b]!)\n      | .pa n => ls := ls.push (.param ns[n]!)\n  return ls\n\n");

    let _ = writeln!(out, "private def buildExprs (ns : Array Name) (ls : Array Level) : Array Expr := Id.run do");
    let _ = writeln!(out, "  let mut es : Array Expr := Array.mkEmpty {}", ir.exprs.len());
    let _ = writeln!(out, "  for ch in ({} : List (Array EOp)) do", emit_list("eChunk", e_chunks));
    out.push_str("    for r in ch do\n      match r with\n      | .bv k => es := es.push (.bvar k)\n      | .so l => es := es.push (.sort ls[l]!)\n      | .co n us => es := es.push (.const ns[n]! (us.map (fun u => ls[u]!)))\n      | .ap f a => es := es.push (.app es[f]! es[a]!)\n      | .la n t b bi => es := es.push (.lam ns[n]! es[t]! es[b]! (biOf bi))\n      | .pi n t b bi => es := es.push (.forallE ns[n]! es[t]! es[b]! (biOf bi))\n      | .lt n t v b nd => es := es.push (.letE ns[n]! es[t]! es[v]! es[b]! (nd != 0))\n      | .pr n i s => es := es.push (.proj ns[n]! i es[s]!)\n      | .md e => es := es.push es[e]!\n      | .nl n => es := es.push (.lit (.natVal n))\n      | .sl s => es := es.push (.lit (.strVal s))\n  return es\n\n");

    out.push_str("private def pushUsed (e : Expr) (st : NameHashSet × Array Name) : NameHashSet × Array Name :=\n");
    out.push_str("  e.foldConsts st fun c (vis, stk) =>\n");
    out.push_str("    if vis.contains c then (vis, stk) else (vis.insert c, stk.push c)\n\n");

    out.push_str("private def collectAxiomsPure (env : Environment) (roots : List Name) : NameHashSet := Id.run do\n");
    out.push_str("  let mut visited : NameHashSet := {}\n");
    out.push_str("  let mut axioms : NameHashSet := {}\n");
    out.push_str("  let mut stack : Array Name := #[]\n");
    out.push_str("  for r in roots do\n");
    out.push_str("    if !visited.contains r then visited := visited.insert r; stack := stack.push r\n");
    out.push_str("  let pushN (st : NameHashSet × Array Name) (c : Name) : NameHashSet × Array Name :=\n");
    out.push_str("    if st.1.contains c then st else (st.1.insert c, st.2.push c)\n");
    out.push_str("  while stack.size > 0 do\n");
    out.push_str("    let n := stack.back!\n");
    out.push_str("    stack := stack.pop\n");
    out.push_str("    let some ci := env.find? n | continue\n");
    out.push_str("    let st0 := (visited, stack)\n");
    out.push_str("    let (v', s') := match ci with\n");
    out.push_str("      | .axiomInfo av => pushUsed av.type st0\n");
    out.push_str("      | .defnInfo dv => pushUsed dv.value (pushUsed dv.type st0)\n");
    out.push_str("      | .thmInfo tv => pushUsed tv.value (pushUsed tv.type st0)\n");
    out.push_str("      | .opaqueInfo ov => pushUsed ov.value (pushUsed ov.type st0)\n");
    out.push_str("      | .quotInfo qv => pushUsed qv.type st0\n");
    out.push_str("      | .inductInfo iv => iv.ctors.foldl pushN (iv.all.foldl pushN (pushUsed iv.type st0))\n");
    out.push_str("      | .ctorInfo cv => pushN (pushUsed cv.type st0) cv.induct\n");
    out.push_str("      | .recInfo rv => rv.rules.foldl (fun acc rule => pushUsed rule.rhs acc) (rv.all.foldl pushN (pushUsed rv.type st0))\n");
    out.push_str("    if let .axiomInfo av := ci then axioms := axioms.insert av.name\n");
    out.push_str("    visited := v'\n");
    out.push_str("    stack := s'\n");
    out.push_str("  return axioms\n\n");

    let mut root_names_lean = String::from("[");
    for (i, r) in roots.iter().enumerate() {
        if i > 0 {
            root_names_lean.push_str(", ");
        }
        // Build exact Lean Name from dotted components
        let mut expr = String::from("Name.anonymous");
        for comp in r.split('.') {
            if let Ok(num) = comp.parse::<u64>() {
                expr = format!("(Name.num {} {})", expr, num);
            } else {
                let mut lit = String::new();
                write_lean_str(&mut lit, comp);
                expr = format!("(Name.str {} {})", expr, lit);
            }
        }
        root_names_lean.push_str(&expr);
    }
    root_names_lean.push(']');
    let _ = writeln!(out, "private def expectedRoots : List Name := {}\n", root_names_lean);

    out.push_str("private def replayIn (initEnv : Environment) (skipExisting : Bool) : IO Unit := do\n");
    out.push_str("  let ns := buildNames\n");
    out.push_str("  let ls := buildLevels ns\n");
    out.push_str("  let es := buildExprs ns ls\n");
    out.push_str("  let mut env := initEnv\n");
    out.push_str("  let mut quotDone := env.contains `Quot\n");
    out.push_str("  let mut checked : Nat := 0\n");
    out.push_str("  let mut skipped : Nat := 0\n");
    let _ = writeln!(out, "  for ch in ({} : List (Array DRec)) do", emit_list("dChunk", d_chunks));
    out.push_str("    for r in ch do\n");
    out.push_str("      match r with\n");
    out.push_str("      | .ax n lps ty =>\n");
    out.push_str("        let nm := ns[n]!\n");
    out.push_str("        if skipExisting && env.contains nm then skipped := skipped + 1 else\n");
    out.push_str("        let d := Declaration.axiomDecl { name := nm, levelParams := lps.map (ns[·]!), type := es[ty]!, isUnsafe := false }\n");
    out.push_str("        match env.addDeclCore 0 100000 d none true with\n");
    out.push_str("        | .ok env' => env := env'; checked := checked + 1\n");
    out.push_str("        | .error ex => throw <| IO.userError s!\"KERNEL REJECT axiom {nm}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("      | .df n lps ty val h =>\n");
    out.push_str("        let nm := ns[n]!\n");
    out.push_str("        if skipExisting && env.contains nm then skipped := skipped + 1 else\n");
    out.push_str("        let d := Declaration.defnDecl { name := nm, levelParams := lps.map (ns[·]!), type := es[ty]!, value := es[val]!, hints := hintsOf h, safety := .safe }\n");
    out.push_str("        match env.addDeclCore 0 100000 d none true with\n");
    out.push_str("        | .ok env' => env := env'; checked := checked + 1\n");
    out.push_str("        | .error ex => throw <| IO.userError s!\"KERNEL REJECT def {nm}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("      | .th n lps ty val =>\n");
    out.push_str("        let nm := ns[n]!\n");
    out.push_str("        if skipExisting && env.contains nm then skipped := skipped + 1 else\n");
    out.push_str("        let d := Declaration.thmDecl { name := nm, levelParams := lps.map (ns[·]!), type := es[ty]!, value := es[val]! }\n");
    out.push_str("        match env.addDeclCore 0 100000 d none true with\n");
    out.push_str("        | .ok env' => env := env'; checked := checked + 1\n");
    out.push_str("        | .error ex => throw <| IO.userError s!\"KERNEL REJECT thm {nm}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("      | .op n lps ty val =>\n");
    out.push_str("        let nm := ns[n]!\n");
    out.push_str("        if skipExisting && env.contains nm then skipped := skipped + 1 else\n");
    out.push_str("        let d := Declaration.opaqueDecl { name := nm, levelParams := lps.map (ns[·]!), type := es[ty]!, value := es[val]!, isUnsafe := false }\n");
    out.push_str("        match env.addDeclCore 0 100000 d none true with\n");
    out.push_str("        | .ok env' => env := env'; checked := checked + 1\n");
    out.push_str("        | .error ex => throw <| IO.userError s!\"KERNEL REJECT opaque {nm}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("      | .qt n =>\n");
    out.push_str("        let nm := ns[n]!\n");
    out.push_str("        if !quotDone then\n");
    out.push_str("          match env.addDeclCore 0 100000 .quotDecl none true with\n");
    out.push_str("          | .ok env' => env := env'; quotDone := true; checked := checked + 1\n");
    out.push_str("          | .error ex => throw <| IO.userError s!\"KERNEL REJECT quot {nm}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("        else if !env.contains nm then\n");
    out.push_str("          throw <| IO.userError s!\"KERNEL REJECT missing quot constant {nm}\"\n");
    out.push_str("      | .ind lps nparams types =>\n");
    out.push_str("        let firstName := match types with | (nid, _, _) :: _ => ns[nid]! | [] => .anonymous\n");
    out.push_str("        if skipExisting && env.contains firstName then skipped := skipped + 1 else\n");
    out.push_str("        let itypes : List InductiveType := types.map fun (nid, ty, cs) =>\n");
    out.push_str("          { name := ns[nid]!, type := es[ty]!, ctors := cs.map fun (cn, ct) => { name := ns[cn]!, type := es[ct]! } }\n");
    out.push_str("        let d := Declaration.inductDecl (lps.map (ns[·]!)) nparams itypes false\n");
    out.push_str("        match env.addDeclCore 0 100000 d none true with\n");
    out.push_str("        | .ok env' => env := env'; checked := checked + 1\n");
    out.push_str("        | .error ex => throw <| IO.userError s!\"KERNEL REJECT inductive {firstName}: {← (ex.toMessageData Options.empty).toString}\"\n");
    out.push_str("  for r in expectedRoots do\n");
    out.push_str("    if !env.contains r then\n");
    out.push_str("      throw <| IO.userError s!\"MISSING ROOT after replay: {r}\"\n");
    out.push_str("  let axSet := collectAxiomsPure env expectedRoots\n");
    out.push_str("  let stdAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]\n");
    out.push_str("  let badAxioms := axSet.toList.filter fun a => !stdAxioms.contains a\n");
    out.push_str("  if !badAxioms.isEmpty then\n");
    out.push_str("    throw <| IO.userError s!\"NON-STANDARD AXIOMS DETECTED: {badAxioms}\"\n");
    out.push_str("  let axSorted := (axSet.toList.map toString).toArray.qsort (· < ·)\n");
    out.push_str("  IO.println s!\"LEAN_KERNEL_ACCEPT checked={checked} skipped={skipped} roots={expectedRoots.length} exprs={es.size} axioms={axSorted.toList}\"\n\n");

    if opts.base_import.is_some() {
        out.push_str("#eval show CoreM Unit from do\n  let env ← getEnv\n  replayIn env true\n\n");
    } else {
        out.push_str("#eval show IO Unit from do\n  let env ← mkEmptyEnvironment\n  replayIn env false\n\n");
    }
    out.push_str("end SbirReplay\n");
    Ok(out)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const FIXTURE: &str = concat!(
        "{\"meta\":{\"format\":\"lean4export\",\"version\":\"3.1.0\"}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"intro\"}}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"isProp\":true,\"allowsLargeElim\":false}],\"ctors\":[{\"name\":2,\"type\":1,\"numFields\":0}],\"recs\":[]}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t1\"}}\n",
        "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":2}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"t2\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
        "{\"ie\":3,\"lam\":{\"name\":5,\"type\":1,\"body\":2,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":4,\"app\":{\"fn\":3,\"arg\":2}}\n",
        "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":1,\"value\":4}}\n",
        "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"main\"}}\n",
        "{\"ie\":5,\"const\":{\"name\":4,\"us\":[]}}\n",
        "{\"thm\":{\"name\":6,\"levelParams\":[],\"type\":1,\"value\":5}}\n",
        "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"unused\"}}\n",
        "{\"ie\":6,\"bvar\":0}\n",
        "{\"ie\":7,\"letE\":{\"name\":5,\"type\":1,\"value\":2,\"body\":2,\"nondep\":false}}\n",
        "{\"ie\":8,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"thm\":{\"name\":7,\"levelParams\":[],\"type\":1,\"value\":7}}\n",
    );

    fn roots(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn json_roundtrip_and_fail_closed_numbers() {
        let j = parse_json("{\"a\":[1,-2,\"x\\u00e9\\n\"],\"b\":{\"c\":true,\"d\":null}}").unwrap();
        let mut s = String::new();
        write_json(&mut s, &j);
        assert_eq!(parse_json(&s).unwrap(), j);
        assert!(parse_json("{\"a\":1.5}").is_err());
        assert!(parse_json("{\"a\":1,\"a\":2}").is_err());
    }

    #[test]
    fn parse_write_parse_is_stable() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        assert_eq!(ir.decls.len(), 5);
        let (nd, _) = write_ndjson(&ir).unwrap();
        let ir2 = parse_ndjson(&nd).unwrap();
        let (nd2, _) = write_ndjson(&ir2).unwrap();
        assert_eq!(nd, nd2);
    }

    #[test]
    fn parser_is_fail_closed() {
        let bad_field = FIXTURE.replace("\"numFields\":0}", "\"numFields\":0,\"evil\":3}");
        assert!(parse_ndjson(&bad_field).is_err());
        let fwd = "{\"ie\":0,\"app\":{\"fn\":1,\"arg\":1}}\n{\"ie\":1,\"bvar\":0}\n";
        assert!(parse_ndjson(fwd).is_err());
        let dup = "{\"ie\":0,\"bvar\":0}\n{\"ie\":0,\"bvar\":1}\n";
        assert!(parse_ndjson(dup).is_err());
        let unk = "{\"weird\":{\"name\":1}}\n";
        assert!(parse_ndjson(unk).is_err());
        let bad_nat = "{\"ie\":0,\"natVal\":\"12a\"}\n";
        assert!(parse_ndjson(bad_nat).is_err());
    }

    #[test]
    fn auto_roots_and_slicing() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let ar = auto_roots(&ir).unwrap();
        assert_eq!(ar, roots(&["t1", "main", "unused"]));
        let (p1, info) = pass1(&ir, &roots(&["main"])).unwrap();
        assert_eq!(p1.decls.len(), 3);
        assert_eq!(info.dropped_decls, 2);
        let pres = verify_preservation(&ir, &p1, &roots(&["main"]), false).unwrap();
        assert!(pres.ok(), "{:?}", pres.mismatches);
    }

    #[test]
    fn dedup_merges_identical_nodes() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        // expr 8 duplicates expr 2 (both `True.intro`), but is unreferenced:
        let p2 = pass2(&ir).unwrap();
        assert!(p2.exprs.len() < ir.exprs.len());
        let pres = verify_preservation(&ir, &p2, &[], false).unwrap();
        assert!(pres.ok(), "{:?}", pres.mismatches);
    }

    #[test]
    fn pass3_beta_and_zeta() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let (p3, st) = pass3(&ir, P3Opts::default()).unwrap();
        assert_eq!(st.beta_const, 1);
        assert_eq!(st.zeta_unused_let, 1);
        let (_, by) = p3.decl_index().unwrap();
        let t2 = &p3.decls[by["t2"]];
        assert!(matches!(&p3.exprs[t2.val().unwrap() as usize], ExprN::Const(..)));
        let pres = verify_preservation(&ir, &p3, &[], true).unwrap();
        assert!(pres.ok(), "{:?}", pres.mismatches);
        assert_eq!(pres.theorem_values_rewritten, 2);
        let strict = verify_preservation(&ir, &p3, &[], false).unwrap();
        assert!(!strict.ok());
    }

    #[test]
    fn pass4_merges_alpha_equal_prop_theorems() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let r = roots(&["t1", "main"]);
        let (p4, st) = pass4(&ir, &r).unwrap();
        assert_eq!(st.prop_theorems, 4);
        assert_eq!(st.duplicate_classes, 1);
        assert_eq!(st.theorems_merged, 3);
        assert_eq!(st.roots_aliased, 1);
        // True, t1, main remain; t2 and unused are gone.
        assert_eq!(p4.decls.len(), 3);
        let pres = verify_preservation(&ir, &p4, &r, true).unwrap();
        assert!(pres.ok(), "{:?}", pres.mismatches);
    }

    #[test]
    fn non_prop_theorems_are_not_merged() {
        // Two "theorems" whose statement is `Prop` itself (a `Type`, not a `Prop`).
        let src = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}\n",
            "{\"thm\":{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":0}}\n",
        );
        let ir = parse_ndjson(src).unwrap();
        let (_, st) = pass4(&ir, &roots(&["a", "b"])).unwrap();
        assert_eq!(st.prop_theorems, 0);
        assert_eq!(st.theorems_merged, 0);
    }

    #[test]
    fn binary_roundtrip_and_tamper_detection() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let bin = encode_binary(&ir);
        let dec = decode_binary(&bin).unwrap();
        assert_eq!(write_ndjson(&ir).unwrap().0, write_ndjson(&dec).unwrap().0);
        for pos in [0usize, 9, bin.len() / 2, bin.len() - 1] {
            let mut t = bin.clone();
            t[pos] ^= 0x01;
            assert!(decode_binary(&t).is_err(), "flip at {} accepted", pos);
        }
        assert!(decode_binary(&bin[..bin.len() - 1]).is_err());
        // Re-sealed structural corruption (valid hash, bad content) is rejected.
        let mut t = bin[..bin.len() - 32].to_vec();
        t.push(0xff);
        let h = sha256(&t);
        t.extend_from_slice(&h);
        assert!(decode_binary(&t).is_err());
    }

    #[test]
    fn full_pipeline_fixture() {
        let run = compress(FIXTURE, Some(roots(&["main"])), P3Opts::default()).unwrap();
        assert!(run.roundtrip_identical);
        assert!(run.preservation.iter().all(|(_, p)| p.ok()));
        let last = run.stages.last().unwrap();
        assert!(last.binary_bytes < run.stages[0].ndjson_bytes);
    }

    #[test]
    fn preservation_detects_forged_statement() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let mut forged = ir.clone();
        let (_, by) = forged.decl_index().unwrap();
        set_field(&mut forged.decls[by["main"]].body, "type", J::Int(0));
        let p = verify_preservation(&ir, &forged, &roots(&["main"]), true).unwrap();
        assert!(!p.ok());
    }

    #[test]
    fn tamper_variants_are_generated() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let v = tamper_variants(&ir).unwrap();
        assert!(v.len() >= 2);
        for (_, m) in &v {
            assert!(write_ndjson(m).is_ok());
        }
    }

    #[test]
    fn sha256_known_vector() {
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    }

    #[test]
    fn emit_lean_produces_clean_replay_script() {
        let ir = parse_ndjson(FIXTURE).unwrap();
        let lean = emit_lean(&ir, &EmitLeanOpts { base_import: None, roots: roots(&["main"]), chunk_size: 4 }).unwrap();
        assert!(lean.contains("import Lean"));
        assert!(lean.contains("env.addDeclCore 0 100000"));
        assert!(lean.contains("mkEmptyEnvironment"));
        assert!(lean.contains("LEAN_KERNEL_ACCEPT"));
        assert!(!lean.contains("sorry"));
        assert!(!lean.contains("native_decide"));
    }
}
