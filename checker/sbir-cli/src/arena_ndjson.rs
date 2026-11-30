//! Clean-room, zero-dependency `lean4export` v3.1+ NDJSON parser, SBIR lowering
//! adapter, and Lean 4 CIC kernel type-checker for the `leanprover/lean-kernel-arena`
//! exit-code protocol.
//!
//! Exit codes:
//! - `0` (`ACCEPT`): all declarations type-checked & verified within fuel/depth limits,
//!   at least 1 declaration, and only standard axioms `{propext, Classical.choice, Quot.sound}`.
//! - `1` (`REJECT`): definite structural, axiom, inductive, quotient, or typing error.
//! - `2` (`DECLINE`): unsupported feature, unknown custom axiom, empty/meta-only stream,
//!   or fuel/depth limit exceeded.

use std::collections::HashMap;
use std::rc::Rc;

use sbir_core::{check_bytes, InconclusiveReason, RejectReason, Verdict};
use sbir_format::*;

use crate::arena_kernel::{
    self, Expr, ExprNode, KernelEnv, Level, PendingCtor, PendingDef, PendingInductive, PendingRec,
    PendingRecRule, QuotKind,
};

/// Minimal recursive-descent JSON value (zero external crates).
#[derive(Clone, Debug)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(HashMap<String, Json>),
}

impl Json {
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Json::Int(i) if *i >= 0 => Some(*i as u64),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&[Json]> {
        match self {
            Json::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&HashMap<String, Json>> {
        match self {
            Json::Obj(m) => Some(m),
            _ => None,
        }
    }
    pub fn get(&self, k: &str) -> Option<&Json> {
        self.as_obj()?.get(k)
    }
}

pub fn parse_json(src: &str) -> Result<Json, String> {
    let mut p = Parser {
        b: src.as_bytes(),
        i: 0,
    };
    let v = p.parse_val(0)?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err("trailing characters in JSON".into());
    }
    Ok(v)
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }
    fn parse_val(&mut self, depth: usize) -> Result<Json, String> {
        if depth > 256 {
            return Err("JSON max depth exceeded".into());
        }
        self.skip_ws();
        match self.peek().ok_or("unexpected EOF")? {
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b'"' => Ok(Json::Str(self.parse_str()?)),
            b't' => {
                self.expect_bytes(b"true")?;
                Ok(Json::Bool(true))
            }
            b'f' => {
                self.expect_bytes(b"false")?;
                Ok(Json::Bool(false))
            }
            b'n' => {
                self.expect_bytes(b"null")?;
                Ok(Json::Null)
            }
            b'-' | b'0'..=b'9' => self.parse_int(),
            c => Err(format!("unexpected byte '{}'", c as char)),
        }
    }
    fn expect_bytes(&mut self, s: &[u8]) -> Result<(), String> {
        if self.b.len() - self.i >= s.len() && &self.b[self.i..self.i + s.len()] == s {
            self.i += s.len();
            Ok(())
        } else {
            Err("unexpected literal".into())
        }
    }
    fn parse_int(&mut self) -> Result<Json, String> {
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i += 1;
        }
        while let Some(b'0'..=b'9') = self.peek() {
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "bad utf8")?;
        let n = s.parse::<i64>().map_err(|_| "bad integer")?;
        Ok(Json::Int(n))
    }
    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected '\"'".into());
        }
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return String::from_utf8(out).map_err(|_| "invalid utf8 in string".into());
            }
            if c == b'\\' {
                let esc = *self.b.get(self.i).ok_or("truncated escape")?;
                self.i += 1;
                match esc {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'/' => out.push(b'/'),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    _ => out.push(esc),
                }
            } else {
                out.push(c);
            }
        }
        Err("unterminated string".into())
    }
    fn parse_arr(&mut self, depth: usize) -> Result<Json, String> {
        self.i += 1; // '['
        let mut out = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(Json::Arr(out));
        }
        loop {
            out.push(self.parse_val(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(Json::Arr(out));
                }
                _ => return Err("expected ',' or ']'".into()),
            }
        }
    }
    fn parse_obj(&mut self, depth: usize) -> Result<Json, String> {
        self.i += 1; // '{'
        let mut map = HashMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.i += 1;
            return Ok(Json::Obj(map));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':'".into());
            }
            self.i += 1;
            let v = self.parse_val(depth)?;
            if map.insert(k, v).is_some() {
                return Err("duplicate JSON object key".into());
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(Json::Obj(map));
                }
                _ => return Err("expected ',' or '}'".into()),
            }
        }
    }
}

#[derive(Clone, Debug)]
enum ExportLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

#[derive(Clone, Debug)]
enum ExportExpr {
    BVar(u64),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u64, u64),
    Lam(u64, u64),
    ForallE(u64, u64),
    LetE(u64, u64, u64),
    Proj(u64, u64, u64),
    MData(u64),
    NatVal(u64),
}


/// Maximum expression nesting depth the adapter lowers before declining.
const MAX_EXPR_DEPTH: u32 = 4096;
/// Maximum universe-level nesting depth the adapter lowers before declining.
const MAX_LEVEL_DEPTH: u32 = 256;

/// The three axioms Lean's standard library relies on.
const STD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Early exit from the adapter: a verdict plus a human-readable note.
type Exit = (Verdict, String);

fn reject_line(line_no: usize, msg: &str) -> Exit {
    (
        Verdict::Reject {
            reason: RejectReason::BadDecl,
            loc: line_no as u32,
        },
        format!("line {}: {}", line_no + 1, msg),
    )
}

fn decline_line(line_no: usize, reason: sbir_core::InconclusiveReason, msg: &str) -> Exit {
    (
        Verdict::Inconclusive {
            reason,
            loc: line_no as u32,
        },
        format!("line {}: {}", line_no + 1, msg),
    )
}

/// Required non-negative integer field.
fn req_u64(o: &Json, k: &str, line_no: usize) -> Result<u64, Exit> {
    o.get(k)
        .and_then(|v| v.as_u64())
        .ok_or_else(|| reject_line(line_no, &format!("missing or non-integer field '{}'", k)))
}

/// Optional array of non-negative integers; any non-integer element is an error.
fn u64_vec(v: Option<&Json>, k: &str, line_no: usize) -> Result<Vec<u64>, Exit> {
    match v {
        None => Ok(Vec::new()),
        Some(x) => {
            let arr = x
                .as_arr()
                .ok_or_else(|| reject_line(line_no, &format!("field '{}' is not an array", k)))?;
            let mut out = Vec::with_capacity(arr.len());
            for e in arr {
                out.push(e.as_u64().ok_or_else(|| {
                    reject_line(line_no, &format!("field '{}' has a non-integer element", k))
                })?);
            }
            Ok(out)
        }
    }
}

struct Env {
    names: HashMap<u64, String>,
    levels: HashMap<u64, ExportLevel>,
    exprs: HashMap<u64, ExportExpr>,
    name_to_dep: HashMap<u64, u32>,
    /// Number of universe parameters of each dependency.
    dep_nparams: HashMap<u32, usize>,
    /// Mapping from NDJSON name id to `KernelEnv` declaration id.
    name_to_kernel_id: HashMap<u64, usize>,
    declared: std::collections::HashSet<String>,
}

impl Env {
    /// Register a declaration name; duplicates and anonymous names are rejected.
    fn declare(&mut self, nid: u64, line_no: usize) -> Result<String, Exit> {
        let nm = self
            .names
            .get(&nid)
            .cloned()
            .ok_or_else(|| reject_line(line_no, &format!("undeclared name id {}", nid)))?;
        if nm.is_empty() {
            return Err(reject_line(line_no, "declaration with the anonymous name"));
        }
        if !self.declared.insert(nm.clone()) {
            return Err(reject_line(line_no, &format!("duplicate declaration '{}'", nm)));
        }
        Ok(nm)
    }

    fn bind(&mut self, nid: u64, dep_id: u32, nparams: usize) {
        self.name_to_dep.insert(nid, dep_id);
        self.dep_nparams.insert(dep_id, nparams);
    }
}

/// Check a `lean4export` v3.1+ NDJSON stream with both SBIR structural guards
/// and the `arena_kernel` Lean 4 CIC type-checker.
pub fn check_lean4export_ndjson(text: &str) -> Exit {
    match check_inner(text) {
        Err(exit) => exit,
        Ok((bytes, decl_count, non_std_axioms)) => match check_bytes(&bytes) {
            Verdict::Accept(receipt) => {
                if decl_count == 0 {
                    return (
                        Verdict::Inconclusive {
                            reason: InconclusiveReason::Unsupported,
                            loc: 0,
                        },
                        "DECLINED: stream contains no declarations".into(),
                    );
                }
                if !non_std_axioms.is_empty() {
                    return (
                        Verdict::Inconclusive {
                            reason: InconclusiveReason::Unsupported,
                            loc: 0,
                        },
                        format!(
                            "DECLINED: non-standard axioms present: {:?}",
                            non_std_axioms
                        ),
                    );
                }
                (
                    Verdict::Accept(receipt),
                    format!("ACCEPTED: {} declarations kernel-verified", decl_count),
                )
            }
            reject @ Verdict::Reject { .. } => (
                reject,
                "REJECTED by a structural check of the lowered export".into(),
            ),
            other => (
                other,
                "DECLINED by structural check".into(),
            ),
        },
    }
}

fn check_inner(text: &str) -> Result<(Vec<u8>, u32, Vec<String>), Exit> {
    let mut env = Env {
        names: HashMap::new(),
        levels: HashMap::new(),
        exprs: HashMap::new(),
        name_to_dep: HashMap::new(),
        dep_nparams: HashMap::new(),
        name_to_kernel_id: HashMap::new(),
        declared: std::collections::HashSet::new(),
    };
    env.names.insert(0, String::new());
    env.levels.insert(0, ExportLevel::Zero);

    let mut kenv = KernelEnv::new();
    let mut b = SbirBuilder::new();
    let mut decl_count: u32 = 0;

    for (line_no, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let j = parse_json(line)
            .map_err(|e| reject_line(line_no, &format!("NDJSON parse error: {}", e)))?;
        let obj = j
            .as_obj()
            .ok_or_else(|| reject_line(line_no, "record is not a JSON object"))?;

        let indexed = ["in", "il", "ie"].iter().any(|k| obj.contains_key(*k));
        if obj.len() != if indexed { 2 } else { 1 } {
            return Err(reject_line(line_no, "ambiguous or malformed top-level record"));
        }

        // 1. Metadata line
        if obj.contains_key("meta") {
            continue;
        }

        // 2. Internalized name. References must point to earlier ids.
        if let Some(v) = obj.get("in") {
            let nid = v
                .as_u64()
                .ok_or_else(|| reject_line(line_no, "non-integer name id"))?;
            if env.names.contains_key(&nid) {
                return Err(reject_line(line_no, &format!("name id {} defined twice", nid)));
            }
            let (pre_obj, is_num) = if let Some(s) = j.get("str") {
                (s, false)
            } else if let Some(n) = j.get("num") {
                (n, true)
            } else {
                return Err(reject_line(line_no, "name record without 'str' or 'num'"));
            };
            let pre = req_u64(pre_obj, "pre", line_no)?;
            let p = env
                .names
                .get(&pre)
                .cloned()
                .ok_or_else(|| reject_line(line_no, &format!("name prefix {} not defined earlier", pre)))?;
            let part = if is_num {
                req_u64(pre_obj, "i", line_no)?.to_string()
            } else {
                pre_obj
                    .get("str")
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| reject_line(line_no, "name component is not a string"))?
                    .to_string()
            };
            let full = if p.is_empty() { part } else { format!("{}.{}", p, part) };
            env.names.insert(nid, full);
            continue;
        }

        // 3. Internalized level. References must point to earlier ids.
        if let Some(v) = obj.get("il") {
            let lid = v
                .as_u64()
                .ok_or_else(|| reject_line(line_no, "non-integer level id"))?;
            if env.levels.contains_key(&lid) {
                return Err(reject_line(line_no, &format!("level id {} defined twice", lid)));
            }
            let earlier = |x: u64| -> Result<u64, Exit> {
                if env.levels.contains_key(&x) {
                    Ok(x)
                } else {
                    Err(reject_line(line_no, &format!("level {} not defined earlier", x)))
                }
            };
            let pair = |k: &str| -> Result<(u64, u64), Exit> {
                let arr = j
                    .get(k)
                    .and_then(|v| v.as_arr())
                    .ok_or_else(|| reject_line(line_no, "bad level pair"))?;
                if arr.len() != 2 {
                    return Err(reject_line(line_no, &format!("bad {} level", k)));
                }
                let a = arr[0]
                    .as_u64()
                    .ok_or_else(|| reject_line(line_no, "non-integer level operand"))?;
                let c = arr[1]
                    .as_u64()
                    .ok_or_else(|| reject_line(line_no, "non-integer level operand"))?;
                Ok((a, c))
            };
            let lv = if let Some(a) = j.get("succ") {
                let a = a
                    .as_u64()
                    .ok_or_else(|| reject_line(line_no, "non-integer level operand"))?;
                ExportLevel::Succ(earlier(a)?)
            } else if j.get("max").is_some() {
                let (a, c) = pair("max")?;
                ExportLevel::Max(earlier(a)?, earlier(c)?)
            } else if j.get("imax").is_some() {
                let (a, c) = pair("imax")?;
                ExportLevel::IMax(earlier(a)?, earlier(c)?)
            } else if let Some(p) = j.get("param") {
                let p = p
                    .as_u64()
                    .ok_or_else(|| reject_line(line_no, "non-integer level param name"))?;
                ExportLevel::Param(p)
            } else {
                return Err(reject_line(line_no, "unknown level kind"));
            };
            env.levels.insert(lid, lv);
            continue;
        }

        // 4. Internalized expression. References must point to earlier ids,
        //    which rules out cycles.
        if let Some(v) = obj.get("ie") {
            let eid = v
                .as_u64()
                .ok_or_else(|| reject_line(line_no, "non-integer expr id"))?;
            if env.exprs.contains_key(&eid) {
                return Err(reject_line(line_no, &format!("expr id {} defined twice", eid)));
            }
            let e_ref = |o: &Json, k: &str| -> Result<u64, Exit> {
                let x = req_u64(o, k, line_no)?;
                if env.exprs.contains_key(&x) {
                    Ok(x)
                } else {
                    Err(reject_line(line_no, &format!("expr {} not defined earlier", x)))
                }
            };
            let ex = if let Some(k) = j.get("bvar") {
                ExportExpr::BVar(
                    k.as_u64()
                        .ok_or_else(|| reject_line(line_no, "non-integer bvar index"))?,
                )
            } else if let Some(lv) = j.get("sort") {
                let lv = lv
                    .as_u64()
                    .ok_or_else(|| reject_line(line_no, "non-integer sort level"))?;
                if !env.levels.contains_key(&lv) {
                    return Err(reject_line(line_no, &format!("level {} not defined earlier", lv)));
                }
                ExportExpr::Sort(lv)
            } else if let Some(c) = j.get("const") {
                let n = req_u64(c, "name", line_no)?;
                let us = u64_vec(c.get("us"), "us", line_no)?;
                for &u in &us {
                    if !env.levels.contains_key(&u) {
                        return Err(reject_line(line_no, &format!("level {} not defined earlier", u)));
                    }
                }
                ExportExpr::Const(n, us)
            } else if let Some(a) = j.get("app") {
                ExportExpr::App(e_ref(a, "fn")?, e_ref(a, "arg")?)
            } else if let Some(l) = j.get("lam") {
                // Binder name and binderInfo are stripped.
                ExportExpr::Lam(e_ref(l, "type")?, e_ref(l, "body")?)
            } else if let Some(f) = j.get("forallE") {
                ExportExpr::ForallE(e_ref(f, "type")?, e_ref(f, "body")?)
            } else if let Some(lt) = j.get("letE") {
                ExportExpr::LetE(e_ref(lt, "type")?, e_ref(lt, "value")?, e_ref(lt, "body")?)
            } else if let Some(pr) = j.get("proj") {
                ExportExpr::Proj(
                    req_u64(pr, "typeName", line_no)?,
                    req_u64(pr, "idx", line_no)?,
                    e_ref(pr, "struct")?,
                )
            } else if let Some(md) = j.get("mdata") {
                // Presentation metadata is stripped.
                ExportExpr::MData(e_ref(md, "expr")?)
            } else if let Some(ns) = j.get("natVal") {
                let ns = ns
                    .as_str()
                    .ok_or_else(|| reject_line(line_no, "natVal is not a string"))?;
                match ns.parse::<u64>() {
                    Ok(v) => ExportExpr::NatVal(v),
                    Err(_) => {
                        return Err(decline_line(
                            line_no,
                            sbir_core::InconclusiveReason::LimbOverflow,
                            "natVal exceeds u64 in the NDJSON adapter",
                        ))
                    }
                }
            } else if j.get("strVal").is_some() {
                return Err(decline_line(
                    line_no,
                    sbir_core::InconclusiveReason::Unsupported,
                    "strVal declined (string literals are outside Core SBIR v1)",
                ));
            } else {
                return Err(reject_line(line_no, "unknown expr kind"));
            };
            env.exprs.insert(eid, ex);
            continue;
        }

        // 5. Declarations.
        if let Some(ax) = j.get("axiom") {
            let nid = req_u64(ax, "name", line_no)?;
            let nm = env.declare(nid, line_no)?;
            let uparams = u64_vec(ax.get("levelParams"), "levelParams", line_no)?;
            let ty_id = req_u64(ax, "type", line_no)?;
            let ty_node = lower_decl_expr(&mut b, &env, &uparams, ty_id, line_no)?;
            let k_ty = lower_kernel_decl_expr(&env, &uparams, ty_id, line_no)?;
            let kid = arena_kernel::verify_axiom(&mut kenv, nm.clone(), uparams.len(), k_ty, line_no)
                .map_err(|e| e.into_exit())?;
            env.name_to_kernel_id.insert(nid, kid);

            let is_forbidden = arena_kernel::is_forbidden_axiom(&nm);
            let flags = if is_forbidden {
                DEP_FLAG_FORBIDDEN_AXIOM
            } else if STD_AXIOMS.contains(&nm.as_str()) {
                DEP_FLAG_IS_STD_AXIOM
            } else {
                0
            };
            let uparams_len = u16::try_from(uparams.len())
                .map_err(|_| reject_line(line_no, "too many universe params"))?;
            let dep_id = b.add_dep(DEP_AXIOM, flags, uparams_len, ty_node, NONE, &[], 0, 0, 0);
            env.bind(nid, dep_id, uparams.len());
            decl_count += 1;
            continue;
        }

        if let Some(df) = j.get("def").or_else(|| j.get("thm")) {
            let is_thm = j.get("thm").is_some();
            if j.get("def").is_some() && is_thm {
                return Err(reject_line(line_no, "record is both 'def' and 'thm'"));
            }
            if let Some(safety) = df.get("safety").and_then(|v| v.as_str()) {
                if safety != "safe" {
                    return Err(decline_line(
                        line_no,
                        InconclusiveReason::Unsupported,
                        &format!("non-safe definition '{}' ({}) declined", df.get("name").and_then(|v| v.as_u64()).unwrap_or(0), safety),
                    ));
                }
            }
            let nid = req_u64(df, "name", line_no)?;
            let nm = env.declare(nid, line_no)?;
            let uparams = u64_vec(df.get("levelParams"), "levelParams", line_no)?;
            let ty_id = req_u64(df, "type", line_no)?;
            let val_id = req_u64(df, "value", line_no)?;
            let ty_node = lower_decl_expr(&mut b, &env, &uparams, ty_id, line_no)?;
            let val_node = lower_decl_expr(&mut b, &env, &uparams, val_id, line_no)?;

            let k_ty = lower_kernel_decl_expr(&env, &uparams, ty_id, line_no)?;
            let k_val = lower_kernel_decl_expr(&env, &uparams, val_id, line_no)?;
            let (height, is_opaque) = parse_def_hints(df.get("hints"));
            let kid = arena_kernel::verify_def_or_thm(
                &mut kenv,
                PendingDef {
                    name: nm,
                    nparams: uparams.len(),
                    ty: k_ty,
                    value: k_val,
                    is_thm,
                    height,
                    is_opaque,
                },
                line_no,
            )
            .map_err(|e| e.into_exit())?;
            env.name_to_kernel_id.insert(nid, kid);

            let uparams_len = u16::try_from(uparams.len())
                .map_err(|_| reject_line(line_no, "too many universe params"))?;
            let dep_id = b.add_dep(
                if is_thm { DEP_THM } else { DEP_DEF },
                0,
                uparams_len,
                ty_node,
                val_node,
                &[],
                0,
                0,
                0,
            );
            env.bind(nid, dep_id, uparams.len());
            decl_count += 1;
            continue;
        }

        if let Some(ind) = j.get("inductive") {
            let types = match ind.get("types").and_then(|v| v.as_arr()) {
                Some(t) if t.len() == 1 => t,
                Some([]) => {
                    return Err(reject_line(line_no, "inductive group with no types"))
                }
                _ => {
                    return Err(decline_line(
                        line_no,
                        sbir_core::InconclusiveReason::Unsupported,
                        "mutual inductive group declined by the NDJSON adapter",
                    ))
                }
            };
            let t0 = &types[0];
            if matches!(t0.get("isUnsafe"), Some(Json::Bool(true))) {
                return Err(decline_line(
                    line_no,
                    InconclusiveReason::Unsupported,
                    "unsafe inductive declined",
                ));
            }
            let ind_nid = req_u64(t0, "name", line_no)?;
            let ind_nm = env.declare(ind_nid, line_no)?;
            let uparams = u64_vec(t0.get("levelParams"), "levelParams", line_no)?;
            let ty_id = req_u64(t0, "type", line_no)?;
            let np = u32::try_from(req_u64(t0, "numParams", line_no)?)
                .map_err(|_| reject_line(line_no, "numParams overflow"))?;
            let ni = u32::try_from(req_u64(t0, "numIndices", line_no)?)
                .map_err(|_| reject_line(line_no, "numIndices overflow"))?;
            let uparams_len = u16::try_from(uparams.len())
                .map_err(|_| reject_line(line_no, "too many universe params"))?;
            let ctors = ind
                .get("ctors")
                .and_then(|v| v.as_arr())
                .map(|a| a.to_vec())
                .unwrap_or_default();
            let num_ctors = u32::try_from(ctors.len())
                .map_err(|_| reject_line(line_no, "too many ctors"))?;

            // Whether the type lives in Prop is derived from the type itself,
            // never taken from the export's `isProp` flag. A universe-polymorphic
            // `Sort u` inductive (PUnit/PEmpty/PLift) has `nonzero == None` and
            // is NOT Prop (`is_prop = false`).
            let mut nz_memo: HashMap<u64, Option<bool>> = HashMap::new();
            let nonzero = match result_sort_level(&env, ty_id) {
                Some(lid) => level_nonzero(&env, lid, 0, &mut nz_memo),
                None => {
                    return Err(reject_line(line_no, "inductive type does not end in a Sort"));
                }
            };
            let is_prop = nonzero == Some(false);
            // An export whose own `isProp` flag contradicts the type is malformed.
            match (t0.get("isProp"), nonzero) {
                (Some(Json::Bool(true)), Some(true)) | (Some(Json::Bool(false)), Some(false)) => {
                    return Err(reject_line(line_no, "isProp flag contradicts the inductive's result sort"));
                }
                (Some(Json::Bool(_)), _) | (None, _) => {}
                (Some(_), _) => return Err(reject_line(line_no, "isProp is not a boolean")),
            }
            // Large elimination is a claim the structural guard in
            // sbir-inductive must justify for Prop inductives.
            let allows_large = match t0.get("allowsLargeElim") {
                Some(Json::Bool(x)) => *x,
                Some(_) => return Err(reject_line(line_no, "allowsLargeElim is not a boolean")),
                None => !is_prop,
            };

            let ty_node = lower_decl_expr(&mut b, &env, &uparams, ty_id, line_no)?;
            let ind_dep_id = u32::try_from(b.deps.len())
                .map_err(|_| reject_line(line_no, "dep count overflow"))?;
            let mut ctor_dep_ids: Vec<u32> = Vec::with_capacity(ctors.len());
            for k in 0..num_ctors {
                let cid = ind_dep_id
                    .checked_add(1)
                    .and_then(|v| v.checked_add(k))
                    .ok_or_else(|| reject_line(line_no, "ctor dep id overflow"))?;
                ctor_dep_ids.push(cid);
            }
            let mut ind_flags = 0u8;
            if is_prop {
                ind_flags |= DEP_FLAG_IS_PROP_IND;
            }
            if allows_large {
                ind_flags |= DEP_FLAG_ALLOWS_LARGE_ELIM;
            }
            b.add_dep(
                DEP_INDUCTIVE,
                ind_flags,
                uparams_len,
                ty_node,
                NONE,
                &ctor_dep_ids,
                np,
                ni,
                num_ctors,
            );
            env.bind(ind_nid, ind_dep_id, uparams.len());

            // Reserve kernel_id for the inductive so ctors & recs can reference it
            let provisional_ind_kid = kenv.decls.len();
            env.name_to_kernel_id.insert(ind_nid, provisional_ind_kid);
            let k_ind_ty = lower_kernel_decl_expr(&env, &uparams, ty_id, line_no)?;

            let mut pending_ctors: Vec<PendingCtor> = Vec::with_capacity(ctors.len());
            let mut ctor_nids: Vec<u64> = Vec::with_capacity(ctors.len());
            for (cidx, c) in ctors.iter().enumerate() {
                if matches!(c.get("isUnsafe"), Some(Json::Bool(true))) {
                    return Err(decline_line(line_no, InconclusiveReason::Unsupported, "unsafe constructor"));
                }
                let cnid = req_u64(c, "name", line_no)?;
                let cnm = env.declare(cnid, line_no)?;
                let cty_id = req_u64(c, "type", line_no)?;
                let nf = u32::try_from(req_u64(c, "numFields", line_no)?)
                    .map_err(|_| reject_line(line_no, "numFields overflow"))?;
                let cidx_u32 = u32::try_from(cidx)
                    .map_err(|_| reject_line(line_no, "ctor index overflow"))?;
                let cty_node = lower_decl_expr(&mut b, &env, &uparams, cty_id, line_no)?;
                let cdep = b.add_dep(
                    DEP_CTOR,
                    if is_prop { DEP_FLAG_IS_PROP_IND } else { 0 },
                    uparams_len,
                    cty_node,
                    NONE,
                    &[],
                    ind_dep_id,
                    cidx_u32,
                    nf,
                );
                env.bind(cnid, cdep, uparams.len());

                let k_cty = lower_kernel_decl_expr(&env, &uparams, cty_id, line_no)?;
                pending_ctors.push(PendingCtor {
                    name: cnm,
                    ty: k_cty,
                    num_fields: nf as usize,
                });
                ctor_nids.push(cnid);
            }

            // Reserve kernel_ids for ctors (they are added right after ind_id)
            for (i, &cnid) in ctor_nids.iter().enumerate() {
                env.name_to_kernel_id.insert(cnid, provisional_ind_kid + 1 + i);
            }

            let recs_arr = ind
                .get("recs")
                .and_then(|v| v.as_arr())
                .map(|a| a.to_vec())
                .unwrap_or_default();
            // Reserve kernel_ids for recs before lowering their types/rules so
            // recursive recursor rules (e.g. Nat.rec) can reference the recursor itself.
            struct RecMeta {
                nid: u64,
                name: String,
                uparams: Vec<u64>,
                ty_id: u64,
                num_motives: usize,
                num_minors: usize,
                is_k: bool,
                rules: Vec<Json>,
            }
            let mut rec_meta: Vec<RecMeta> = Vec::with_capacity(recs_arr.len());
            for (r_idx, r) in recs_arr.iter().enumerate() {
                if matches!(r.get("isUnsafe"), Some(Json::Bool(true))) {
                    return Err(decline_line(line_no, InconclusiveReason::Unsupported, "unsafe recursor"));
                }
                for (key, expected) in [("numParams", np), ("numIndices", ni)] {
                    if r.get(key).is_some() && req_u64(r, key, line_no)? != u64::from(expected) {
                        return Err(reject_line(line_no, "recursor arity disagrees with its family"));
                    }
                }
                let rnid = req_u64(r, "name", line_no)?;
                let rnm = env.declare(rnid, line_no)?;
                let r_uparams = u64_vec(r.get("levelParams"), "levelParams", line_no)?;
                let r_ty_id = req_u64(r, "type", line_no)?;
                let r_num_motives = req_u64(r, "numMotives", line_no)? as usize;
                let r_num_minors = req_u64(r, "numMinors", line_no)? as usize;
                let r_is_k = matches!(r.get("k"), Some(Json::Bool(true)));
                let rules_arr = r
                    .get("rules")
                    .and_then(|v| v.as_arr())
                    .map(|a| a.to_vec())
                    .unwrap_or_default();
                env.name_to_kernel_id
                    .insert(rnid, provisional_ind_kid + 1 + ctor_nids.len() + r_idx);
                rec_meta.push(RecMeta {
                    nid: rnid,
                    name: rnm,
                    uparams: r_uparams,
                    ty_id: r_ty_id,
                    num_motives: r_num_motives,
                    num_minors: r_num_minors,
                    is_k: r_is_k,
                    rules: rules_arr,
                });
            }

            let mut pending_recs: Vec<PendingRec> = Vec::with_capacity(rec_meta.len());
            let mut rec_nids: Vec<(u64, usize, u32)> = Vec::with_capacity(rec_meta.len());
            for rm in rec_meta {
                let RecMeta {
                    nid: rnid,
                    name: rnm,
                    uparams: r_uparams,
                    ty_id: r_ty_id,
                    num_motives: r_num_motives,
                    num_minors: r_num_minors,
                    is_k: r_is_k,
                    rules: rules_arr,
                } = rm;
                let r_ty_node = lower_decl_expr(&mut b, &env, &r_uparams, r_ty_id, line_no)?;
                let r_up_len = u16::try_from(r_uparams.len())
                    .map_err(|_| reject_line(line_no, "too many rec universe params"))?;
                let r_dep_id = b.add_dep(DEP_AXIOM, 0, r_up_len, r_ty_node, NONE, &[], 0, 0, 0);
                env.bind(rnid, r_dep_id, r_uparams.len());

                let k_r_ty = lower_kernel_decl_expr(&env, &r_uparams, r_ty_id, line_no)?;
                let mut pending_rules = Vec::with_capacity(rules_arr.len());
                for rr in &rules_arr {
                    let rr_ctor_nid = req_u64(rr, "ctor", line_no)?;
                    let rr_ctor_name = env
                        .names
                        .get(&rr_ctor_nid)
                        .cloned()
                        .ok_or_else(|| reject_line(line_no, "rec rule references unknown ctor"))?;
                    let rr_nfields = req_u64(rr, "nfields", line_no)? as usize;
                    let rr_rhs_id = req_u64(rr, "rhs", line_no)?;
                    let k_rhs = lower_kernel_decl_expr(&env, &r_uparams, rr_rhs_id, line_no)?;
                    pending_rules.push(PendingRecRule {
                        ctor_name: rr_ctor_name,
                        nfields: rr_nfields,
                        rhs: k_rhs,
                    });
                }
                pending_recs.push(PendingRec {
                    name: rnm,
                    nparams: r_uparams.len(),
                    ty: k_r_ty,
                    num_motives: r_num_motives,
                    num_minors: r_num_minors,
                    is_k: r_is_k,
                    rules: pending_rules,
                });
                rec_nids.push((rnid, r_uparams.len(), r_dep_id));
            }

            let (_ind_kid, ctor_kids, rec_kids) = arena_kernel::verify_inductive(
                &mut kenv,
                PendingInductive {
                    name: ind_nm,
                    nparams: uparams.len(),
                    ty: k_ind_ty,
                    num_params: np as usize,
                    num_indices: ni as usize,
                    allows_large_elim: allows_large,
                    ctors: pending_ctors,
                    recs: pending_recs,
                },
                line_no,
            )
            .map_err(|e| e.into_exit())?;

            for (cnid, ckid) in ctor_nids.into_iter().zip(ctor_kids) {
                env.name_to_kernel_id.insert(cnid, ckid);
            }
            for ((rnid, _, _), rkid) in rec_nids.into_iter().zip(rec_kids) {
                env.name_to_kernel_id.insert(rnid, rkid);
            }

            decl_count += 1;
            continue;
        }

        if let Some(qt) = j.get("quot") {
            let nid = req_u64(qt, "name", line_no)?;
            let nm = env.declare(nid, line_no)?;
            let uparams = u64_vec(qt.get("levelParams"), "levelParams", line_no)?;
            let ty_id = req_u64(qt, "type", line_no)?;
            let ty_node = lower_decl_expr(&mut b, &env, &uparams, ty_id, line_no)?;
            let quot_kind: u32 = match qt.get("kind").and_then(|v| v.as_str()) {
                Some("type") => 0,
                Some("ctor") => 1,
                Some("lift") => 2,
                Some("ind") => 3,
                _ => match qt.get("kind").and_then(|v| v.as_u64()) {
                    Some(k) if k <= 3 => k as u32,
                    Some(_) => return Err(reject_line(line_no, "unknown quot kind")),
                    None => match nm.as_str() {
                        "Quot" => 0,
                        "Quot.mk" => 1,
                        "Quot.lift" => 2,
                        "Quot.ind" => 3,
                        _ => return Err(reject_line(line_no, "unknown quot kind")),
                    },
                },
            };
            let k_kind = match quot_kind {
                0 => QuotKind::Type,
                1 => QuotKind::Ctor,
                2 => QuotKind::Lift,
                _ => QuotKind::Ind,
            };
            let k_ty = lower_kernel_decl_expr(&env, &uparams, ty_id, line_no)?;
            let kid = arena_kernel::verify_quot(&mut kenv, nm, uparams.len(), k_ty, k_kind, line_no)
                .map_err(|e| e.into_exit())?;
            env.name_to_kernel_id.insert(nid, kid);

            let dep_id = b.add_dep(DEP_QUOT, 0, uparams.len() as u16, ty_node, NONE, &[], quot_kind, 0, 0);
            env.bind(nid, dep_id, uparams.len());
            decl_count += 1;
            continue;
        }

        // Anything else (`opaque`, unknown record kinds) is outside what the
        // adapter handles. Skipping it silently would let unchecked content
        // through, so the whole stream is declined.
        let mut keys: Vec<&str> = obj.keys().map(|k| k.as_str()).collect();
        keys.sort_unstable();
        return Err(decline_line(
            line_no,
            sbir_core::InconclusiveReason::Unsupported,
            &format!("unsupported record kind {:?}", keys),
        ));
    }

    Ok((b.build(), decl_count, kenv.non_std_axioms))
}

fn parse_def_hints(hints: Option<&Json>) -> (u32, bool) {
    match hints {
        Some(Json::Str(s)) => match s.as_str() {
            "abbrev" => (u32::MAX, false),
            "opaque" => (0, true),
            _ => (1, false),
        },
        Some(Json::Obj(m)) => {
            if let Some(h) = m.get("regular").and_then(|v| v.as_u64()) {
                (h as u32, false)
            } else {
                (1, false)
            }
        }
        _ => (1, false),
    }
}

fn lower_kernel_decl_expr(
    env: &Env,
    uparams: &[u64],
    eid: u64,
    line_no: usize,
) -> Result<Expr, Exit> {
    let mut memo: HashMap<u64, Expr> = HashMap::new();
    let mut lv_memo: HashMap<u64, Rc<Level>> = HashMap::new();
    lower_kernel_expr(env, uparams, eid, 0, &mut memo, &mut lv_memo).map_err(|e| match e {
        LowerErr::Bad(msg) => reject_line(line_no, &msg),
        LowerErr::TooDeep => decline_line(
            line_no,
            InconclusiveReason::AstDepthLimit,
            "expression or level nesting exceeds the adapter's depth limit",
        ),
    })
}

fn lower_kernel_level(
    env: &Env,
    uparams: &[u64],
    lid: u64,
    depth: u32,
    memo: &mut HashMap<u64, Rc<Level>>,
) -> Result<Rc<Level>, LowerErr> {
    if let Some(cached) = memo.get(&lid) {
        return Ok(cached.clone());
    }
    if depth > MAX_LEVEL_DEPTH {
        return Err(LowerErr::TooDeep);
    }
    let lv = env
        .levels
        .get(&lid)
        .ok_or_else(|| LowerErr::Bad(format!("missing level {}", lid)))?;
    let res = match *lv {
        ExportLevel::Zero => Level::zero(),
        ExportLevel::Succ(a) => {
            let la = lower_kernel_level(env, uparams, a, depth + 1, memo)?;
            Level::succ(la)
        }
        ExportLevel::Max(a, c) => {
            let la = lower_kernel_level(env, uparams, a, depth + 1, memo)?;
            let lc = lower_kernel_level(env, uparams, c, depth + 1, memo)?;
            Level::max(la, lc)
        }
        ExportLevel::IMax(a, c) => {
            let la = lower_kernel_level(env, uparams, a, depth + 1, memo)?;
            let lc = lower_kernel_level(env, uparams, c, depth + 1, memo)?;
            Level::imax(la, lc)
        }
        ExportLevel::Param(p) => {
            let idx = uparams
                .iter()
                .position(|&x| x == p)
                .ok_or_else(|| LowerErr::Bad(format!("unbound level param {}", p)))?;
            Level::param(idx)
        }
    };
    memo.insert(lid, res.clone());
    Ok(res)
}

fn lower_kernel_expr(
    env: &Env,
    uparams: &[u64],
    eid: u64,
    depth: u32,
    memo: &mut HashMap<u64, Expr>,
    lv_memo: &mut HashMap<u64, Rc<Level>>,
) -> Result<Expr, LowerErr> {
    if let Some(n) = memo.get(&eid) {
        return Ok(n.clone());
    }
    if depth > MAX_EXPR_DEPTH {
        return Err(LowerErr::TooDeep);
    }
    let d = depth + 1;
    let ex = env
        .exprs
        .get(&eid)
        .ok_or_else(|| LowerErr::Bad(format!("missing expr {}", eid)))?;
    let node = match ex {
        ExportExpr::BVar(k) => {
            let k = u32::try_from(*k).map_err(|_| LowerErr::Bad("bvar index too large".into()))?;
            Rc::new(ExprNode::BVar(k))
        }
        ExportExpr::Sort(lv) => {
            let l = lower_kernel_level(env, uparams, *lv, 0, lv_memo)?;
            Rc::new(ExprNode::Sort(l))
        }
        ExportExpr::Const(nid, us) => {
            let &kid = env
                .name_to_kernel_id
                .get(nid)
                .ok_or_else(|| LowerErr::Bad(format!("undeclared const name id {}", nid)))?;
            let mut ls = Vec::with_capacity(us.len());
            for &u in us {
                ls.push(lower_kernel_level(env, uparams, u, 0, lv_memo)?);
            }
            Rc::new(ExprNode::Const(kid, ls))
        }
        ExportExpr::App(f, a) => {
            let nf = lower_kernel_expr(env, uparams, *f, d, memo, lv_memo)?;
            let na = lower_kernel_expr(env, uparams, *a, d, memo, lv_memo)?;
            Rc::new(ExprNode::App(nf, na))
        }
        ExportExpr::Lam(t, body) => {
            let nt = lower_kernel_expr(env, uparams, *t, d, memo, lv_memo)?;
            let nb = lower_kernel_expr(env, uparams, *body, d, memo, lv_memo)?;
            Rc::new(ExprNode::Lam(nt, nb))
        }
        ExportExpr::ForallE(t, body) => {
            let nt = lower_kernel_expr(env, uparams, *t, d, memo, lv_memo)?;
            let nb = lower_kernel_expr(env, uparams, *body, d, memo, lv_memo)?;
            Rc::new(ExprNode::Pi(nt, nb))
        }
        ExportExpr::LetE(t, v, body) => {
            let nt = lower_kernel_expr(env, uparams, *t, d, memo, lv_memo)?;
            let nv = lower_kernel_expr(env, uparams, *v, d, memo, lv_memo)?;
            let nb = lower_kernel_expr(env, uparams, *body, d, memo, lv_memo)?;
            Rc::new(ExprNode::Let(nt, nv, nb))
        }
        ExportExpr::Proj(ind_nid, idx, s) => {
            let &ind_kid = env
                .name_to_kernel_id
                .get(ind_nid)
                .ok_or_else(|| LowerErr::Bad(format!("undeclared proj ind {}", ind_nid)))?;
            let idx = u32::try_from(*idx).map_err(|_| LowerErr::Bad("proj index too large".into()))?;
            let ns = lower_kernel_expr(env, uparams, *s, d, memo, lv_memo)?;
            Rc::new(ExprNode::Proj(ind_kid, idx, ns))
        }
        ExportExpr::MData(inner) => lower_kernel_expr(env, uparams, *inner, d, memo, lv_memo)?,
        ExportExpr::NatVal(v) => Rc::new(ExprNode::NatVal(*v)),
    };
    memo.insert(eid, node.clone());
    Ok(node)
}

/// Result sort of a declaration type, after stripping `forallE` and `mdata`.
fn result_sort_level(env: &Env, mut eid: u64) -> Option<u64> {
    for _ in 0..=MAX_EXPR_DEPTH {
        match env.exprs.get(&eid)? {
            ExportExpr::ForallE(_, body) => eid = *body,
            ExportExpr::MData(inner) => eid = *inner,
            ExportExpr::Sort(l) => return Some(*l),
            _ => return None,
        }
    }
    None
}

/// `Some(true)`: definitely nonzero for every assignment of parameters.
/// `Some(false)`: definitely zero. `None`: depends on parameters.
fn level_nonzero(
    env: &Env,
    lid: u64,
    depth: u32,
    memo: &mut HashMap<u64, Option<bool>>,
) -> Option<bool> {
    if let Some(&cached) = memo.get(&lid) {
        return cached;
    }
    if depth > MAX_LEVEL_DEPTH {
        return None;
    }
    let res = match env.levels.get(&lid)? {
        ExportLevel::Zero => Some(false),
        ExportLevel::Succ(_) => Some(true),
        ExportLevel::Param(_) => None,
        ExportLevel::Max(a, c) => {
            match (
                level_nonzero(env, *a, depth + 1, memo),
                level_nonzero(env, *c, depth + 1, memo),
            ) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        // imax a b is zero exactly when b is zero.
        ExportLevel::IMax(_, c) => level_nonzero(env, *c, depth + 1, memo),
    };
    memo.insert(lid, res);
    res
}

fn lower_decl_expr(
    b: &mut SbirBuilder,
    env: &Env,
    uparams: &[u64],
    eid: u64,
    line_no: usize,
) -> Result<u32, Exit> {
    let mut memo: HashMap<u64, u32> = HashMap::new();
    let mut lv_memo: HashMap<u64, u32> = HashMap::new();
    lower_export_expr(b, env, uparams, eid, 0, &mut memo, &mut lv_memo).map_err(|e| match e {
        LowerErr::Bad(msg) => reject_line(line_no, &msg),
        LowerErr::TooDeep => decline_line(
            line_no,
            sbir_core::InconclusiveReason::AstDepthLimit,
            "expression or level nesting exceeds the adapter's depth limit",
        ),
    })
}

enum LowerErr {
    Bad(String),
    TooDeep,
}

fn lower_export_level(
    b: &mut SbirBuilder,
    env: &Env,
    uparams: &[u64],
    lid: u64,
    depth: u32,
    memo: &mut HashMap<u64, u32>,
) -> Result<u32, LowerErr> {
    if let Some(&cached) = memo.get(&lid) {
        return Ok(cached);
    }
    if depth > MAX_LEVEL_DEPTH {
        return Err(LowerErr::TooDeep);
    }
    let lv = env
        .levels
        .get(&lid)
        .ok_or_else(|| LowerErr::Bad(format!("missing level {}", lid)))?;
    let res = match *lv {
        ExportLevel::Zero => b.add_level_zero(),
        ExportLevel::Succ(a) => {
            let la = lower_export_level(b, env, uparams, a, depth + 1, memo)?;
            b.add_level_succ(la)
        }
        ExportLevel::Max(a, c) => {
            let la = lower_export_level(b, env, uparams, a, depth + 1, memo)?;
            let lc = lower_export_level(b, env, uparams, c, depth + 1, memo)?;
            b.add_level_max(la, lc)
        }
        ExportLevel::IMax(a, c) => {
            let la = lower_export_level(b, env, uparams, a, depth + 1, memo)?;
            let lc = lower_export_level(b, env, uparams, c, depth + 1, memo)?;
            b.add_level_imax(la, lc)
        }
        ExportLevel::Param(p) => {
            let idx = uparams
                .iter()
                .position(|&x| x == p)
                .ok_or_else(|| LowerErr::Bad(format!("unbound level param {}", p)))?;
            let idx_u32 = u32::try_from(idx)
                .map_err(|_| LowerErr::Bad("level param index overflow".into()))?;
            b.add_level_param(idx_u32)
        }
    };
    memo.insert(lid, res);
    Ok(res)
}

/// Lower one expression. Shared subterms are lowered once per declaration
/// (`memo`), so a DAG-shaped export does not blow up exponentially.
fn lower_export_expr(
    b: &mut SbirBuilder,
    env: &Env,
    uparams: &[u64],
    eid: u64,
    depth: u32,
    memo: &mut HashMap<u64, u32>,
    lv_memo: &mut HashMap<u64, u32>,
) -> Result<u32, LowerErr> {
    if let Some(&n) = memo.get(&eid) {
        return Ok(n);
    }
    if depth > MAX_EXPR_DEPTH {
        return Err(LowerErr::TooDeep);
    }
    let d = depth + 1;
    let ex = env
        .exprs
        .get(&eid)
        .ok_or_else(|| LowerErr::Bad(format!("missing expr {}", eid)))?;
    let node = match ex {
        ExportExpr::BVar(k) => {
            let k = u32::try_from(*k).map_err(|_| LowerErr::Bad("bvar index too large".into()))?;
            b.add_bvar(k)
        }
        ExportExpr::Sort(lv) => {
            let l = lower_export_level(b, env, uparams, *lv, 0, lv_memo)?;
            b.add_sort(l)
        }
        ExportExpr::Const(nid, us) => {
            let &dep_id = env
                .name_to_dep
                .get(nid)
                .ok_or_else(|| LowerErr::Bad(format!("undeclared const name id {}", nid)))?;
            let expected = env.dep_nparams.get(&dep_id).copied().unwrap_or(usize::MAX);
            if us.len() != expected {
                return Err(LowerErr::Bad(format!(
                    "constant applied to {} universe levels, declared with {}",
                    us.len(),
                    expected
                )));
            }
            let mut ls = Vec::with_capacity(us.len());
            for &u in us {
                ls.push(lower_export_level(b, env, uparams, u, 0, lv_memo)?);
            }
            b.add_const(dep_id, &ls)
        }
        ExportExpr::App(f, a) => {
            let nf = lower_export_expr(b, env, uparams, *f, d, memo, lv_memo)?;
            let na = lower_export_expr(b, env, uparams, *a, d, memo, lv_memo)?;
            b.add_app(nf, na)
        }
        ExportExpr::Lam(t, body) => {
            let nt = lower_export_expr(b, env, uparams, *t, d, memo, lv_memo)?;
            let nb = lower_export_expr(b, env, uparams, *body, d, memo, lv_memo)?;
            b.add_lam(nt, nb)
        }
        ExportExpr::ForallE(t, body) => {
            let nt = lower_export_expr(b, env, uparams, *t, d, memo, lv_memo)?;
            let nb = lower_export_expr(b, env, uparams, *body, d, memo, lv_memo)?;
            b.add_pi(nt, nb)
        }
        ExportExpr::LetE(t, v, body) => {
            let nt = lower_export_expr(b, env, uparams, *t, d, memo, lv_memo)?;
            let nv = lower_export_expr(b, env, uparams, *v, d, memo, lv_memo)?;
            let nb = lower_export_expr(b, env, uparams, *body, d, memo, lv_memo)?;
            b.add_let(nt, nv, nb)
        }
        ExportExpr::Proj(ind_nid, idx, s) => {
            let &ind_id = env
                .name_to_dep
                .get(ind_nid)
                .ok_or_else(|| LowerErr::Bad(format!("undeclared proj ind {}", ind_nid)))?;
            let idx = u32::try_from(*idx).map_err(|_| LowerErr::Bad("proj index too large".into()))?;
            let ns = lower_export_expr(b, env, uparams, *s, d, memo, lv_memo)?;
            b.add_proj(ind_id, idx, ns)
        }
        ExportExpr::MData(inner) => lower_export_expr(b, env, uparams, *inner, d, memo, lv_memo)?,
        ExportExpr::NatVal(v) => b.add_lit_nat_u64(*v),
    };
    memo.insert(eid, node);
    Ok(node)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sort_u_inductive_punit_not_rejected_as_prop() {
        // Minimal lean4export NDJSON for `inductive PUnit.{u} : Sort u | unit : PUnit`
        let ndjson = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"PUnit\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"unit\"}}\n",
            "{\"il\":1,\"param\":1}\n",
            "{\"ie\":0,\"sort\":1}\n",
            "{\"ie\":1,\"const\":{\"name\":2,\"us\":[1]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":2,\"levelParams\":[1],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3]}],\"ctors\":[{\"name\":3,\"type\":1,\"numFields\":0}]}}\n"
        );
        let (verdict, summary) = check_lean4export_ndjson(ndjson);
        assert!(
            matches!(verdict, Verdict::Accept(_)),
            "Sort u inductive PUnit should be accepted, got {:?} ({})",
            verdict,
            summary
        );
    }
}
