use std::collections::BTreeMap;

use sbir_format::{
    SbirView, Sha256, DEP_FLAG_IS_LOCAL_DECL, FormatError, LVL_IMAX, LVL_MAX, LVL_PARAM,
    LVL_SUCC, LVL_ZERO, NODE_APP, NODE_BVAR, NODE_CONST, NODE_LAM, NODE_LET, NODE_LIT_BITSTRING,
    NODE_LIT_DYADIC, NODE_LIT_NAT, NODE_PI, NODE_PROJ, NODE_SORT,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DepSig {
    pub kind: u8,
    pub flags: u8,
    pub num_lparams: u16,
    pub type_sha256: String,
}

impl DepSig {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"kind\":{},\"flags\":{},\"num_lparams\":{},\"type_sha256\":\"{}\"}}",
            self.kind, self.flags, self.num_lparams, self.type_sha256
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfaceHeader {
    pub decl_digest: String,
    pub deps: Vec<DepSig>,
}

impl IfaceHeader {
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n  \"decl_digest\": \"");
        out.push_str(&self.decl_digest);
        out.push_str("\",\n  \"deps\": [\n");
        for (i, d) in self.deps.iter().enumerate() {
            out.push_str("    ");
            out.push_str(&d.to_json());
            if i + 1 < self.deps.len() {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("  ]\n}\n");
        out
    }

    pub fn from_json(input: &str) -> Result<Self, String> {
        let mut p = JsonParser::new(input);
        p.skip_ws();
        p.expect_char('{')?;
        let mut decl_digest: Option<String> = None;
        let mut deps: Option<Vec<DepSig>> = None;

        p.skip_ws();
        if p.peek() != Some('}') {
            loop {
                p.skip_ws();
                let key = p.parse_string()?;
                p.skip_ws();
                p.expect_char(':')?;
                p.skip_ws();
                match key.as_str() {
                    "decl_digest" => decl_digest = Some(p.parse_string()?),
                    "deps" => deps = Some(p.parse_deps_array()?),
                    _ => return Err(format!("unexpected key '{}'", key)),
                }
                p.skip_ws();
                if p.peek() == Some(',') {
                    p.bump();
                } else {
                    break;
                }
            }
        }
        p.skip_ws();
        p.expect_char('}')?;
        Ok(IfaceHeader {
            decl_digest: decl_digest.ok_or_else(|| "missing decl_digest".to_string())?,
            deps: deps.ok_or_else(|| "missing deps".to_string())?,
        })
    }
}

#[derive(Debug, Clone)]
pub struct IfaceDiff {
    pub compatible: bool,
    pub missing: Vec<DepSig>,
    pub added: Vec<DepSig>,
}

impl IfaceDiff {
    pub fn to_json(&self) -> String {
        let fmt_list = |xs: &[DepSig]| -> String {
            let items: Vec<String> = xs.iter().map(|d| d.to_json()).collect();
            format!("[{}]", items.join(","))
        };
        format!(
            "{{\"compatible\":{},\"missing\":{},\"added\":{}}}",
            self.compatible,
            fmt_list(&self.missing),
            fmt_list(&self.added)
        )
    }
}

pub fn extract_iface(bytes: &[u8]) -> Result<IfaceHeader, FormatError> {
    let view = SbirView::parse(bytes)?;
    let decl_digest = to_hex(&view.header.decl_digest);
    let n_deps = view.dep_count() as usize;
    let mut dep_cache: Vec<Option<[u8; 32]>> = vec![None; n_deps];
    let mut node_cache: Vec<Option<[u8; 32]>> = vec![None; view.node_count() as usize];
    let mut level_cache: Vec<Option<[u8; 32]>> = vec![None; view.level_count() as usize];
    let mut visiting = vec![false; n_deps];

    let mut deps = Vec::with_capacity(n_deps);
    for d_id in 0..view.dep_count() {
        let d = view.dep(d_id).ok_or(FormatError::BadDep(d_id))?;
        let ty_hash = hash_node_canonical(
            &view,
            d.ty_node,
            &mut node_cache,
            &mut level_cache,
            &mut dep_cache,
            &mut visiting,
        )?;
        deps.push(DepSig {
            kind: d.kind,
            flags: d.flags & !DEP_FLAG_IS_LOCAL_DECL,
            num_lparams: d.num_uparams,
            type_sha256: to_hex(&ty_hash),
        });
    }
    deps.sort();
    Ok(IfaceHeader { decl_digest, deps })
}

pub fn diff_ifaces(old: &IfaceHeader, new: &IfaceHeader) -> IfaceDiff {
    let mut new_counts: BTreeMap<&DepSig, usize> = BTreeMap::new();
    for d in &new.deps {
        *new_counts.entry(d).or_insert(0) += 1;
    }

    let mut missing = Vec::new();
    for d in &old.deps {
        match new_counts.get_mut(d) {
            Some(c) if *c > 0 => *c -= 1,
            _ => missing.push(d.clone()),
        }
    }

    let mut old_counts: BTreeMap<&DepSig, usize> = BTreeMap::new();
    for d in &old.deps {
        *old_counts.entry(d).or_insert(0) += 1;
    }
    let mut added = Vec::new();
    for d in &new.deps {
        match old_counts.get_mut(d) {
            Some(c) if *c > 0 => *c -= 1,
            _ => added.push(d.clone()),
        }
    }

    IfaceDiff {
        compatible: missing.is_empty(),
        missing,
        added,
    }
}

fn hash_level_canonical(
    view: &SbirView<'_>,
    lid: u32,
    level_cache: &mut [Option<[u8; 32]>],
) -> Result<[u8; 32], FormatError> {
    if let Some(cached) = level_cache.get(lid as usize).and_then(|x| *x) {
        return Ok(cached);
    }
    let lv = view.level(lid).ok_or(FormatError::BadLevel(lid))?;
    let mut h = Sha256::new();
    h.update_u8(0x20);
    h.update_u8(lv.tag);
    match lv.tag {
        LVL_ZERO => {}
        LVL_PARAM => h.update_u32_le(lv.a),
        LVL_SUCC => {
            let inner = hash_level_canonical(view, lv.a, level_cache)?;
            h.update(&inner);
        }
        LVL_MAX | LVL_IMAX => {
            let a = hash_level_canonical(view, lv.a, level_cache)?;
            let b = hash_level_canonical(view, lv.b, level_cache)?;
            h.update(&a);
            h.update(&b);
        }
        _ => return Err(FormatError::BadLevel(lid)),
    }
    let out = h.finalize();
    level_cache[lid as usize] = Some(out);
    Ok(out)
}

fn hash_dep_canonical(
    view: &SbirView<'_>,
    did: u32,
    node_cache: &mut [Option<[u8; 32]>],
    level_cache: &mut [Option<[u8; 32]>],
    dep_cache: &mut [Option<[u8; 32]>],
    visiting: &mut [bool],
) -> Result<[u8; 32], FormatError> {
    if let Some(cached) = dep_cache.get(did as usize).and_then(|x| *x) {
        return Ok(cached);
    }
    let d = view.dep(did).ok_or(FormatError::BadDep(did))?;
    if visiting[did as usize] {
        let mut h = Sha256::new();
        h.update_u8(0x21);
        h.update_u8(d.kind);
        h.update_u8(d.flags & !DEP_FLAG_IS_LOCAL_DECL);
        h.update_u16_le(d.num_uparams);
        return Ok(h.finalize());
    }
    visiting[did as usize] = true;
    let ty_h = hash_node_canonical(view, d.ty_node, node_cache, level_cache, dep_cache, visiting)?;
    visiting[did as usize] = false;

    let mut h = Sha256::new();
    h.update_u8(0x22);
    h.update_u8(d.kind);
    h.update_u8(d.flags & !DEP_FLAG_IS_LOCAL_DECL);
    h.update_u16_le(d.num_uparams);
    h.update(&ty_h);
    let out = h.finalize();
    dep_cache[did as usize] = Some(out);
    Ok(out)
}

fn hash_node_canonical(
    view: &SbirView<'_>,
    nid: u32,
    node_cache: &mut [Option<[u8; 32]>],
    level_cache: &mut [Option<[u8; 32]>],
    dep_cache: &mut [Option<[u8; 32]>],
    visiting: &mut [bool],
) -> Result<[u8; 32], FormatError> {
    if let Some(cached) = node_cache.get(nid as usize).and_then(|x| *x) {
        return Ok(cached);
    }
    let n = view.node(nid).ok_or(FormatError::BadNode(nid))?;
    let mut h = Sha256::new();
    h.update_u8(0x23);
    h.update_u8(n.tag);
    match n.tag {
        NODE_SORT => {
            let lv = hash_level_canonical(view, n.a, level_cache)?;
            h.update(&lv);
        }
        NODE_BVAR => h.update_u32_le(n.a),
        NODE_CONST => {
            let dh = hash_dep_canonical(view, n.a, node_cache, level_cache, dep_cache, visiting)?;
            h.update(&dh);
            h.update_u32_le(n.c);
            for k in 0..n.c {
                let lid = view.list_elem(n.b + k).ok_or(FormatError::BadNode(nid))?;
                let lh = hash_level_canonical(view, lid, level_cache)?;
                h.update(&lh);
            }
        }
        NODE_APP | NODE_LAM | NODE_PI => {
            let a = hash_node_canonical(view, n.a, node_cache, level_cache, dep_cache, visiting)?;
            let b = hash_node_canonical(view, n.b, node_cache, level_cache, dep_cache, visiting)?;
            h.update(&a);
            h.update(&b);
        }
        NODE_LET => {
            let a = hash_node_canonical(view, n.a, node_cache, level_cache, dep_cache, visiting)?;
            let b = hash_node_canonical(view, n.b, node_cache, level_cache, dep_cache, visiting)?;
            let c = hash_node_canonical(view, n.c, node_cache, level_cache, dep_cache, visiting)?;
            h.update(&a);
            h.update(&b);
            h.update(&c);
        }
        NODE_PROJ => {
            let dh = hash_dep_canonical(view, n.a, node_cache, level_cache, dep_cache, visiting)?;
            let c = hash_node_canonical(view, n.c, node_cache, level_cache, dep_cache, visiting)?;
            h.update(&dh);
            h.update_u32_le(n.b);
            h.update(&c);
        }
        NODE_LIT_NAT => {
            h.update_u32_le(n.b);
            for k in 0..n.b {
                let w = view.limb(n.a + k).ok_or(FormatError::BadNode(nid))?;
                h.update_u32_le(w);
            }
        }
        NODE_LIT_BITSTRING => {
            let bs = view.bitstring(n.a).ok_or(FormatError::BadNode(nid))?;
            h.update_u32_le(bs.bit_len);
            let words = bs.bit_len.div_ceil(32);
            for k in 0..words {
                let w = view.limb(bs.word_off + k).ok_or(FormatError::BadNode(nid))?;
                h.update_u32_le(w);
            }
        }
        NODE_LIT_DYADIC => {
            let dy = view.dyadic(n.a).ok_or(FormatError::BadNode(nid))?;
            h.update_u8(dy.m_sign);
            h.update_u32_le(dy.m_limb_len);
            for k in 0..dy.m_limb_len {
                let w = view.limb(dy.m_limb_off + k).ok_or(FormatError::BadNode(nid))?;
                h.update_u32_le(w);
            }
            h.update_u32_le(dy.m_exp as u32);
            h.update_u32_le(dy.err_limb_len);
            for k in 0..dy.err_limb_len {
                let w = view
                    .limb(dy.err_limb_off + k)
                    .ok_or(FormatError::BadNode(nid))?;
                h.update_u32_le(w);
            }
            h.update_u32_le(dy.err_exp as u32);
        }
        _ => return Err(FormatError::BadNode(nid)),
    }
    let out = h.finalize();
    node_cache[nid as usize] = Some(out);
    Ok(out)
}

fn to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            bytes: s.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<char> {
        self.bytes.get(self.pos).map(|&b| b as char)
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += 1;
        Some(ch)
    }

    fn skip_ws(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_ascii_whitespace() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect_char(&mut self, expected: char) -> Result<(), String> {
        match self.bump() {
            Some(c) if c == expected => Ok(()),
            other => Err(format!("expected '{}', got {:?}", expected, other)),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_char('"')?;
        let mut out = String::new();
        while let Some(c) = self.bump() {
            if c == '"' {
                return Ok(out);
            }
            if c == '\\' {
                let esc = self.bump().ok_or_else(|| "unterminated escape".to_string())?;
                out.push(esc);
            } else {
                out.push(c);
            }
        }
        Err("unterminated string".to_string())
    }

    fn parse_u64(&mut self) -> Result<u64, String> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err("expected integer".to_string());
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .unwrap()
            .parse::<u64>()
            .map_err(|e| e.to_string())
    }

    fn parse_deps_array(&mut self) -> Result<Vec<DepSig>, String> {
        self.expect_char('[')?;
        let mut out = Vec::new();
        self.skip_ws();
        if self.peek() == Some(']') {
            self.bump();
            return Ok(out);
        }
        loop {
            self.skip_ws();
            out.push(self.parse_dep_sig()?);
            self.skip_ws();
            if self.peek() == Some(',') {
                self.bump();
            } else {
                break;
            }
        }
        self.skip_ws();
        self.expect_char(']')?;
        Ok(out)
    }

    fn parse_dep_sig(&mut self) -> Result<DepSig, String> {
        self.expect_char('{')?;
        let mut kind: Option<u8> = None;
        let mut flags: Option<u8> = None;
        let mut num_lparams: Option<u16> = None;
        let mut type_sha256: Option<String> = None;

        self.skip_ws();
        if self.peek() != Some('}') {
            loop {
                self.skip_ws();
                let key = self.parse_string()?;
                self.skip_ws();
                p_expect_colon(self)?;
                self.skip_ws();
                match key.as_str() {
                    "kind" => kind = Some(self.parse_u64()? as u8),
                    "flags" => flags = Some(self.parse_u64()? as u8),
                    "num_lparams" => num_lparams = Some(self.parse_u64()? as u16),
                    "type_sha256" => type_sha256 = Some(self.parse_string()?),
                    _ => return Err(format!("unexpected dep key '{}'", key)),
                }
                self.skip_ws();
                if self.peek() == Some(',') {
                    self.bump();
                } else {
                    break;
                }
            }
        }
        self.skip_ws();
        self.expect_char('}')?;
        Ok(DepSig {
            kind: kind.ok_or_else(|| "missing kind".to_string())?,
            flags: flags.ok_or_else(|| "missing flags".to_string())?,
            num_lparams: num_lparams.ok_or_else(|| "missing num_lparams".to_string())?,
            type_sha256: type_sha256.ok_or_else(|| "missing type_sha256".to_string())?,
        })
    }
}

fn p_expect_colon(p: &mut JsonParser<'_>) -> Result<(), String> {
    p.expect_char(':')
}
