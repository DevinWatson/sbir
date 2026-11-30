use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

// ---------------------------------------------------------------------------
// 16-byte flat CompactExpr & 12-byte CompactLevel
// ---------------------------------------------------------------------------

pub const TAG_BVAR: u8 = 0;
pub const TAG_SORT: u8 = 1;
pub const TAG_CONST: u8 = 2;
pub const TAG_APP: u8 = 3;
pub const TAG_LAM: u8 = 4;
pub const TAG_FORALLE: u8 = 5;
pub const TAG_LETE: u8 = 6;
pub const TAG_PROJ: u8 = 7;
pub const TAG_NATVAL: u8 = 8;
pub const TAG_STRVAL: u8 = 9;
pub const TAG_MDATA: u8 = 10;

pub const BI_DEFAULT: u8 = 0;
pub const BI_IMPLICIT: u8 = 1;
pub const BI_STRICT_IMPLICIT: u8 = 2;
pub const BI_INST_IMPLICIT: u8 = 3;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompactExpr {
    pub tag: u8,
    pub flags: u8,
    pub aux: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

const _: () = assert!(std::mem::size_of::<CompactExpr>() == 16);

pub const LVL_ZERO: u8 = 0;
pub const LVL_SUCC: u8 = 1;
pub const LVL_MAX: u8 = 2;
pub const LVL_IMAX: u8 = 3;
pub const LVL_PARAM: u8 = 4;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompactLevel {
    pub tag: u8,
    pub _pad: [u8; 3],
    pub a: u32,
    pub b: u32,
}

const _: () = assert!(std::mem::size_of::<CompactLevel>() == 12);

// ---------------------------------------------------------------------------
// Dense + Sparse External ID Map (u64 -> u32)
// ---------------------------------------------------------------------------

struct ExtIdMap {
    dense: Vec<u32>,
    sparse_keys: Vec<u64>,
    sparse_vals: Vec<u32>,
    sparse_count: usize,
}

impl ExtIdMap {
    fn new(initial_dense: usize) -> Self {
        Self {
            dense: vec![u32::MAX; initial_dense],
            sparse_keys: Vec::new(),
            sparse_vals: Vec::new(),
            sparse_count: 0,
        }
    }

    #[inline]
    fn get(&self, ext: u64) -> Option<u32> {
        let idx = ext as usize;
        if ext < 2_000_000_000 && idx < self.dense.len() {
            let v = self.dense[idx];
            if v != u32::MAX {
                return Some(v);
            }
        }
        if self.sparse_keys.is_empty() {
            return None;
        }
        let mask = self.sparse_keys.len() - 1;
        let mut slot = (splitmix64(ext) as usize) & mask;
        loop {
            let k = self.sparse_keys[slot];
            if k == ext {
                return Some(self.sparse_vals[slot]);
            }
            if k == u64::MAX {
                return None;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, ext: u64, val: u32) {
        if ext < 2_000_000_000 && (ext as usize) <= self.dense.len().saturating_add(4_000_000) {
            let idx = ext as usize;
            if idx >= self.dense.len() {
                let new_len = (idx + 1).next_power_of_two().max(idx + 1);
                self.dense.resize(new_len, u32::MAX);
            }
            self.dense[idx] = val;
            return;
        }
        self.insert_sparse(ext, val);
    }

    fn insert_sparse(&mut self, ext: u64, val: u32) {
        if self.sparse_keys.is_empty() {
            self.sparse_keys.resize(1024, u64::MAX);
            self.sparse_vals.resize(1024, u32::MAX);
        } else if (self.sparse_count + 1) * 10 >= self.sparse_keys.len() * 7 {
            let new_cap = self.sparse_keys.len() * 2;
            let mut nk = vec![u64::MAX; new_cap];
            let mut nv = vec![u32::MAX; new_cap];
            let mask = new_cap - 1;
            for i in 0..self.sparse_keys.len() {
                let k = self.sparse_keys[i];
                if k != u64::MAX {
                    let mut s = (splitmix64(k) as usize) & mask;
                    while nk[s] != u64::MAX {
                        s = (s + 1) & mask;
                    }
                    nk[s] = k;
                    nv[s] = self.sparse_vals[i];
                }
            }
            self.sparse_keys = nk;
            self.sparse_vals = nv;
        }
        let mask = self.sparse_keys.len() - 1;
        let mut slot = (splitmix64(ext) as usize) & mask;
        loop {
            let k = self.sparse_keys[slot];
            if k == ext || k == u64::MAX {
                if k == u64::MAX {
                    self.sparse_count += 1;
                }
                self.sparse_keys[slot] = ext;
                self.sparse_vals[slot] = val;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }
}

// ---------------------------------------------------------------------------
// Hierarchical Name Table (zero-String-per-node)
// ---------------------------------------------------------------------------

pub const NAME_ANON: u8 = 0;
pub const NAME_STR: u8 = 1;
pub const NAME_NUM: u8 = 2;

#[derive(Clone, Copy, Debug)]
pub struct NameEntry {
    pub parent: u32,
    pub kind: u8,
    pub str_off: u32,
    pub str_len: u32,
    pub num_val: u64,
}

pub struct NameTable {
    pub entries: Vec<NameEntry>,
    pub bytes: Vec<u8>,
}

impl NameTable {
    pub fn new() -> Self {
        Self {
            entries: vec![NameEntry {
                parent: 0,
                kind: NAME_ANON,
                str_off: 0,
                str_len: 0,
                num_val: 0,
            }],
            bytes: Vec::new(),
        }
    }

    pub fn push_str(&mut self, parent: u32, s: &[u8]) -> u32 {
        let off = self.bytes.len() as u32;
        let len = s.len() as u32;
        self.bytes.extend_from_slice(s);
        let id = self.entries.len() as u32;
        self.entries.push(NameEntry {
            parent,
            kind: NAME_STR,
            str_off: off,
            str_len: len,
            num_val: 0,
        });
        id
    }

    pub fn push_num(&mut self, parent: u32, num_val: u64) -> u32 {
        let id = self.entries.len() as u32;
        self.entries.push(NameEntry {
            parent,
            kind: NAME_NUM,
            str_off: 0,
            str_len: 0,
            num_val,
        });
        id
    }

    pub fn full_name_into(&self, mut nid: u32, out: &mut String, stack: &mut Vec<u32>) {
        out.clear();
        stack.clear();
        while nid != 0 && (nid as usize) < self.entries.len() {
            stack.push(nid);
            let p = self.entries[nid as usize].parent;
            if p == nid {
                break;
            }
            nid = p;
        }
        for (i, &id) in stack.iter().rev().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let e = &self.entries[id as usize];
            match e.kind {
                NAME_STR => {
                    let s = &self.bytes[e.str_off as usize..(e.str_off + e.str_len) as usize];
                    out.push_str(&String::from_utf8_lossy(s));
                }
                NAME_NUM => {
                    use std::fmt::Write;
                    let _ = write!(out, "{}", e.num_val);
                }
                _ => {}
            }
        }
    }

    pub fn full_name(&self, nid: u32) -> String {
        let mut out = String::new();
        let mut stack = Vec::new();
        self.full_name_into(nid, &mut out, &mut stack);
        out
    }
}

// ---------------------------------------------------------------------------
// Declarations & Inductive Groups
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BigDeclKind {
    Axiom,
    Def,
    Thm,
    IndType,
    Ctor,
    Rec,
    Quot,
    Opaque,
}

pub const HINT_NONE: u8 = 0;
pub const HINT_OPAQUE: u8 = 1;
pub const HINT_ABBREV: u8 = 2;
pub const HINT_REGULAR: u8 = 3;

pub const SAFETY_SAFE: u8 = 0;
pub const SAFETY_UNSAFE: u8 = 1;
pub const SAFETY_PARTIAL: u8 = 2;

pub const QUOT_TYPE: u8 = 0;
pub const QUOT_CTOR: u8 = 1;
pub const QUOT_LIFT: u8 = 2;
pub const QUOT_IND: u8 = 3;

#[derive(Clone, Debug)]
pub struct BigDecl {
    pub id: u32,
    pub name_idx: u32,
    pub kind: BigDeclKind,
    pub level_params: Vec<u32>,
    pub all_names: Vec<u32>,
    pub ty: u32,
    pub val: u32, // u32::MAX if none
    pub alive: bool,
    pub protected: bool,
    pub is_unsafe: bool,
    pub hints: u8,
    pub hints_regular: u32,
    pub safety: u8,
    pub quot_kind: u8,
    pub ind_group: u32, // u32::MAX if not part of an inductive group
}

#[derive(Clone, Debug)]
pub struct IndTypeExtra {
    pub decl_id: u32,
    pub ctors: Vec<u32>, // name_idx of constructors
    pub num_params: u32,
    pub num_indices: u32,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
}

#[derive(Clone, Debug)]
pub struct CtorExtra {
    pub decl_id: u32,
    pub induct_name: u32,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor_name: u32,
    pub nfields: u32,
    pub rhs: u32,
}

#[derive(Clone, Debug)]
pub struct RecExtra {
    pub decl_id: u32,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub k: bool,
    pub rules: Vec<RecRule>,
}

#[derive(Clone, Debug)]
pub struct InductiveGroup {
    pub types: Vec<IndTypeExtra>,
    pub ctors: Vec<CtorExtra>,
    pub recs: Vec<RecExtra>,
}

/// v3 Pass 2B: how to rebuild a use of a hypothesis-permuted duplicate
/// theorem as a permutation adapter around the canonical theorem.
/// (canon_ty, orig_doms[(name, binder_info, dom_ty)], perm[new_pos] = orig_pos)
pub type PermCanon = (u32, Vec<(u32, u8, u32)>, Vec<usize>);

#[derive(Clone, Debug)]
pub struct PermAdapterInfo {
    pub canon_name: u32,
    pub dup_lps: Vec<u32>,
    pub dup_doms: Vec<(u32, u8, u32)>,
    pub perm_dup: Vec<usize>,
    pub perm_canon: Vec<usize>,
}

// ---------------------------------------------------------------------------
// Flat Bitset
// ---------------------------------------------------------------------------

struct BitSet {
    words: Vec<u64>,
    dirty: Vec<u32>,
    full_dirty: bool,
}

impl BitSet {
    fn new(n_bits: usize) -> Self {
        Self {
            words: vec![0u64; n_bits.div_ceil(64)],
            dirty: Vec::with_capacity(1024),
            full_dirty: false,
        }
    }

    fn clear(&mut self) {
        if self.full_dirty {
            self.words.fill(0);
            self.dirty.clear();
            self.full_dirty = false;
        } else {
            for &wi in &self.dirty {
                self.words[wi as usize] = 0;
            }
            self.dirty.clear();
        }
    }

    #[inline]
    fn insert(&mut self, idx: usize) -> bool {
        let wi = idx >> 6;
        let mask = 1u64 << (idx & 63);
        let old = self.words[wi];
        if (old & mask) != 0 {
            return false;
        }
        self.words[wi] = old | mask;
        if old == 0 && !self.full_dirty {
            if self.dirty.len() * 8 >= self.words.len() {
                self.full_dirty = true;
                self.dirty.clear();
            } else {
                self.dirty.push(wi as u32);
            }
        }
        true
    }
}

// ---------------------------------------------------------------------------
// Hashing helpers
// ---------------------------------------------------------------------------

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline]
fn hash_combine(h: u64, v: u64) -> u64 {
    splitmix64(
        h ^ v
            .wrapping_add(0x9E37_79B9_7F4A_7C15)
            .wrapping_add(h << 6)
            .wrapping_add(h >> 2),
    )
}

// ---------------------------------------------------------------------------
// CompactArena
// ---------------------------------------------------------------------------

pub struct CompactArena {
    pub meta_line: Option<String>,
    pub names: NameTable,
    pub levels: Vec<CompactLevel>,
    pub exprs: Vec<CompactExpr>,
    pub level_pool: Vec<u32>,
    pub aux_u32_pool: Vec<u32>,
    pub lit_bytes: Vec<u8>,
    pub decls: Vec<BigDecl>,
    pub ind_groups: Vec<InductiveGroup>,
    pub name_to_decl: Vec<u32>,
    // Special known NameIds (u32::MAX if absent)
    pub nid_id: u32,
    pub nid_eq_refl: u32,
    pub nid_eq_symm: u32,
    pub nid_eq_trans: u32,
    pub nid_eq_mp: u32,
    pub nid_eq_mpr: u32,
    // v3 (Pass 3B) special names
    pub nid_eq_rec: u32,
    pub nid_eq_ndrec: u32,
    pub nid_eq_rec_on: u32,
    pub nid_eq_ndrec_on: u32,
    pub nid_congr_arg: u32,
    pub nid_function_comp: u32,
    pub nid_prod_fst: u32,
    pub nid_prod_snd: u32,
    pub nid_prod_mk: u32,
    // v3 rewrite statistics (Pass 3B rule firings)
    pub stat_eq_rec_refl: usize,
    pub stat_congr_arg_refl: usize,
    pub stat_function_comp: usize,
    pub stat_prod_const_proj: usize,
    pub stat_proj_ctor: usize,
    pub stat_symm_refl: usize,
    // ctor name_idx -> (induct name_idx, num_params, num_fields) for Proj/ctor iota
    pub ctor_info: HashMap<u32, (u32, u32, u32)>,
}

impl CompactArena {
    pub fn new() -> Self {
        Self {
            meta_line: None,
            names: NameTable::new(),
            levels: vec![CompactLevel {
                tag: LVL_ZERO,
                _pad: [0; 3],
                a: 0,
                b: 0,
            }],
            exprs: Vec::new(),
            level_pool: Vec::new(),
            aux_u32_pool: Vec::new(),
            lit_bytes: Vec::new(),
            decls: Vec::new(),
            ind_groups: Vec::new(),
            name_to_decl: vec![u32::MAX],
            nid_id: u32::MAX,
            nid_eq_refl: u32::MAX,
            nid_eq_symm: u32::MAX,
            nid_eq_trans: u32::MAX,
            nid_eq_mp: u32::MAX,
            nid_eq_mpr: u32::MAX,
            nid_eq_rec: u32::MAX,
            nid_eq_ndrec: u32::MAX,
            nid_eq_rec_on: u32::MAX,
            nid_eq_ndrec_on: u32::MAX,
            nid_congr_arg: u32::MAX,
            nid_function_comp: u32::MAX,
            nid_prod_fst: u32::MAX,
            nid_prod_snd: u32::MAX,
            nid_prod_mk: u32::MAX,
            stat_eq_rec_refl: 0,
            stat_congr_arg_refl: 0,
            stat_function_comp: 0,
            stat_prod_const_proj: 0,
            stat_proj_ctor: 0,
            stat_symm_refl: 0,
            ctor_info: HashMap::new(),
        }
    }

    #[inline]
    fn push_expr(&mut self, e: CompactExpr) -> u32 {
        let id = self.exprs.len() as u32;
        self.exprs.push(e);
        id
    }

    #[inline]
    fn push_level(&mut self, lv: CompactLevel) -> u32 {
        let id = self.levels.len() as u32;
        self.levels.push(lv);
        id
    }

    #[inline]
    fn decl_of_name(&self, name_idx: u32) -> Option<u32> {
        let idx = name_idx as usize;
        if idx < self.name_to_decl.len() {
            let d = self.name_to_decl[idx];
            if d != u32::MAX {
                return Some(d);
            }
        }
        None
    }

    fn detect_special_names(&mut self) {
        let mut buf = String::new();
        let mut stack = Vec::new();
        for nid in 1..self.names.entries.len() as u32 {
            let e = &self.names.entries[nid as usize];
            if e.kind != NAME_STR {
                continue;
            }
            let seg = &self.names.bytes[e.str_off as usize..(e.str_off + e.str_len) as usize];
            if !matches!(
                seg,
                b"id" | b"refl"
                    | b"symm"
                    | b"trans"
                    | b"mp"
                    | b"mpr"
                    | b"rec"
                    | b"ndrec"
                    | b"recOn"
                    | b"ndrecOn"
                    | b"congrArg"
                    | b"comp"
                    | b"fst"
                    | b"snd"
                    | b"mk"
            ) {
                continue;
            }
            self.names.full_name_into(nid, &mut buf, &mut stack);
            match buf.as_str() {
                "id" => self.nid_id = nid,
                "Eq.refl" => self.nid_eq_refl = nid,
                "Eq.symm" => self.nid_eq_symm = nid,
                "Eq.trans" => self.nid_eq_trans = nid,
                "Eq.mp" => self.nid_eq_mp = nid,
                "Eq.mpr" => self.nid_eq_mpr = nid,
                "Eq.rec" => self.nid_eq_rec = nid,
                "Eq.ndrec" => self.nid_eq_ndrec = nid,
                "Eq.recOn" => self.nid_eq_rec_on = nid,
                "Eq.ndrecOn" => self.nid_eq_ndrec_on = nid,
                "congrArg" => self.nid_congr_arg = nid,
                "Function.comp" => self.nid_function_comp = nid,
                "Prod.fst" => self.nid_prod_fst = nid,
                "Prod.snd" => self.nid_prod_snd = nid,
                "Prod.mk" => self.nid_prod_mk = nid,
                _ => {}
            }
        }
    }

    #[inline]
    fn expr_let_triple(&self, e: &CompactExpr) -> (u32, u32, u32) {
        let off = e.b as usize;
        (
            self.aux_u32_pool[off],
            self.aux_u32_pool[off + 1],
            self.aux_u32_pool[off + 2],
        )
    }

    #[inline]
    fn const_levels(&self, e: &CompactExpr) -> &[u32] {
        let off = e.b as usize;
        let len = e.c as usize;
        &self.level_pool[off..off + len]
    }

    // -----------------------------------------------------------------------
    // Fast Zero-Copy Streaming NDJSON Ingest
    // -----------------------------------------------------------------------

    pub fn from_ndjson_reader<R: BufRead>(mut reader: R) -> Result<Self, String> {
        let mut arena = Self::new();
        let mut name_map = ExtIdMap::new(65536);
        name_map.insert(0, 0);
        let mut level_map = ExtIdMap::new(16384);
        level_map.insert(0, 0);
        let mut expr_map = ExtIdMap::new(131072);

        let mut line_buf: Vec<u8> = Vec::with_capacity(4096);
        let mut str_scratch: Vec<u8> = Vec::with_capacity(256);
        let mut str_scratch2: Vec<u8> = Vec::with_capacity(256);
        let mut u64_scratch: Vec<u64> = Vec::with_capacity(32);
        let mut line_no: usize = 0;

        loop {
            line_buf.clear();
            let n = reader
                .read_until(b'\n', &mut line_buf)
                .map_err(|e| format!("I/O error at line {}: {}", line_no + 1, e))?;
            if n == 0 {
                break;
            }
            line_no += 1;
            let trimmed = trim_ascii(&line_buf);
            if trimmed.is_empty() {
                continue;
            }

            arena
                .parse_ndjson_line(
                    trimmed,
                    line_no,
                    &mut name_map,
                    &mut level_map,
                    &mut expr_map,
                    &mut str_scratch,
                    &mut str_scratch2,
                    &mut u64_scratch,
                )
                .map_err(|e| format!("line {}: {}", line_no, e))?;
        }

        arena.name_to_decl.resize(arena.names.entries.len(), u32::MAX);
        for d in &arena.decls {
            if (d.name_idx as usize) < arena.name_to_decl.len() {
                arena.name_to_decl[d.name_idx as usize] = d.id;
            }
        }
        arena.detect_special_names();
        Ok(arena)
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_ndjson_line(
        &mut self,
        line: &[u8],
        _line_no: usize,
        name_map: &mut ExtIdMap,
        level_map: &mut ExtIdMap,
        expr_map: &mut ExtIdMap,
        str_scratch: &mut Vec<u8>,
        str_scratch2: &mut Vec<u8>,
        u64_scratch: &mut Vec<u64>,
    ) -> Result<(), String> {
        let mut c = JsonCursor::new(line);
        c.expect(b'{')?;
        c.skip_ws();
        if c.peek() == Some(b'}') {
            return Ok(());
        }

        // Record-level accumulators
        let mut in_id: Option<u64> = None;
        let mut in_str: Option<(u64, Vec<u8>)> = None;
        let mut in_num: Option<(u64, u64)> = None;

        let mut il_id: Option<u64> = None;
        let mut il_val: Option<CompactLevel> = None;

        let mut ie_id: Option<u64> = None;
        let mut ie_val: Option<CompactExpr> = None;

        loop {
            c.skip_ws();
            c.parse_string_into(str_scratch)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();

            match str_scratch.as_slice() {
                b"meta" => {
                    c.skip_value()?;
                    if self.meta_line.is_none() {
                        self.meta_line = Some(String::from_utf8_lossy(line).into_owned());
                    }
                }
                b"in" => {
                    in_id = Some(c.parse_u64()?);
                }
                b"str" => {
                    let (pre, bytes) = parse_in_str(&mut c, str_scratch2)?;
                    in_str = Some((pre, bytes.to_vec()));
                }
                b"num" => {
                    let (pre, idx) = parse_in_num(&mut c, str_scratch2)?;
                    in_num = Some((pre, idx));
                }
                b"il" => {
                    il_id = Some(c.parse_u64()?);
                }
                b"succ" => {
                    let a = c.parse_u64()?;
                    let ia = level_map.get(a).ok_or("unknown level in succ")?;
                    il_val = Some(CompactLevel {
                        tag: LVL_SUCC,
                        _pad: [0; 3],
                        a: ia,
                        b: 0,
                    });
                }
                b"max" => {
                    let (a, b) = parse_u64_pair(&mut c)?;
                    let ia = level_map.get(a).ok_or("unknown level in max")?;
                    let ib = level_map.get(b).ok_or("unknown level in max")?;
                    il_val = Some(CompactLevel {
                        tag: LVL_MAX,
                        _pad: [0; 3],
                        a: ia,
                        b: ib,
                    });
                }
                b"imax" => {
                    let (a, b) = parse_u64_pair(&mut c)?;
                    let ia = level_map.get(a).ok_or("unknown level in imax")?;
                    let ib = level_map.get(b).ok_or("unknown level in imax")?;
                    il_val = Some(CompactLevel {
                        tag: LVL_IMAX,
                        _pad: [0; 3],
                        a: ia,
                        b: ib,
                    });
                }
                b"param" => {
                    let p = c.parse_u64()?;
                    let ip = name_map.get(p).ok_or("unknown name in param")?;
                    il_val = Some(CompactLevel {
                        tag: LVL_PARAM,
                        _pad: [0; 3],
                        a: ip,
                        b: 0,
                    });
                }
                b"ie" => {
                    ie_id = Some(c.parse_u64()?);
                }
                b"bvar" => {
                    let idx = c.parse_u64()? as u32;
                    ie_val = Some(CompactExpr {
                        tag: TAG_BVAR,
                        flags: 0,
                        aux: 0,
                        a: idx,
                        b: 0,
                        c: 0,
                    });
                }
                b"sort" => {
                    let lv = c.parse_u64()?;
                    let ilv = level_map.get(lv).ok_or("unknown level in sort")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_SORT,
                        flags: 0,
                        aux: 0,
                        a: ilv,
                        b: 0,
                        c: 0,
                    });
                }
                b"const" => {
                    let (name, us) = parse_const_obj(&mut c, str_scratch2, u64_scratch)?;
                    let iname = name_map.get(name).ok_or("unknown name in const")?;
                    let off = self.level_pool.len() as u32;
                    let len = us.len() as u32;
                    for &u in us {
                        let iu = level_map.get(u).ok_or("unknown level in const.us")?;
                        self.level_pool.push(iu);
                    }
                    ie_val = Some(CompactExpr {
                        tag: TAG_CONST,
                        flags: 0,
                        aux: 0,
                        a: iname,
                        b: off,
                        c: len,
                    });
                }
                b"app" => {
                    let (f, a) = parse_app_obj(&mut c, str_scratch2)?;
                    let ifn = expr_map.get(f).ok_or("unknown fn in app")?;
                    let iarg = expr_map.get(a).ok_or("unknown arg in app")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: ifn,
                        b: iarg,
                        c: 0,
                    });
                }
                b"lam" => {
                    let (bi, name, ty, body) = parse_binder_obj(&mut c, str_scratch2)?;
                    let iname = name_map.get(name).ok_or("unknown name in lam")?;
                    let ity = expr_map.get(ty).ok_or("unknown type in lam")?;
                    let ibody = expr_map.get(body).ok_or("unknown body in lam")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_LAM,
                        flags: bi,
                        aux: 0,
                        a: iname,
                        b: ity,
                        c: ibody,
                    });
                }
                b"forallE" => {
                    let (bi, name, ty, body) = parse_binder_obj(&mut c, str_scratch2)?;
                    let iname = name_map.get(name).ok_or("unknown name in forallE")?;
                    let ity = expr_map.get(ty).ok_or("unknown type in forallE")?;
                    let ibody = expr_map.get(body).ok_or("unknown body in forallE")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_FORALLE,
                        flags: bi,
                        aux: 0,
                        a: iname,
                        b: ity,
                        c: ibody,
                    });
                }
                b"letE" => {
                    let (nondep, name, ty, val, body) = parse_let_obj(&mut c, str_scratch2)?;
                    let iname = name_map.get(name).ok_or("unknown name in letE")?;
                    let ity = expr_map.get(ty).ok_or("unknown type in letE")?;
                    let ival = expr_map.get(val).ok_or("unknown value in letE")?;
                    let ibody = expr_map.get(body).ok_or("unknown body in letE")?;
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(ity);
                    self.aux_u32_pool.push(ival);
                    self.aux_u32_pool.push(ibody);
                    ie_val = Some(CompactExpr {
                        tag: TAG_LETE,
                        flags: nondep as u8,
                        aux: 0,
                        a: iname,
                        b: off,
                        c: 0,
                    });
                }
                b"proj" => {
                    let (tname, idx, st) = parse_proj_obj(&mut c, str_scratch2)?;
                    let itname = name_map.get(tname).ok_or("unknown typeName in proj")?;
                    let ist = expr_map.get(st).ok_or("unknown struct in proj")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: itname,
                        b: idx as u32,
                        c: ist,
                    });
                }
                b"mdata" => {
                    let inner = parse_mdata_obj(&mut c, str_scratch2)?;
                    let iinner = expr_map.get(inner).ok_or("unknown expr in mdata")?;
                    ie_val = Some(CompactExpr {
                        tag: TAG_MDATA,
                        flags: 0,
                        aux: 0,
                        a: 0,
                        b: 0,
                        c: iinner,
                    });
                }
                b"natVal" => {
                    c.parse_string_into(str_scratch2)?;
                    let off = self.lit_bytes.len() as u32;
                    let len = str_scratch2.len() as u32;
                    self.lit_bytes.extend_from_slice(str_scratch2);
                    ie_val = Some(CompactExpr {
                        tag: TAG_NATVAL,
                        flags: 0,
                        aux: 0,
                        a: off,
                        b: len,
                        c: 0,
                    });
                }
                b"strVal" => {
                    c.parse_string_into(str_scratch2)?;
                    let off = self.lit_bytes.len() as u32;
                    let len = str_scratch2.len() as u32;
                    self.lit_bytes.extend_from_slice(str_scratch2);
                    ie_val = Some(CompactExpr {
                        tag: TAG_STRVAL,
                        flags: 0,
                        aux: 0,
                        a: off,
                        b: len,
                        c: 0,
                    });
                }
                b"axiom" => {
                    self.parse_axiom_decl(&mut c, name_map, expr_map, str_scratch2, u64_scratch)?;
                }
                b"def" => {
                    self.parse_def_or_thm_decl(
                        &mut c,
                        BigDeclKind::Def,
                        name_map,
                        expr_map,
                        str_scratch2,
                        u64_scratch,
                    )?;
                }
                b"thm" => {
                    self.parse_def_or_thm_decl(
                        &mut c,
                        BigDeclKind::Thm,
                        name_map,
                        expr_map,
                        str_scratch2,
                        u64_scratch,
                    )?;
                }
                b"opaque" => {
                    self.parse_def_or_thm_decl(
                        &mut c,
                        BigDeclKind::Opaque,
                        name_map,
                        expr_map,
                        str_scratch2,
                        u64_scratch,
                    )?;
                }
                b"quot" => {
                    self.parse_quot_decl(&mut c, name_map, expr_map, str_scratch2, u64_scratch)?;
                }
                b"inductive" => {
                    self.parse_inductive_decl(&mut c, name_map, expr_map, str_scratch2, u64_scratch)?;
                }
                _ => {
                    c.skip_value()?;
                }
            }

            c.skip_ws();
            match c.peek() {
                Some(b',') => {
                    c.pos += 1;
                }
                Some(b'}') => {
                    break;
                }
                _ => return Err("expected ',' or '}' in top-level object".to_string()),
            }
        }

        if let Some(nid) = in_id {
            let internal = if let Some((pre, bytes)) = in_str {
                let ipre = name_map.get(pre).ok_or("unknown pre in name")?;
                self.names.push_str(ipre, &bytes)
            } else if let Some((pre, idx)) = in_num {
                let ipre = name_map.get(pre).ok_or("unknown pre in num name")?;
                self.names.push_num(ipre, idx)
            } else {
                0
            };
            name_map.insert(nid, internal);
        } else if let Some(lid) = il_id {
            let lv = il_val.ok_or("il record missing level body")?;
            let internal = self.push_level(lv);
            level_map.insert(lid, internal);
        } else if let Some(eid) = ie_id {
            let ex = ie_val.ok_or("ie record missing expr body")?;
            let internal = self.push_expr(ex);
            expr_map.insert(eid, internal);
        }

        Ok(())
    }

    fn parse_axiom_decl(
        &mut self,
        c: &mut JsonCursor,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<(), String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut ty = 0u64;
        let mut is_unsafe = false;
        let mut lps: Vec<u32> = Vec::new();
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"isUnsafe" => is_unsafe = c.parse_bool()?,
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        lps.reserve(u64_buf.len());
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown levelParam")?);
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad axiom object".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id,
            name_idx: name_map.get(name).ok_or("unknown axiom name")?,
            kind: BigDeclKind::Axiom,
            level_params: lps,
            all_names: Vec::new(),
            ty: expr_map.get(ty).ok_or("unknown axiom type")?,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: u32::MAX,
        });
        Ok(())
    }

    fn parse_def_or_thm_decl(
        &mut self,
        c: &mut JsonCursor,
        kind: BigDeclKind,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<(), String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut ty = 0u64;
        let mut val = 0u64;
        let mut is_unsafe = false;
        let mut hints = HINT_NONE;
        let mut hints_regular = 0u32;
        let mut safety = SAFETY_SAFE;
        let mut lps: Vec<u32> = Vec::new();
        let mut all_names: Vec<u32> = Vec::new();
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"value" => val = c.parse_u64()?,
                    b"isUnsafe" => is_unsafe = c.parse_bool()?,
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        lps.reserve(u64_buf.len());
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown levelParam")?);
                        }
                    }
                    b"all" => {
                        c.parse_u64_array_into(u64_buf)?;
                        all_names.reserve(u64_buf.len());
                        for &u in u64_buf.iter() {
                            all_names.push(name_map.get(u).ok_or("unknown name in all")?);
                        }
                    }
                    b"hints" => {
                        if c.peek() == Some(b'"') {
                            c.parse_string_into(key_buf)?;
                            hints = match key_buf.as_slice() {
                                b"opaque" => HINT_OPAQUE,
                                b"abbrev" => HINT_ABBREV,
                                _ => HINT_NONE,
                            };
                        } else if c.peek() == Some(b'{') {
                            c.pos += 1;
                            c.skip_ws();
                            if c.peek() != Some(b'}') {
                                c.parse_string_into(key_buf)?;
                                c.skip_ws();
                                c.expect(b':')?;
                                c.skip_ws();
                                if key_buf.as_slice() == b"regular" {
                                    hints = HINT_REGULAR;
                                    hints_regular = c.parse_u64()? as u32;
                                } else {
                                    c.skip_value()?;
                                }
                                c.skip_ws();
                            }
                            c.expect(b'}')?;
                        } else {
                            c.skip_value()?;
                        }
                    }
                    b"safety" => {
                        c.parse_string_into(key_buf)?;
                        safety = match key_buf.as_slice() {
                            b"unsafe" => SAFETY_UNSAFE,
                            b"partial" => SAFETY_PARTIAL,
                            _ => SAFETY_SAFE,
                        };
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad def/thm object".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id,
            name_idx: name_map.get(name).ok_or("unknown decl name")?,
            kind,
            level_params: lps,
            all_names,
            ty: expr_map.get(ty).ok_or("unknown decl type")?,
            val: expr_map.get(val).ok_or("unknown decl value")?,
            alive: true,
            protected: false,
            is_unsafe,
            hints,
            hints_regular,
            safety,
            quot_kind: 0,
            ind_group: u32::MAX,
        });
        Ok(())
    }

    fn parse_quot_decl(
        &mut self,
        c: &mut JsonCursor,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<(), String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut ty = 0u64;
        let mut qkind = QUOT_TYPE;
        let mut lps: Vec<u32> = Vec::new();
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"kind" => {
                        c.parse_string_into(key_buf)?;
                        qkind = match key_buf.as_slice() {
                            b"type" => QUOT_TYPE,
                            b"ctor" => QUOT_CTOR,
                            b"lift" => QUOT_LIFT,
                            b"ind" => QUOT_IND,
                            _ => QUOT_TYPE,
                        };
                    }
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        lps.reserve(u64_buf.len());
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown levelParam")?);
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad quot object".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id,
            name_idx: name_map.get(name).ok_or("unknown quot name")?,
            kind: BigDeclKind::Quot,
            level_params: lps,
            all_names: Vec::new(),
            ty: expr_map.get(ty).ok_or("unknown quot type")?,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe: false,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: qkind,
            ind_group: u32::MAX,
        });
        Ok(())
    }

    fn parse_inductive_decl(
        &mut self,
        c: &mut JsonCursor,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<(), String> {
        let group_id = self.ind_groups.len() as u32;
        let mut group = InductiveGroup {
            types: Vec::new(),
            ctors: Vec::new(),
            recs: Vec::new(),
        };

        c.expect(b'{')?;
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"types" => {
                        c.expect(b'[')?;
                        c.skip_ws();
                        if c.peek() != Some(b']') {
                            loop {
                                c.skip_ws();
                                let extra = self.parse_ind_type(
                                    c, group_id, name_map, expr_map, key_buf, u64_buf,
                                )?;
                                group.types.push(extra);
                                c.skip_ws();
                                match c.peek() {
                                    Some(b',') => c.pos += 1,
                                    Some(b']') => {
                                        c.pos += 1;
                                        break;
                                    }
                                    _ => return Err("bad inductive.types".to_string()),
                                }
                            }
                        } else {
                            c.pos += 1;
                        }
                    }
                    b"ctors" => {
                        c.expect(b'[')?;
                        c.skip_ws();
                        if c.peek() != Some(b']') {
                            loop {
                                c.skip_ws();
                                let extra = self.parse_ind_ctor(
                                    c, group_id, name_map, expr_map, key_buf, u64_buf,
                                )?;
                                group.ctors.push(extra);
                                c.skip_ws();
                                match c.peek() {
                                    Some(b',') => c.pos += 1,
                                    Some(b']') => {
                                        c.pos += 1;
                                        break;
                                    }
                                    _ => return Err("bad inductive.ctors".to_string()),
                                }
                            }
                        } else {
                            c.pos += 1;
                        }
                    }
                    b"recs" => {
                        c.expect(b'[')?;
                        c.skip_ws();
                        if c.peek() != Some(b']') {
                            loop {
                                c.skip_ws();
                                let extra = self.parse_ind_rec(
                                    c, group_id, name_map, expr_map, key_buf, u64_buf,
                                )?;
                                group.recs.push(extra);
                                c.skip_ws();
                                match c.peek() {
                                    Some(b',') => c.pos += 1,
                                    Some(b']') => {
                                        c.pos += 1;
                                        break;
                                    }
                                    _ => return Err("bad inductive.recs".to_string()),
                                }
                            }
                        } else {
                            c.pos += 1;
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad inductive object".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }

        self.ind_groups.push(group);
        Ok(())
    }

    fn parse_ind_type(
        &mut self,
        c: &mut JsonCursor,
        group_id: u32,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<IndTypeExtra, String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut ty = 0u64;
        let mut lps = Vec::new();
        let mut all_names = Vec::new();
        let mut ctors = Vec::new();
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut num_nested = 0u32;
        let mut is_rec = false;
        let mut is_reflexive = false;
        let mut is_unsafe = false;
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"numParams" => num_params = c.parse_u64()? as u32,
                    b"numIndices" => num_indices = c.parse_u64()? as u32,
                    b"numNested" => num_nested = c.parse_u64()? as u32,
                    b"isRec" => is_rec = c.parse_bool()?,
                    b"isReflexive" => is_reflexive = c.parse_bool()?,
                    b"isUnsafe" => is_unsafe = c.parse_bool()?,
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown ind levelParam")?);
                        }
                    }
                    b"all" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            all_names.push(name_map.get(u).ok_or("unknown ind all")?);
                        }
                    }
                    b"ctors" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            ctors.push(name_map.get(u).ok_or("unknown ind ctor name")?);
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad ind type".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let decl_id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id: decl_id,
            name_idx: name_map.get(name).ok_or("unknown ind type name")?,
            kind: BigDeclKind::IndType,
            level_params: lps,
            all_names,
            ty: expr_map.get(ty).ok_or("unknown ind type expr")?,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: group_id,
        });
        Ok(IndTypeExtra {
            decl_id,
            ctors,
            num_params,
            num_indices,
            num_nested,
            is_rec,
            is_reflexive,
        })
    }

    fn parse_ind_ctor(
        &mut self,
        c: &mut JsonCursor,
        group_id: u32,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<CtorExtra, String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut induct = 0u64;
        let mut ty = 0u64;
        let mut lps = Vec::new();
        let mut cidx = 0u32;
        let mut num_params = 0u32;
        let mut num_fields = 0u32;
        let mut is_unsafe = false;
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"induct" => induct = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"cidx" => cidx = c.parse_u64()? as u32,
                    b"numParams" => num_params = c.parse_u64()? as u32,
                    b"numFields" => num_fields = c.parse_u64()? as u32,
                    b"isUnsafe" => is_unsafe = c.parse_bool()?,
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown ctor levelParam")?);
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad ind ctor".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let decl_id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id: decl_id,
            name_idx: name_map.get(name).ok_or("unknown ctor name")?,
            kind: BigDeclKind::Ctor,
            level_params: lps,
            all_names: Vec::new(),
            ty: expr_map.get(ty).ok_or("unknown ctor type")?,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: group_id,
        });
        Ok(CtorExtra {
            decl_id,
            induct_name: name_map.get(induct).ok_or("unknown ctor induct")?,
            cidx,
            num_params,
            num_fields,
        })
    }

    fn parse_ind_rec(
        &mut self,
        c: &mut JsonCursor,
        group_id: u32,
        name_map: &ExtIdMap,
        expr_map: &ExtIdMap,
        key_buf: &mut Vec<u8>,
        u64_buf: &mut Vec<u64>,
    ) -> Result<RecExtra, String> {
        c.expect(b'{')?;
        let mut name = 0u64;
        let mut ty = 0u64;
        let mut lps = Vec::new();
        let mut all_names = Vec::new();
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut num_motives = 0u32;
        let mut num_minors = 0u32;
        let mut k = false;
        let mut is_unsafe = false;
        let mut rules = Vec::new();
        c.skip_ws();
        if c.peek() != Some(b'}') {
            loop {
                c.skip_ws();
                c.parse_string_into(key_buf)?;
                c.skip_ws();
                c.expect(b':')?;
                c.skip_ws();
                match key_buf.as_slice() {
                    b"name" => name = c.parse_u64()?,
                    b"type" => ty = c.parse_u64()?,
                    b"numParams" => num_params = c.parse_u64()? as u32,
                    b"numIndices" => num_indices = c.parse_u64()? as u32,
                    b"numMotives" => num_motives = c.parse_u64()? as u32,
                    b"numMinors" => num_minors = c.parse_u64()? as u32,
                    b"k" => k = c.parse_bool()?,
                    b"isUnsafe" => is_unsafe = c.parse_bool()?,
                    b"levelParams" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            lps.push(name_map.get(u).ok_or("unknown rec levelParam")?);
                        }
                    }
                    b"all" => {
                        c.parse_u64_array_into(u64_buf)?;
                        for &u in u64_buf.iter() {
                            all_names.push(name_map.get(u).ok_or("unknown rec all")?);
                        }
                    }
                    b"rules" => {
                        c.expect(b'[')?;
                        c.skip_ws();
                        if c.peek() != Some(b']') {
                            loop {
                                c.skip_ws();
                                c.expect(b'{')?;
                                let mut ctor = 0u64;
                                let mut nfields = 0u32;
                                let mut rhs = 0u64;
                                c.skip_ws();
                                if c.peek() != Some(b'}') {
                                    loop {
                                        c.skip_ws();
                                        c.parse_string_into(key_buf)?;
                                        c.skip_ws();
                                        c.expect(b':')?;
                                        c.skip_ws();
                                        match key_buf.as_slice() {
                                            b"ctor" => ctor = c.parse_u64()?,
                                            b"nfields" => nfields = c.parse_u64()? as u32,
                                            b"rhs" => rhs = c.parse_u64()?,
                                            _ => c.skip_value()?,
                                        }
                                        c.skip_ws();
                                        match c.peek() {
                                            Some(b',') => c.pos += 1,
                                            Some(b'}') => {
                                                c.pos += 1;
                                                break;
                                            }
                                            _ => return Err("bad rec rule".to_string()),
                                        }
                                    }
                                } else {
                                    c.pos += 1;
                                }
                                rules.push(RecRule {
                                    ctor_name: name_map.get(ctor).ok_or("unknown rule ctor")?,
                                    nfields,
                                    rhs: expr_map.get(rhs).ok_or("unknown rule rhs")?,
                                });
                                c.skip_ws();
                                match c.peek() {
                                    Some(b',') => c.pos += 1,
                                    Some(b']') => {
                                        c.pos += 1;
                                        break;
                                    }
                                    _ => return Err("bad rec rules array".to_string()),
                                }
                            }
                        } else {
                            c.pos += 1;
                        }
                    }
                    _ => c.skip_value()?,
                }
                c.skip_ws();
                match c.peek() {
                    Some(b',') => c.pos += 1,
                    Some(b'}') => {
                        c.pos += 1;
                        break;
                    }
                    _ => return Err("bad ind rec".to_string()),
                }
            }
        } else {
            c.pos += 1;
        }
        let decl_id = self.decls.len() as u32;
        self.decls.push(BigDecl {
            id: decl_id,
            name_idx: name_map.get(name).ok_or("unknown rec name")?,
            kind: BigDeclKind::Rec,
            level_params: lps,
            all_names,
            ty: expr_map.get(ty).ok_or("unknown rec type")?,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: group_id,
        });
        Ok(RecExtra {
            decl_id,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            k,
            rules,
        })
    }

    // -----------------------------------------------------------------------
    // Pass 1: Exact Root-Cone Reachability
    // -----------------------------------------------------------------------

    fn collect_expr_decl_refs(
        &self,
        root: u32,
        visited: &mut BitSet,
        stack: &mut Vec<u32>,
        out_decls: &mut Vec<u32>,
    ) {
        if root == u32::MAX {
            return;
        }
        stack.clear();
        stack.push(root);
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid as usize) {
                continue;
            }
            let e = self.exprs[eid as usize];
            match e.tag {
                TAG_CONST => {
                    if let Some(did) = self.decl_of_name(e.a) {
                        out_decls.push(did);
                    }
                }
                TAG_APP | TAG_LAM | TAG_FORALLE => {
                    if e.tag == TAG_APP {
                        stack.push(e.a);
                        stack.push(e.b);
                    } else {
                        stack.push(e.b);
                        stack.push(e.c);
                    }
                }
                TAG_LETE => {
                    let (t, v, b) = self.expr_let_triple(&e);
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                TAG_PROJ => {
                    if let Some(did) = self.decl_of_name(e.a) {
                        out_decls.push(did);
                    }
                    stack.push(e.c);
                }
                TAG_MDATA => {
                    stack.push(e.c);
                }
                _ => {}
            }
        }
    }

    pub fn pass1_reachability(&mut self, roots: &[u32]) -> usize {
        let n = self.decls.len();
        let mut reachable = vec![false; n];
        let mut q = VecDeque::new();
        for &r in roots {
            let idx = r as usize;
            if idx < n && self.decls[idx].alive && !reachable[idx] {
                reachable[idx] = true;
                q.push_back(r);
            }
        }

        let mut visited_expr = BitSet::new(self.exprs.len());
        let mut stack = Vec::with_capacity(256);
        let mut refs = Vec::with_capacity(64);

        while let Some(did) = q.pop_front() {
            let d = &self.decls[did as usize];
            refs.clear();
            self.collect_expr_decl_refs(d.ty, &mut visited_expr, &mut stack, &mut refs);
            if d.val != u32::MAX {
                self.collect_expr_decl_refs(d.val, &mut visited_expr, &mut stack, &mut refs);
            }
            let ig = d.ind_group;
            if ig != u32::MAX {
                let grp = &self.ind_groups[ig as usize];
                for t in &grp.types {
                    refs.push(t.decl_id);
                }
                for ct in &grp.ctors {
                    refs.push(ct.decl_id);
                }
                for rc in &grp.recs {
                    refs.push(rc.decl_id);
                    for rule in &rc.rules {
                        self.collect_expr_decl_refs(
                            rule.rhs,
                            &mut visited_expr,
                            &mut stack,
                            &mut refs,
                        );
                    }
                }
            }
            for &target in &refs {
                let tidx = target as usize;
                if tidx < n && self.decls[tidx].alive && !reachable[tidx] {
                    reachable[tidx] = true;
                    q.push_back(target);
                }
            }
        }

        let mut killed = 0usize;
        for (i, d) in self.decls.iter_mut().enumerate() {
            if d.alive && !reachable[i] {
                d.alive = false;
                killed += 1;
            }
        }
        killed
    }

    // -----------------------------------------------------------------------
    // Pass 2: Exact Alpha-Canonical Theorem Deduplication
    // -----------------------------------------------------------------------

    fn compute_level_hashes(&self) -> Vec<u64> {
        let mut lh = vec![0u64; self.levels.len()];
        for (i, lv) in self.levels.iter().enumerate() {
            lh[i] = match lv.tag {
                LVL_ZERO => 0x1111_2222_3333_4444,
                LVL_SUCC => hash_combine(0x2222_3333_4444_5555, lh[lv.a as usize]),
                LVL_MAX => hash_combine(
                    hash_combine(0x3333_4444_5555_6666, lh[lv.a as usize]),
                    lh[lv.b as usize],
                ),
                LVL_IMAX => hash_combine(
                    hash_combine(0x4444_5555_6666_7777, lh[lv.a as usize]),
                    lh[lv.b as usize],
                ),
                // Param hash is invariant under level-param renaming; exact check verifies positions!
                LVL_PARAM => 0x5555_6666_7777_8888,
                _ => 0,
            };
        }
        lh
    }

    fn compute_expr_hashes(&self, level_hashes: &[u64]) -> Vec<u64> {
        let mut eh = vec![0u64; self.exprs.len()];
        for (i, e) in self.exprs.iter().enumerate() {
            eh[i] = match e.tag {
                TAG_BVAR => hash_combine(0xA001, e.a as u64),
                TAG_SORT => hash_combine(0xA002, level_hashes[e.a as usize]),
                TAG_CONST => {
                    let mut h = hash_combine(0xA003, e.a as u64);
                    for &lv in self.const_levels(e) {
                        h = hash_combine(h, level_hashes[lv as usize]);
                    }
                    h
                }
                TAG_APP => hash_combine(
                    hash_combine(0xA004, eh[e.a as usize]),
                    eh[e.b as usize],
                ),
                // Ignore binder name & BinderInfo!
                TAG_LAM => hash_combine(
                    hash_combine(0xA005, eh[e.b as usize]),
                    eh[e.c as usize],
                ),
                TAG_FORALLE => hash_combine(
                    hash_combine(0xA006, eh[e.b as usize]),
                    eh[e.c as usize],
                ),
                TAG_LETE => {
                    let (t, v, b) = self.expr_let_triple(e);
                    hash_combine(
                        hash_combine(hash_combine(0xA007, eh[t as usize]), eh[v as usize]),
                        eh[b as usize],
                    )
                }
                TAG_PROJ => hash_combine(
                    hash_combine(0xA008, ((e.a as u64) << 32) | (e.b as u64)),
                    eh[e.c as usize],
                ),
                TAG_NATVAL => {
                    let bytes = &self.lit_bytes[e.a as usize..(e.a + e.b) as usize];
                    hash_bytes(0xA009, bytes)
                }
                TAG_STRVAL => {
                    let bytes = &self.lit_bytes[e.a as usize..(e.a + e.b) as usize];
                    hash_bytes(0xA00A, bytes)
                }
                TAG_MDATA => eh[e.c as usize],
                _ => 0,
            };
        }
        eh
    }

    fn strip_mdata(&self, mut eid: u32) -> u32 {
        while self.exprs[eid as usize].tag == TAG_MDATA {
            eid = self.exprs[eid as usize].c;
        }
        eid
    }

    // -----------------------------------------------------------------------
    // v3 helpers: spines, bvar queries/swaps, alpha hashing, live DAG size
    // -----------------------------------------------------------------------

    #[inline]
    fn push_app(&mut self, f: u32, a: u32) -> u32 {
        self.push_expr(CompactExpr {
            tag: TAG_APP,
            flags: 0,
            aux: 0,
            a: f,
            b: a,
            c: 0,
        })
    }

    fn push_const(&mut self, name: u32, levels: &[u32]) -> u32 {
        let off = self.level_pool.len() as u32;
        let len = levels.len() as u32;
        self.level_pool.extend_from_slice(levels);
        self.push_expr(CompactExpr {
            tag: TAG_CONST,
            flags: 0,
            aux: 0,
            a: name,
            b: off,
            c: len,
        })
    }

    #[inline]
    fn push_bvar(&mut self, k: u32) -> u32 {
        self.push_expr(CompactExpr {
            tag: TAG_BVAR,
            flags: 0,
            aux: 0,
            a: k,
            b: 0,
            c: 0,
        })
    }

    /// Head of the application spine (mdata-transparent) and argument count.
    fn spine_head_count(&self, mut eid: u32) -> (u32, usize) {
        let mut n = 0usize;
        loop {
            eid = self.strip_mdata(eid);
            let e = self.exprs[eid as usize];
            if e.tag != TAG_APP {
                return (eid, n);
            }
            n += 1;
            eid = e.a;
        }
    }

    /// Application-spine arguments in application order; returns the head.
    fn spine_args(&self, mut eid: u32, args: &mut Vec<u32>) -> u32 {
        args.clear();
        loop {
            eid = self.strip_mdata(eid);
            let e = self.exprs[eid as usize];
            if e.tag != TAG_APP {
                break;
            }
            args.push(e.b);
            eid = e.a;
        }
        args.reverse();
        eid
    }

    fn has_free_bvar(&self, eid: u32, target: u32, cache: &mut HashMap<(u32, u32), bool>) -> bool {
        if let Some(&r) = cache.get(&(eid, target)) {
            return r;
        }
        let e = self.exprs[eid as usize];
        let r = match e.tag {
            TAG_BVAR => e.a == target,
            TAG_APP => {
                self.has_free_bvar(e.a, target, cache) || self.has_free_bvar(e.b, target, cache)
            }
            TAG_LAM | TAG_FORALLE => {
                self.has_free_bvar(e.b, target, cache)
                    || self.has_free_bvar(e.c, target + 1, cache)
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                self.has_free_bvar(t, target, cache)
                    || self.has_free_bvar(v, target, cache)
                    || self.has_free_bvar(b, target + 1, cache)
            }
            TAG_PROJ | TAG_MDATA => self.has_free_bvar(e.c, target, cache),
            _ => false,
        };
        cache.insert((eid, target), r);
        r
    }

    /// Swap de Bruijn indices `depth` and `depth + 1` (for hypothesis permutation).
    fn swap_adj_bvars(
        &mut self,
        eid: u32,
        depth: u32,
        cache: &mut HashMap<(u32, u32), u32>,
    ) -> u32 {
        if let Some(&res) = cache.get(&(eid, depth)) {
            return res;
        }
        let e = self.exprs[eid as usize];
        let res = match e.tag {
            TAG_BVAR => {
                if e.a == depth {
                    self.push_bvar(depth + 1)
                } else if e.a == depth + 1 {
                    self.push_bvar(depth)
                } else {
                    eid
                }
            }
            TAG_APP => {
                let nf = self.swap_adj_bvars(e.a, depth, cache);
                let na = self.swap_adj_bvars(e.b, depth, cache);
                if nf == e.a && na == e.b {
                    eid
                } else {
                    self.push_app(nf, na)
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.swap_adj_bvars(e.b, depth, cache);
                let nc = self.swap_adj_bvars(e.c, depth + 1, cache);
                if nb == e.b && nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.swap_adj_bvars(t, depth, cache);
                let nv = self.swap_adj_bvars(v, depth, cache);
                let nb = self.swap_adj_bvars(b, depth + 1, cache);
                if nt == t && nv == v && nb == b {
                    eid
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.swap_adj_bvars(e.c, depth, cache);
                if nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.swap_adj_bvars(e.c, depth, cache),
            _ => eid,
        };
        cache.insert((eid, depth), res);
        res
    }

    /// Alpha hash (same recipe as `compute_expr_hashes`) for nodes appended
    /// after `base` was computed; `base[id]` is reused for older nodes.
    fn alpha_hash_memo(
        &self,
        root: u32,
        level_hashes: &[u64],
        base: &[u64],
        memo: &mut HashMap<u32, u64>,
    ) -> u64 {
        if (root as usize) < base.len() {
            return base[root as usize];
        }
        if let Some(&h) = memo.get(&root) {
            return h;
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((eid, ready)) = stack.pop() {
            if (eid as usize) < base.len() || memo.contains_key(&eid) {
                continue;
            }
            let e = self.exprs[eid as usize];
            if !ready {
                stack.push((eid, true));
                match e.tag {
                    TAG_APP => {
                        stack.push((e.a, false));
                        stack.push((e.b, false));
                    }
                    TAG_LAM | TAG_FORALLE => {
                        stack.push((e.b, false));
                        stack.push((e.c, false));
                    }
                    TAG_LETE => {
                        let (t, v, b) = self.expr_let_triple(&e);
                        stack.push((t, false));
                        stack.push((v, false));
                        stack.push((b, false));
                    }
                    TAG_PROJ | TAG_MDATA => stack.push((e.c, false)),
                    _ => {}
                }
                continue;
            }
            let h = {
                let get = |id: u32| -> u64 {
                    if (id as usize) < base.len() {
                        base[id as usize]
                    } else {
                        memo[&id]
                    }
                };
                match e.tag {
                    TAG_BVAR => hash_combine(0xA001, e.a as u64),
                    TAG_SORT => hash_combine(0xA002, level_hashes[e.a as usize]),
                    TAG_CONST => {
                        let mut h = hash_combine(0xA003, e.a as u64);
                        for &lv in self.const_levels(&e) {
                            h = hash_combine(h, level_hashes[lv as usize]);
                        }
                        h
                    }
                    TAG_APP => hash_combine(hash_combine(0xA004, get(e.a)), get(e.b)),
                    TAG_LAM => hash_combine(hash_combine(0xA005, get(e.b)), get(e.c)),
                    TAG_FORALLE => hash_combine(hash_combine(0xA006, get(e.b)), get(e.c)),
                    TAG_LETE => {
                        let (t, v, b) = self.expr_let_triple(&e);
                        hash_combine(
                            hash_combine(hash_combine(0xA007, get(t)), get(v)),
                            get(b),
                        )
                    }
                    TAG_PROJ => hash_combine(
                        hash_combine(0xA008, ((e.a as u64) << 32) | (e.b as u64)),
                        get(e.c),
                    ),
                    TAG_NATVAL => {
                        hash_bytes(0xA009, &self.lit_bytes[e.a as usize..(e.a + e.b) as usize])
                    }
                    TAG_STRVAL => {
                        hash_bytes(0xA00A, &self.lit_bytes[e.a as usize..(e.a + e.b) as usize])
                    }
                    TAG_MDATA => get(e.c),
                    _ => 0,
                }
            };
            memo.insert(eid, h);
        }
        memo[&root]
    }

    fn ensure_ctor_info(&mut self) {
        if !self.ctor_info.is_empty() {
            return;
        }
        let mut v: Vec<(u32, u32, u32, u32)> = Vec::new();
        for grp in &self.ind_groups {
            for ct in &grp.ctors {
                v.push((
                    self.decls[ct.decl_id as usize].name_idx,
                    ct.induct_name,
                    ct.num_params,
                    ct.num_fields,
                ));
            }
        }
        for (nm, ind, np, nf) in v {
            self.ctor_info.insert(nm, (ind, np, nf));
        }
    }

    /// Kernel iota for projections: `Proj(T, i, Ctor args) -> args[num_params + i]`
    /// when the constructor application is saturated and belongs to `T`.
    fn try_proj_ctor(&self, type_name: u32, idx: u32, s: u32) -> Option<u32> {
        let (head, argc) = self.spine_head_count(s);
        let he = self.exprs[head as usize];
        if he.tag != TAG_CONST {
            return None;
        }
        let &(ind, np, nf) = self.ctor_info.get(&he.a)?;
        if ind != type_name || idx >= nf || argc != (np + nf) as usize {
            return None;
        }
        let mut args = Vec::with_capacity(argc);
        self.spine_args(s, &mut args);
        Some(args[(np + idx) as usize])
    }

    /// Distinct expression nodes reachable from alive declarations (exact live DAG size).
    pub fn live_dag_nodes(&self) -> usize {
        if self.exprs.is_empty() {
            return 0;
        }
        let mut visited = BitSet::new(self.exprs.len());
        let mut stack: Vec<u32> = Vec::with_capacity(4096);
        let mut count = 0usize;
        for d in &self.decls {
            if !d.alive {
                continue;
            }
            stack.push(d.ty);
            if d.val != u32::MAX {
                stack.push(d.val);
            }
            count += drain_live_stack(self, &mut visited, &mut stack);
        }
        for grp in &self.ind_groups {
            for rc in &grp.recs {
                if !self.decls[rc.decl_id as usize].alive {
                    continue;
                }
                for rule in &rc.rules {
                    stack.push(rule.rhs);
                }
            }
        }
        count += drain_live_stack(self, &mut visited, &mut stack);
        count
    }

    /// Sum over alive declarations of their individual (ty + val) DAG sizes.
    /// `sum - live_dag_nodes` is the exact cross-declaration sharing.
    pub fn sum_decl_dag_nodes(&self) -> u64 {
        if self.exprs.is_empty() {
            return 0;
        }
        let mut visited = BitSet::new(self.exprs.len());
        let mut stack: Vec<u32> = Vec::with_capacity(4096);
        let mut total = 0u64;
        for d in &self.decls {
            if !d.alive {
                continue;
            }
            visited.clear();
            stack.push(d.ty);
            if d.val != u32::MAX {
                stack.push(d.val);
            }
            total += drain_live_stack(self, &mut visited, &mut stack) as u64;
        }
        total
    }

    fn alpha_eq_level(&self, l1: u32, lp1: &[u32], l2: u32, lp2: &[u32]) -> bool {
        if l1 == l2 && lp1 == lp2 {
            return true;
        }
        let a = self.levels[l1 as usize];
        let b = self.levels[l2 as usize];
        if a.tag != b.tag {
            return false;
        }
        match a.tag {
            LVL_ZERO => true,
            LVL_SUCC => self.alpha_eq_level(a.a, lp1, b.a, lp2),
            LVL_MAX | LVL_IMAX => {
                self.alpha_eq_level(a.a, lp1, b.a, lp2)
                    && self.alpha_eq_level(a.b, lp1, b.b, lp2)
            }
            LVL_PARAM => {
                let p1 = lp1.iter().position(|&x| x == a.a);
                let p2 = lp2.iter().position(|&x| x == b.a);
                p1.is_some() && p1 == p2
            }
            _ => false,
        }
    }

    fn alpha_eq_expr(&self, e1: u32, lp1: &[u32], e2: u32, lp2: &[u32]) -> bool {
        let mut stack = Vec::with_capacity(64);
        let mut seen: HashSet<(u32, u32)> = HashSet::with_capacity(64);
        stack.push((e1, e2));
        while let Some((raw1, raw2)) = stack.pop() {
            let x1 = self.strip_mdata(raw1);
            let x2 = self.strip_mdata(raw2);
            if x1 == x2 && lp1 == lp2 {
                continue;
            }
            if seen.contains(&(x1, x2)) {
                continue;
            }
            if seen.len() < 262_144 {
                seen.insert((x1, x2));
            }
            let n1 = self.exprs[x1 as usize];
            let n2 = self.exprs[x2 as usize];
            if n1.tag != n2.tag {
                return false;
            }
            match n1.tag {
                TAG_BVAR => {
                    if n1.a != n2.a {
                        return false;
                    }
                }
                TAG_SORT => {
                    if !self.alpha_eq_level(n1.a, lp1, n2.a, lp2) {
                        return false;
                    }
                }
                TAG_CONST => {
                    if n1.a != n2.a || n1.c != n2.c {
                        return false;
                    }
                    let u1 = self.const_levels(&n1);
                    let u2 = self.const_levels(&n2);
                    for i in 0..u1.len() {
                        if !self.alpha_eq_level(u1[i], lp1, u2[i], lp2) {
                            return false;
                        }
                    }
                }
                TAG_APP => {
                    stack.push((n1.b, n2.b));
                    stack.push((n1.a, n2.a));
                }
                TAG_LAM | TAG_FORALLE => {
                    stack.push((n1.c, n2.c));
                    stack.push((n1.b, n2.b));
                }
                TAG_LETE => {
                    let (t1, v1, b1) = self.expr_let_triple(&n1);
                    let (t2, v2, b2) = self.expr_let_triple(&n2);
                    stack.push((b1, b2));
                    stack.push((v1, v2));
                    stack.push((t1, t2));
                }
                TAG_PROJ => {
                    if n1.a != n2.a || n1.b != n2.b {
                        return false;
                    }
                    stack.push((n1.c, n2.c));
                }
                TAG_NATVAL | TAG_STRVAL => {
                    let s1 = &self.lit_bytes[n1.a as usize..(n1.a + n1.b) as usize];
                    let s2 = &self.lit_bytes[n2.a as usize..(n2.a + n2.b) as usize];
                    if s1 != s2 {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn expr_dag_size_bounded(
        &self,
        root: u32,
        visited: &mut BitSet,
        stack: &mut Vec<u32>,
        max_nodes: usize,
    ) -> usize {
        if root == u32::MAX {
            return 0;
        }
        visited.clear();
        stack.clear();
        stack.push(root);
        let mut count = 0usize;
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid as usize) {
                continue;
            }
            count += 1;
            if count > max_nodes {
                return count;
            }
            let e = self.exprs[eid as usize];
            match e.tag {
                TAG_APP => {
                    stack.push(e.a);
                    stack.push(e.b);
                }
                TAG_LAM | TAG_FORALLE => {
                    stack.push(e.b);
                    stack.push(e.c);
                }
                TAG_LETE => {
                    let (t, v, b) = self.expr_let_triple(&e);
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                TAG_PROJ | TAG_MDATA => stack.push(e.c),
                _ => {}
            }
        }
        count
    }

    fn expr_references_decl(&self, root: u32, target_name: u32, visited: &mut BitSet, stack: &mut Vec<u32>) -> bool {
        if root == u32::MAX {
            return false;
        }
        visited.clear();
        stack.clear();
        stack.push(root);
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid as usize) {
                continue;
            }
            let e = self.exprs[eid as usize];
            match e.tag {
                TAG_CONST => {
                    if e.a == target_name {
                        return true;
                    }
                }
                TAG_APP => {
                    stack.push(e.a);
                    stack.push(e.b);
                }
                TAG_LAM | TAG_FORALLE => {
                    stack.push(e.b);
                    stack.push(e.c);
                }
                TAG_LETE => {
                    let (t, v, b) = self.expr_let_triple(&e);
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                TAG_PROJ => {
                    if e.a == target_name {
                        return true;
                    }
                    stack.push(e.c);
                }
                TAG_MDATA => stack.push(e.c),
                _ => {}
            }
        }
        false
    }

    #[allow(dead_code)]
    pub fn pass2_canonical_dedup(
        &mut self,
        roots: &[u32],
    ) -> (usize, Vec<(String, usize)>) {
        let (merged_thms, _merged_defs, dup_groups) = self.pass2_canonical_dedup_v2(roots, false);
        (merged_thms, dup_groups)
    }

    pub fn pass2_canonical_dedup_v2(
        &mut self,
        roots: &[u32],
        dedup_defs: bool,
    ) -> (usize, usize, Vec<(String, usize)>) {
        let level_hashes = self.compute_level_hashes();
        let expr_hashes = self.compute_expr_hashes(&level_hashes);

        let mut thm_buckets: HashMap<(usize, u64), Vec<u32>> = HashMap::new();
        let mut def_buckets: HashMap<(usize, u8, u32, u64, u64), Vec<u32>> = HashMap::new();
        for d in &self.decls {
            if !d.alive || d.protected || d.val == u32::MAX {
                continue;
            }
            if d.kind == BigDeclKind::Thm {
                let h = expr_hashes[d.ty as usize];
                thm_buckets
                    .entry((d.level_params.len(), h))
                    .or_default()
                    .push(d.id);
            } else if dedup_defs
                && d.kind == BigDeclKind::Def
                && d.all_names.len() <= 1
                && d.safety == SAFETY_SAFE
            {
                let h_ty = expr_hashes[d.ty as usize];
                let h_val = expr_hashes[d.val as usize];
                def_buckets
                    .entry((d.level_params.len(), d.hints, d.hints_regular, h_ty, h_val))
                    .or_default()
                    .push(d.id);
            }
        }

        let mut name_redirect: HashMap<u32, u32> = HashMap::new();
        let mut dup_groups: Vec<(String, usize)> = Vec::new();
        let mut merged_thms = 0usize;
        let mut merged_defs = 0usize;

        for (_key, mut ids) in thm_buckets {
            if ids.len() < 2 {
                continue;
            }
            // Sort by decl_id ascending so canon_id < cand_id ALWAYS holds
            // (guarantees strict topological order with zero forward references or cycles!).
            ids.sort_unstable();
            let mut used = vec![false; ids.len()];
            for i in 0..ids.len() {
                if used[i] {
                    continue;
                }
                let canon_id = ids[i];
                let canon_name = self.decls[canon_id as usize].name_idx;
                let canon_ty = self.decls[canon_id as usize].ty;
                let canon_lps = self.decls[canon_id as usize].level_params.clone();
                let mut merged_here = 0usize;

                for j in (i + 1)..ids.len() {
                    if used[j] {
                        continue;
                    }
                    let cand_id = ids[j];
                    let cand_ty = self.decls[cand_id as usize].ty;
                    let cand_lps = &self.decls[cand_id as usize].level_params;
                    if self.alpha_eq_expr(canon_ty, &canon_lps, cand_ty, cand_lps) {
                        let cand_name = self.decls[cand_id as usize].name_idx;
                        used[j] = true;
                        name_redirect.insert(cand_name, canon_name);
                        merged_here += 1;
                        merged_thms += 1;
                    }
                }
                if merged_here > 0 {
                    dup_groups.push((self.names.full_name(canon_name), merged_here));
                }
            }
        }

        if dedup_defs {
            for (_key, mut ids) in def_buckets {
                if ids.len() < 2 {
                    continue;
                }
                // Sort by decl_id ascending so canon_id < cand_id ALWAYS holds.
                ids.sort_unstable();
                let mut used = vec![false; ids.len()];
                for i in 0..ids.len() {
                    if used[i] {
                        continue;
                    }
                    let canon_id = ids[i];
                    let canon_name = self.decls[canon_id as usize].name_idx;
                    let canon_ty = self.decls[canon_id as usize].ty;
                    let canon_val = self.decls[canon_id as usize].val;
                    let canon_lps = self.decls[canon_id as usize].level_params.clone();
                    let mut merged_here = 0usize;

                    for j in (i + 1)..ids.len() {
                        if used[j] {
                            continue;
                        }
                        let cand_id = ids[j];
                        let cand_ty = self.decls[cand_id as usize].ty;
                        let cand_val = self.decls[cand_id as usize].val;
                        let cand_lps = &self.decls[cand_id as usize].level_params;
                        if self.alpha_eq_expr(canon_ty, &canon_lps, cand_ty, cand_lps)
                            && self.alpha_eq_expr(canon_val, &canon_lps, cand_val, cand_lps)
                        {
                            let cand_name = self.decls[cand_id as usize].name_idx;
                            used[j] = true;
                            name_redirect.insert(cand_name, canon_name);
                            merged_here += 1;
                            merged_defs += 1;
                        }
                    }
                    if merged_here > 0 {
                        dup_groups.push((self.names.full_name(canon_name), merged_here));
                    }
                }
            }
        }

        if !name_redirect.is_empty() {
            for e in &mut self.exprs {
                if e.tag == TAG_CONST {
                    if let Some(&target) = name_redirect.get(&e.a) {
                        e.a = target;
                    }
                }
            }
            self.pass1_reachability(roots);
        }

        dup_groups.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        (merged_thms, merged_defs, dup_groups)
    }

    // -----------------------------------------------------------------------
    // Pass 2B (v3): Hypothesis-Permutation Quotienting
    // -----------------------------------------------------------------------

    /// Canonicalize `∀ doms, ret` by bubble-sorting adjacent independent
    /// domains by alpha hash. Returns (canon_ty, orig_doms, perm) with
    /// `perm[new_pos] = orig_pos`, or `None` outside the bounded scope.
    #[allow(clippy::too_many_arguments)]
    fn canonicalize_perm_type(
        &mut self,
        ty: u32,
        level_hashes: &[u64],
        base_hashes: &[u64],
        hash_memo: &mut HashMap<u32, u64>,
        dag_visited: &mut BitSet,
        dag_stack: &mut Vec<u32>,
    ) -> Option<PermCanon> {
        let mut doms: Vec<(u32, u8, u32)> = Vec::new();
        let mut cur = self.strip_mdata(ty);
        while self.exprs[cur as usize].tag == TAG_FORALLE {
            let e = self.exprs[cur as usize];
            doms.push((e.a, e.flags, e.b));
            cur = self.strip_mdata(e.c);
        }
        let k = doms.len();
        if !(2..=12).contains(&k) {
            return None;
        }
        // Bounded scope: canonicalization touches doms and ret on every swap.
        if self.expr_dag_size_bounded(ty, dag_visited, dag_stack, 1024) > 1024
            || self.expr_dag_size_bounded(cur, dag_visited, dag_stack, 512) > 512
        {
            return None;
        }
        for &(_, _, d) in &doms {
            if self.expr_dag_size_bounded(d, dag_visited, dag_stack, 256) > 256 {
                return None;
            }
        }
        let orig_doms = doms.clone();
        let mut work = doms;
        let mut perm: Vec<usize> = (0..k).collect();
        let mut ret = cur;
        let mut free_cache: HashMap<(u32, u32), bool> = HashMap::new();
        loop {
            let mut swapped = false;
            for i in 0..k - 1 {
                let a = work[i].2;
                let b = work[i + 1].2;
                if self.has_free_bvar(b, 0, &mut free_cache) {
                    continue;
                }
                let mut shc = HashMap::new();
                let b_lifted = self.shift_bvars(b, -1, 0, &mut shc);
                let ha = self.alpha_hash_memo(a, level_hashes, base_hashes, hash_memo);
                let hb = self.alpha_hash_memo(b_lifted, level_hashes, base_hashes, hash_memo);
                if hb < ha || (hb == ha && b_lifted < a) {
                    let mut shc2 = HashMap::new();
                    let a_lifted = self.shift_bvars(a, 1, 0, &mut shc2);
                    let (na, fa) = (work[i].0, work[i].1);
                    let (nb, fb) = (work[i + 1].0, work[i + 1].1);
                    work[i] = (nb, fb, b_lifted);
                    work[i + 1] = (na, fa, a_lifted);
                    perm.swap(i, i + 1);
                    for (off, item) in work.iter_mut().enumerate().skip(i + 2) {
                        let depth = (off - i - 2) as u32;
                        let mut sc = HashMap::new();
                        item.2 = self.swap_adj_bvars(item.2, depth, &mut sc);
                    }
                    let mut sc = HashMap::new();
                    ret = self.swap_adj_bvars(ret, (k - i - 2) as u32, &mut sc);
                    swapped = true;
                }
            }
            if !swapped {
                break;
            }
        }
        let mut canon_ty = ret;
        for &(name, flags, dom) in work.iter().rev() {
            canon_ty = self.push_expr(CompactExpr {
                tag: TAG_FORALLE,
                flags,
                aux: 0,
                a: name,
                b: dom,
                c: canon_ty,
            });
        }
        Some((canon_ty, orig_doms, perm))
    }

    fn build_perm_adapter(&mut self, info: &PermAdapterInfo, us: &[u32]) -> u32 {
        let k = info.dup_doms.len();
        let head = self.push_const(info.canon_name, us);
        if info.perm_dup == info.perm_canon {
            return head;
        }
        // canon_to_dup[canon_orig_pos] = dup_orig_pos (via canonical positions)
        let mut canon_to_dup = vec![0usize; k];
        for p in 0..k {
            canon_to_dup[info.perm_canon[p]] = info.perm_dup[p];
        }
        let mut body = head;
        for &dup_idx in canon_to_dup.iter().take(k) {
            let bvar = self.push_bvar((k - 1 - dup_idx) as u32);
            body = self.push_app(body, bvar);
        }
        for &(name, flags, dom) in info.dup_doms.iter().rev() {
            let mut ec = HashMap::new();
            let mut lc = HashMap::new();
            let inst = self.subst_levels_in_expr(dom, &info.dup_lps, us, &mut ec, &mut lc);
            body = self.push_expr(CompactExpr {
                tag: TAG_LAM,
                flags,
                aux: 0,
                a: name,
                b: inst,
                c: body,
            });
        }
        body
    }

    fn perm_rewrite_expr(
        &mut self,
        root: u32,
        redirects: &HashMap<u32, PermAdapterInfo>,
        memo: &mut Vec<u32>,
    ) -> u32 {
        if root == u32::MAX {
            return u32::MAX;
        }
        if (root as usize) < memo.len() && memo[root as usize] != u32::MAX {
            return memo[root as usize];
        }
        let e = self.exprs[root as usize];
        let res = match e.tag {
            TAG_CONST => {
                if let Some(info) = redirects.get(&e.a) {
                    let us: Vec<u32> = self.const_levels(&e).to_vec();
                    if us.len() == info.dup_lps.len() {
                        self.build_perm_adapter(info, &us)
                    } else {
                        root
                    }
                } else {
                    root
                }
            }
            TAG_APP => {
                let nf = self.perm_rewrite_expr(e.a, redirects, memo);
                let na = self.perm_rewrite_expr(e.b, redirects, memo);
                if nf == e.a && na == e.b {
                    root
                } else {
                    self.push_app(nf, na)
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.perm_rewrite_expr(e.b, redirects, memo);
                let nc = self.perm_rewrite_expr(e.c, redirects, memo);
                if nb == e.b && nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.perm_rewrite_expr(t, redirects, memo);
                let nv = self.perm_rewrite_expr(v, redirects, memo);
                let nb = self.perm_rewrite_expr(b, redirects, memo);
                if nt == t && nv == v && nb == b {
                    root
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.perm_rewrite_expr(e.c, redirects, memo);
                if nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.perm_rewrite_expr(e.c, redirects, memo),
            _ => root,
        };
        if (root as usize) < memo.len() {
            memo[root as usize] = res;
        }
        res
    }

    /// Merge theorems whose types are equal modulo independent-hypothesis
    /// permutation. Uses of a duplicate are rewritten through a permutation
    /// adapter around the canonical (lowest-id) theorem; sound by proof
    /// irrelevance of the canonical type plus defeq of the adapter.
    pub fn pass2_perm_dedup(&mut self, roots: &[u32]) -> usize {
        struct Cand {
            id: u32,
            canon_ty: u32,
            doms: Vec<(u32, u8, u32)>,
            perm: Vec<usize>,
        }
        let level_hashes = self.compute_level_hashes();
        let base_hashes = self.compute_expr_hashes(&level_hashes);
        let mut hash_memo: HashMap<u32, u64> = HashMap::new();
        let mut dag_visited = BitSet::new(self.exprs.len());
        let mut dag_stack: Vec<u32> = Vec::new();
        let mut buckets: HashMap<(usize, usize, u64), Vec<Cand>> = HashMap::new();

        for idx in 0..self.decls.len() {
            let (alive, kind, protected, val, ty, nlp) = {
                let d = &self.decls[idx];
                (
                    d.alive,
                    d.kind,
                    d.protected,
                    d.val,
                    d.ty,
                    d.level_params.len(),
                )
            };
            if !alive || kind != BigDeclKind::Thm || protected || val == u32::MAX {
                continue;
            }
            if let Some((canon_ty, doms, perm)) = self.canonicalize_perm_type(
                ty,
                &level_hashes,
                &base_hashes,
                &mut hash_memo,
                &mut dag_visited,
                &mut dag_stack,
            ) {
                let h = self.alpha_hash_memo(canon_ty, &level_hashes, &base_hashes, &mut hash_memo);
                buckets.entry((nlp, doms.len(), h)).or_default().push(Cand {
                    id: idx as u32,
                    canon_ty,
                    doms,
                    perm,
                });
            }
        }

        let mut redirects: HashMap<u32, PermAdapterInfo> = HashMap::new();
        let mut dup_ids: HashSet<u32> = HashSet::new();
        let mut merged = 0usize;
        let mut visited = BitSet::new(self.exprs.len());
        let mut stack: Vec<u32> = Vec::new();

        for (_, mut cands) in buckets {
            if cands.len() < 2 {
                continue;
            }
            cands.sort_by_key(|c| c.id);
            let mut used = vec![false; cands.len()];
            for i in 0..cands.len() {
                if used[i] {
                    continue;
                }
                let canon_id = cands[i].id;
                let canon_lps = self.decls[canon_id as usize].level_params.clone();
                let mut members: Vec<usize> = vec![i];
                for (j, cand) in cands.iter().enumerate().skip(i + 1) {
                    if used[j] {
                        continue;
                    }
                    let cand_lps = &self.decls[cand.id as usize].level_params;
                    if self.alpha_eq_expr(cands[i].canon_ty, &canon_lps, cand.canon_ty, cand_lps) {
                        members.push(j);
                    }
                }
                if members.len() < 2 {
                    continue;
                }
                for &m in &members {
                    used[m] = true;
                }
                let canon_name = self.decls[canon_id as usize].name_idx;
                let canon_refs_member = members.iter().any(|&m| {
                    let mn = self.decls[cands[m].id as usize].name_idx;
                    mn != canon_name
                        && (self.expr_references_decl(
                            self.decls[canon_id as usize].ty,
                            mn,
                            &mut visited,
                            &mut stack,
                        ) || self.expr_references_decl(
                            self.decls[canon_id as usize].val,
                            mn,
                            &mut visited,
                            &mut stack,
                        ))
                });
                if canon_refs_member {
                    continue;
                }
                for &m in &members[1..] {
                    if cands[m].perm == cands[i].perm {
                        continue; // identity adapter: exact dedup (Pass 2) territory
                    }
                    let dup_id = cands[m].id;
                    let dup_name = self.decls[dup_id as usize].name_idx;
                    redirects.insert(
                        dup_name,
                        PermAdapterInfo {
                            canon_name,
                            dup_lps: self.decls[dup_id as usize].level_params.clone(),
                            dup_doms: cands[m].doms.clone(),
                            perm_dup: cands[m].perm.clone(),
                            perm_canon: cands[i].perm.clone(),
                        },
                    );
                    dup_ids.insert(dup_id);
                    merged += 1;
                }
            }
        }

        if redirects.is_empty() {
            return 0;
        }
        let mut memo = vec![u32::MAX; self.exprs.len()];
        for did in 0..self.decls.len() {
            if !self.decls[did].alive || dup_ids.contains(&(did as u32)) {
                continue;
            }
            let ty = self.decls[did].ty;
            let nty = self.perm_rewrite_expr(ty, &redirects, &mut memo);
            self.decls[did].ty = nty;
            let val = self.decls[did].val;
            if val != u32::MAX {
                let nval = self.perm_rewrite_expr(val, &redirects, &mut memo);
                self.decls[did].val = nval;
            }
        }
        for gi in 0..self.ind_groups.len() {
            for ri in 0..self.ind_groups[gi].recs.len() {
                if !self.decls[self.ind_groups[gi].recs[ri].decl_id as usize].alive {
                    continue;
                }
                for rule_i in 0..self.ind_groups[gi].recs[ri].rules.len() {
                    let rhs = self.ind_groups[gi].recs[ri].rules[rule_i].rhs;
                    let nrhs = self.perm_rewrite_expr(rhs, &redirects, &mut memo);
                    self.ind_groups[gi].recs[ri].rules[rule_i].rhs = nrhs;
                }
            }
        }
        self.pass1_reachability(roots);
        merged
    }

    // -----------------------------------------------------------------------
    // Pass 3: Sound Kernel-Term Normalization (NO --eta!)
    // -----------------------------------------------------------------------

    fn is_eq_refl(&self, mut eid: u32) -> bool {
        eid = self.strip_mdata(eid);
        if self.nid_eq_refl == u32::MAX {
            return false;
        }
        let e1 = self.exprs[eid as usize];
        if e1.tag != TAG_APP {
            return false;
        }
        let f1 = self.strip_mdata(e1.a);
        let e2 = self.exprs[f1 as usize];
        if e2.tag != TAG_APP {
            return false;
        }
        let head = self.strip_mdata(e2.a);
        let h = self.exprs[head as usize];
        h.tag == TAG_CONST && h.a == self.nid_eq_refl
    }

    fn unwrap_eq_symm(&self, mut eid: u32) -> Option<u32> {
        eid = self.strip_mdata(eid);
        if self.nid_eq_symm == u32::MAX {
            return None;
        }
        let e1 = self.exprs[eid as usize];
        if e1.tag != TAG_APP {
            return None;
        }
        let p = e1.b;
        let e2 = self.exprs[self.strip_mdata(e1.a) as usize];
        if e2.tag != TAG_APP {
            return None;
        }
        let e3 = self.exprs[self.strip_mdata(e2.a) as usize];
        if e3.tag != TAG_APP {
            return None;
        }
        let e4 = self.exprs[self.strip_mdata(e3.a) as usize];
        if e4.tag != TAG_APP {
            return None;
        }
        let head = self.exprs[self.strip_mdata(e4.a) as usize];
        if head.tag == TAG_CONST && head.a == self.nid_eq_symm {
            Some(p)
        } else {
            None
        }
    }

    fn is_atomic_expr(&self, eid: u32) -> bool {
        matches!(
            self.exprs[eid as usize].tag,
            TAG_BVAR | TAG_SORT | TAG_CONST | TAG_NATVAL | TAG_STRVAL
        )
    }

    fn count_bvar_and_size(&self, root: u32, target: u32, limit: usize) -> (usize, usize) {
        let mut stack = vec![(root, target)];
        let mut uses = 0usize;
        let mut nodes = 0usize;
        while let Some((eid, k)) = stack.pop() {
            nodes += 1;
            if nodes > limit {
                return (uses + 2, nodes);
            }
            let e = self.exprs[eid as usize];
            match e.tag {
                TAG_BVAR => {
                    if e.a == k {
                        uses += 1;
                    }
                }
                TAG_APP => {
                    stack.push((e.a, k));
                    stack.push((e.b, k));
                }
                TAG_LAM | TAG_FORALLE => {
                    stack.push((e.b, k));
                    stack.push((e.c, k + 1));
                }
                TAG_LETE => {
                    let (t, v, b) = self.expr_let_triple(&e);
                    stack.push((t, k));
                    stack.push((v, k));
                    stack.push((b, k + 1));
                }
                TAG_PROJ | TAG_MDATA => {
                    stack.push((e.c, k));
                }
                _ => {}
            }
        }
        (uses, nodes)
    }

    fn shift_bvars(&mut self, eid: u32, delta: i32, cutoff: u32, cache: &mut HashMap<(u32, u32), u32>) -> u32 {
        if delta == 0 {
            return eid;
        }
        if let Some(&res) = cache.get(&(eid, cutoff)) {
            return res;
        }
        let e = self.exprs[eid as usize];
        let res = match e.tag {
            TAG_BVAR => {
                if e.a >= cutoff {
                    let na = (e.a as i64 + delta as i64) as u32;
                    self.push_expr(CompactExpr {
                        tag: TAG_BVAR,
                        flags: 0,
                        aux: 0,
                        a: na,
                        b: 0,
                        c: 0,
                    })
                } else {
                    eid
                }
            }
            TAG_APP => {
                let nf = self.shift_bvars(e.a, delta, cutoff, cache);
                let na = self.shift_bvars(e.b, delta, cutoff, cache);
                if nf == e.a && na == e.b {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: nf,
                        b: na,
                        c: 0,
                    })
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.shift_bvars(e.b, delta, cutoff, cache);
                let nc = self.shift_bvars(e.c, delta, cutoff + 1, cache);
                if nb == e.b && nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.shift_bvars(t, delta, cutoff, cache);
                let nv = self.shift_bvars(v, delta, cutoff, cache);
                let nb = self.shift_bvars(b, delta, cutoff + 1, cache);
                if nt == t && nv == v && nb == b {
                    eid
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.shift_bvars(e.c, delta, cutoff, cache);
                if nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.shift_bvars(e.c, delta, cutoff, cache),
            _ => eid,
        };
        cache.insert((eid, cutoff), res);
        res
    }

    fn subst_bvar(
        &mut self,
        eid: u32,
        depth: u32,
        arg: u32,
        subst_cache: &mut HashMap<(u32, u32), u32>,
        shift_cache: &mut HashMap<(u32, u32), u32>,
    ) -> u32 {
        if let Some(&res) = subst_cache.get(&(eid, depth)) {
            return res;
        }
        let e = self.exprs[eid as usize];
        let res = match e.tag {
            TAG_BVAR => {
                if e.a == depth {
                    shift_cache.clear();
                    self.shift_bvars(arg, depth as i32, 0, shift_cache)
                } else if e.a > depth {
                    self.push_expr(CompactExpr {
                        tag: TAG_BVAR,
                        flags: 0,
                        aux: 0,
                        a: e.a - 1,
                        b: 0,
                        c: 0,
                    })
                } else {
                    eid
                }
            }
            TAG_APP => {
                let nf = self.subst_bvar(e.a, depth, arg, subst_cache, shift_cache);
                let na = self.subst_bvar(e.b, depth, arg, subst_cache, shift_cache);
                if nf == e.a && na == e.b {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: nf,
                        b: na,
                        c: 0,
                    })
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.subst_bvar(e.b, depth, arg, subst_cache, shift_cache);
                let nc = self.subst_bvar(e.c, depth + 1, arg, subst_cache, shift_cache);
                if nb == e.b && nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.subst_bvar(t, depth, arg, subst_cache, shift_cache);
                let nv = self.subst_bvar(v, depth, arg, subst_cache, shift_cache);
                let nb = self.subst_bvar(b, depth + 1, arg, subst_cache, shift_cache);
                if nt == t && nv == v && nb == b {
                    eid
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.subst_bvar(e.c, depth, arg, subst_cache, shift_cache);
                if nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.subst_bvar(e.c, depth, arg, subst_cache, shift_cache),
            _ => eid,
        };
        subst_cache.insert((eid, depth), res);
        res
    }

    fn normalize_expr(
        &mut self,
        root: u32,
        memo: &mut Vec<u32>,
        rewrites: &mut usize,
    ) -> u32 {
        if root == u32::MAX {
            return u32::MAX;
        }
        if (root as usize) < memo.len() && memo[root as usize] != u32::MAX {
            return memo[root as usize];
        }
        let e = self.exprs[root as usize];
        let mut res = match e.tag {
            TAG_MDATA => {
                *rewrites += 1;
                self.normalize_expr(e.c, memo, rewrites)
            }
            TAG_APP => {
                let nf = self.normalize_expr(e.a, memo, rewrites);
                let na = self.normalize_expr(e.b, memo, rewrites);
                let cur = if nf == e.a && na == e.b {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: nf,
                        b: na,
                        c: 0,
                    })
                };
                self.try_rewrite_app(cur, rewrites)
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.normalize_expr(e.b, memo, rewrites);
                let nc = self.normalize_expr(e.c, memo, rewrites);
                if nb == e.b && nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.normalize_expr(t, memo, rewrites);
                let nv = self.normalize_expr(v, memo, rewrites);
                let nb = self.normalize_expr(b, memo, rewrites);
                let (uses, sz) = self.count_bvar_and_size(nb, 0, 64);
                if (self.is_atomic_expr(nv) && sz <= 64) || (uses <= 1 && sz <= 64) {
                    *rewrites += 1;
                    let mut sc = HashMap::new();
                    let mut shc = HashMap::new();
                    self.subst_bvar(nb, 0, nv, &mut sc, &mut shc)
                } else if nt == t && nv == v && nb == b {
                    root
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.normalize_expr(e.c, memo, rewrites);
                if let Some(field) = self.try_proj_ctor(e.a, e.b, nc) {
                    // v3 Pass 3B: saturated constructor projection (kernel iota).
                    *rewrites += 1;
                    self.stat_proj_ctor += 1;
                    field
                } else if nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            _ => root,
        };
        if res != root {
            res = self.strip_mdata(res);
        }
        if (root as usize) < memo.len() {
            memo[root as usize] = res;
        }
        res
    }

    fn try_rewrite_app(&mut self, eid: u32, rewrites: &mut usize) -> u32 {
        let e = self.exprs[eid as usize];
        if e.tag != TAG_APP {
            return eid;
        }
        let fn_expr = self.exprs[e.a as usize];
        let arg = e.b;

        // 1. Beta reduction for safe/small redexes
        if fn_expr.tag == TAG_LAM {
            let (uses, sz) = self.count_bvar_and_size(fn_expr.c, 0, 64);
            if (self.is_atomic_expr(arg) && sz <= 64) || (uses <= 1 && sz <= 64) {
                *rewrites += 1;
                let mut sc = HashMap::new();
                let mut shc = HashMap::new();
                return self.subst_bvar(fn_expr.c, 0, arg, &mut sc, &mut shc);
            }
        }

        // 2. id _ x -> x
        if self.nid_id != u32::MAX && fn_expr.tag == TAG_APP {
            let head = self.exprs[fn_expr.a as usize];
            if head.tag == TAG_CONST && head.a == self.nid_id {
                *rewrites += 1;
                return arg;
            }
        }

        // 3. Eq.symm (Eq.symm p) -> p, and Eq.symm (Eq.refl ..) -> Eq.refl ..
        if let Some(outer_p) = self.unwrap_eq_symm(eid) {
            if let Some(inner_p) = self.unwrap_eq_symm(outer_p) {
                *rewrites += 1;
                return inner_p;
            }
            if self.is_eq_refl(outer_p) {
                *rewrites += 1;
                self.stat_symm_refl += 1;
                return outer_p;
            }
        }

        // 4. Eq.mp (Eq.refl _ _) a -> a  and  Eq.mpr (Eq.refl _ _) b -> b
        if fn_expr.tag == TAG_APP {
            let h = fn_expr.b;
            let f2 = self.exprs[fn_expr.a as usize];
            if f2.tag == TAG_APP {
                let f3 = self.exprs[f2.a as usize];
                if f3.tag == TAG_APP {
                    let head = self.exprs[f3.a as usize];
                    if head.tag == TAG_CONST
                        && ((self.nid_eq_mp != u32::MAX && head.a == self.nid_eq_mp)
                            || (self.nid_eq_mpr != u32::MAX && head.a == self.nid_eq_mpr))
                        && self.is_eq_refl(h)
                    {
                        *rewrites += 1;
                        return arg;
                    }
                }
            }
        }

        // 5. Eq.trans (Eq.refl _ _) p -> p  and  Eq.trans p (Eq.refl _ _) -> p
        // Eq.trans : ∀ {α : Sort u} {a b c : α}, a = b → b = c → a = c  (6 args: α, a, b, c, h1, h2)
        if self.nid_eq_trans != u32::MAX && fn_expr.tag == TAG_APP {
            let h1 = fn_expr.b;
            let h2 = arg;
            let f2 = self.exprs[fn_expr.a as usize]; // arg 4 = c
            if f2.tag == TAG_APP {
                let f3 = self.exprs[f2.a as usize]; // arg 3 = b
                if f3.tag == TAG_APP {
                    let f4 = self.exprs[f3.a as usize]; // arg 2 = a
                    if f4.tag == TAG_APP {
                        let f5 = self.exprs[f4.a as usize]; // arg 1 = α
                        if f5.tag == TAG_APP {
                            let head = self.exprs[f5.a as usize];
                            if head.tag == TAG_CONST && head.a == self.nid_eq_trans {
                                if self.is_eq_refl(h1) {
                                    *rewrites += 1;
                                    return h2;
                                }
                                if self.is_eq_refl(h2) {
                                    *rewrites += 1;
                                    return h1;
                                }
                            }
                        }
                    }
                }
            }
        }

        // 6. v3 Pass 3B spine rules (all kernel-defeq, exact arities only).
        if let Some(res) = self.try_rewrite_app_v3(eid, rewrites) {
            return res;
        }

        eid
    }

    fn try_rewrite_app_v3(&mut self, eid: u32, rewrites: &mut usize) -> Option<u32> {
        let (head, argc) = self.spine_head_count(eid);
        let he = self.exprs[head as usize];
        if he.tag != TAG_CONST {
            return None;
        }
        let name = he.a;
        let watched = (self.nid_eq_rec != u32::MAX && name == self.nid_eq_rec)
            || (self.nid_eq_ndrec != u32::MAX && name == self.nid_eq_ndrec)
            || (self.nid_eq_rec_on != u32::MAX && name == self.nid_eq_rec_on)
            || (self.nid_eq_ndrec_on != u32::MAX && name == self.nid_eq_ndrec_on)
            || (self.nid_congr_arg != u32::MAX && name == self.nid_congr_arg)
            || (self.nid_function_comp != u32::MAX && name == self.nid_function_comp)
            || (self.nid_prod_fst != u32::MAX && name == self.nid_prod_fst)
            || (self.nid_prod_snd != u32::MAX && name == self.nid_prod_snd);
        if !watched {
            return None;
        }
        let mut args = Vec::with_capacity(argc);
        self.spine_args(eid, &mut args);

        // Eq.rec / Eq.ndrec: [α, a, motive, minor, b, h], h = Eq.refl .. -> minor
        if (name == self.nid_eq_rec || name == self.nid_eq_ndrec)
            && args.len() == 6
            && self.is_eq_refl(args[5])
        {
            *rewrites += 1;
            self.stat_eq_rec_refl += 1;
            return Some(args[3]);
        }
        // Eq.recOn / Eq.ndrecOn: [α, a, motive, b, h, minor], h = Eq.refl .. -> minor
        if (name == self.nid_eq_rec_on || name == self.nid_eq_ndrec_on)
            && args.len() == 6
            && self.is_eq_refl(args[4])
        {
            *rewrites += 1;
            self.stat_eq_rec_refl += 1;
            return Some(args[5]);
        }
        // congrArg: [α, β, a, b, f, h], h = Eq.refl .. -> @Eq.refl β (f a)
        if name == self.nid_congr_arg
            && args.len() == 6
            && self.nid_eq_refl != u32::MAX
            && self.is_eq_refl(args[5])
        {
            let us: Vec<u32> = self.const_levels(&he).to_vec();
            if us.len() == 2 {
                *rewrites += 1;
                self.stat_congr_arg_refl += 1;
                let fa = self.push_app(args[4], args[2]);
                let rc = self.push_const(self.nid_eq_refl, &[us[1]]);
                let r1 = self.push_app(rc, args[1]);
                return Some(self.push_app(r1, fa));
            }
            return None;
        }
        // Function.comp: [α, β, δ, f, g, x] -> f (g x)  (delta + beta)
        if name == self.nid_function_comp && args.len() == 6 {
            *rewrites += 1;
            self.stat_function_comp += 1;
            let gx = self.push_app(args[4], args[5]);
            return Some(self.push_app(args[3], gx));
        }
        // Prod.fst / Prod.snd (constant form): [α, β, p], p = @Prod.mk [α, β, x, y]
        if (name == self.nid_prod_fst || name == self.nid_prod_snd)
            && args.len() == 3
            && self.nid_prod_mk != u32::MAX
        {
            let (mhead, margc) = self.spine_head_count(args[2]);
            let mhe = self.exprs[mhead as usize];
            if mhe.tag == TAG_CONST && mhe.a == self.nid_prod_mk && margc == 4 {
                let mut margs = Vec::with_capacity(margc);
                self.spine_args(args[2], &mut margs);
                *rewrites += 1;
                self.stat_prod_const_proj += 1;
                return Some(if name == self.nid_prod_fst {
                    margs[2]
                } else {
                    margs[3]
                });
            }
        }
        None
    }

    pub fn pass3_normalize(&mut self) -> usize {
        self.ensure_ctor_info();
        let mut rewrites = 0usize;
        let orig_len = self.exprs.len();
        let mut memo = vec![u32::MAX; orig_len];

        for did in 0..self.decls.len() {
            // v3: also normalize Def/Opaque bodies and the types of Thm/Def/Opaque.
            // Every rule is kernel-defeq (beta/zeta/Eq-iota/Proj-iota/comp-delta),
            // so definitional unfolding behaviour is preserved. Inductive/Ctor/Rec
            // types and recursor rules stay untouched, as do protected decls.
            if !self.decls[did].alive
                || !matches!(
                    self.decls[did].kind,
                    BigDeclKind::Thm | BigDeclKind::Def | BigDeclKind::Opaque
                )
                || self.decls[did].protected
            {
                continue;
            }
            let ty = self.decls[did].ty;
            let nty = self.normalize_expr(ty, &mut memo, &mut rewrites);
            self.decls[did].ty = nty;
            let val = self.decls[did].val;
            if val != u32::MAX {
                let nval = self.normalize_expr(val, &mut memo, &mut rewrites);
                self.decls[did].val = nval;
            }
        }

        rewrites
    }

    // -----------------------------------------------------------------------
    // Pass 4: Multi-Round Fixed-Point Single-Use Theorem Inlining
    // -----------------------------------------------------------------------

    fn subst_levels_in_level(
        &mut self,
        lid: u32,
        lparams: &[u32],
        args: &[u32],
        cache: &mut HashMap<u32, u32>,
    ) -> u32 {
        if lparams.is_empty() {
            return lid;
        }
        if let Some(&res) = cache.get(&lid) {
            return res;
        }
        let lv = self.levels[lid as usize];
        let res = match lv.tag {
            LVL_ZERO => lid,
            LVL_PARAM => {
                if let Some(pos) = lparams.iter().position(|&p| p == lv.a) {
                    args[pos]
                } else {
                    lid
                }
            }
            LVL_SUCC => {
                let na = self.subst_levels_in_level(lv.a, lparams, args, cache);
                if na == lv.a {
                    lid
                } else {
                    self.push_level(CompactLevel {
                        tag: LVL_SUCC,
                        _pad: [0; 3],
                        a: na,
                        b: 0,
                    })
                }
            }
            LVL_MAX | LVL_IMAX => {
                let na = self.subst_levels_in_level(lv.a, lparams, args, cache);
                let nb = self.subst_levels_in_level(lv.b, lparams, args, cache);
                if na == lv.a && nb == lv.b {
                    lid
                } else {
                    self.push_level(CompactLevel {
                        tag: lv.tag,
                        _pad: [0; 3],
                        a: na,
                        b: nb,
                    })
                }
            }
            _ => lid,
        };
        cache.insert(lid, res);
        res
    }

    fn subst_levels_in_expr(
        &mut self,
        eid: u32,
        lparams: &[u32],
        args: &[u32],
        ecache: &mut HashMap<u32, u32>,
        lcache: &mut HashMap<u32, u32>,
    ) -> u32 {
        if lparams.is_empty() {
            return eid;
        }
        if let Some(&res) = ecache.get(&eid) {
            return res;
        }
        let e = self.exprs[eid as usize];
        let res = match e.tag {
            TAG_BVAR | TAG_NATVAL | TAG_STRVAL => eid,
            TAG_SORT => {
                let nlv = self.subst_levels_in_level(e.a, lparams, args, lcache);
                if nlv == e.a {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_SORT,
                        flags: 0,
                        aux: 0,
                        a: nlv,
                        b: 0,
                        c: 0,
                    })
                }
            }
            TAG_CONST => {
                let us: Vec<u32> = self.const_levels(&e).to_vec();
                let mut changed = false;
                let mut new_us = Vec::with_capacity(us.len());
                for u in us {
                    let nu = self.subst_levels_in_level(u, lparams, args, lcache);
                    if nu != u {
                        changed = true;
                    }
                    new_us.push(nu);
                }
                if !changed {
                    eid
                } else {
                    let off = self.level_pool.len() as u32;
                    let len = new_us.len() as u32;
                    self.level_pool.extend_from_slice(&new_us);
                    self.push_expr(CompactExpr {
                        tag: TAG_CONST,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: len,
                    })
                }
            }
            TAG_APP => {
                let nf = self.subst_levels_in_expr(e.a, lparams, args, ecache, lcache);
                let na = self.subst_levels_in_expr(e.b, lparams, args, ecache, lcache);
                if nf == e.a && na == e.b {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: nf,
                        b: na,
                        c: 0,
                    })
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.subst_levels_in_expr(e.b, lparams, args, ecache, lcache);
                let nc = self.subst_levels_in_expr(e.c, lparams, args, ecache, lcache);
                if nb == e.b && nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.subst_levels_in_expr(t, lparams, args, ecache, lcache);
                let nv = self.subst_levels_in_expr(v, lparams, args, ecache, lcache);
                let nb = self.subst_levels_in_expr(b, lparams, args, ecache, lcache);
                if nt == t && nv == v && nb == b {
                    eid
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.subst_levels_in_expr(e.c, lparams, args, ecache, lcache);
                if nc == e.c {
                    eid
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.subst_levels_in_expr(e.c, lparams, args, ecache, lcache),
            _ => eid,
        };
        ecache.insert(eid, res);
        res
    }

    fn inline_rewrite_expr(
        &mut self,
        root: u32,
        inline_mask: &[bool],
        memo: &mut Vec<u32>,
    ) -> u32 {
        if root == u32::MAX {
            return u32::MAX;
        }
        if (root as usize) < memo.len() && memo[root as usize] != u32::MAX {
            return memo[root as usize];
        }
        let e = self.exprs[root as usize];
        let res = match e.tag {
            TAG_CONST => {
                if let Some(did) = self.decl_of_name(e.a) {
                    if inline_mask[did as usize] {
                        let d_val = self.decls[did as usize].val;
                        let d_lps = self.decls[did as usize].level_params.clone();
                        let us: Vec<u32> = self.const_levels(&e).to_vec();
                        if d_lps.len() == us.len() {
                            if d_lps.is_empty() {
                                d_val
                            } else {
                                let mut ec = HashMap::new();
                                let mut lc = HashMap::new();
                                self.subst_levels_in_expr(d_val, &d_lps, &us, &mut ec, &mut lc)
                            }
                        } else {
                            root
                        }
                    } else {
                        root
                    }
                } else {
                    root
                }
            }
            TAG_APP => {
                let nf = self.inline_rewrite_expr(e.a, inline_mask, memo);
                let na = self.inline_rewrite_expr(e.b, inline_mask, memo);
                if nf == e.a && na == e.b {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_APP,
                        flags: 0,
                        aux: 0,
                        a: nf,
                        b: na,
                        c: 0,
                    })
                }
            }
            TAG_LAM | TAG_FORALLE => {
                let nb = self.inline_rewrite_expr(e.b, inline_mask, memo);
                let nc = self.inline_rewrite_expr(e.c, inline_mask, memo);
                if nb == e.b && nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: e.tag,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: nb,
                        c: nc,
                    })
                }
            }
            TAG_LETE => {
                let (t, v, b) = self.expr_let_triple(&e);
                let nt = self.inline_rewrite_expr(t, inline_mask, memo);
                let nv = self.inline_rewrite_expr(v, inline_mask, memo);
                let nb = self.inline_rewrite_expr(b, inline_mask, memo);
                if nt == t && nv == v && nb == b {
                    root
                } else {
                    let off = self.aux_u32_pool.len() as u32;
                    self.aux_u32_pool.push(nt);
                    self.aux_u32_pool.push(nv);
                    self.aux_u32_pool.push(nb);
                    self.push_expr(CompactExpr {
                        tag: TAG_LETE,
                        flags: e.flags,
                        aux: 0,
                        a: e.a,
                        b: off,
                        c: 0,
                    })
                }
            }
            TAG_PROJ => {
                let nc = self.inline_rewrite_expr(e.c, inline_mask, memo);
                if nc == e.c {
                    root
                } else {
                    self.push_expr(CompactExpr {
                        tag: TAG_PROJ,
                        flags: 0,
                        aux: 0,
                        a: e.a,
                        b: e.b,
                        c: nc,
                    })
                }
            }
            TAG_MDATA => self.inline_rewrite_expr(e.c, inline_mask, memo),
            _ => root,
        };
        if (root as usize) < memo.len() {
            memo[root as usize] = res;
        }
        res
    }

    #[allow(dead_code)]
    pub fn pass4_inline(&mut self, rounds: usize, roots: &[u32]) -> usize {
        self.pass4_inline_v2(rounds, roots, 2, 32, None)
    }

    fn pass4_inline_round(
        &mut self,
        roots: &[u32],
        allow_multi: bool,
        max_multi_uses: u32,
        max_multi_size: usize,
        extra_inline: Option<&HashSet<u32>>,
    ) -> (usize, usize) {
        let n = self.decls.len();
        let mut uses = vec![0u32; n];
        let mut non_thm_or_ty_used = vec![false; n];
        let mut visited = BitSet::new(self.exprs.len());
        let mut stack = Vec::with_capacity(256);
        let mut refs = Vec::with_capacity(64);

        for did in 0..n {
            if !self.decls[did].alive {
                continue;
            }
            refs.clear();
            visited.clear();
            self.collect_expr_decl_refs(
                self.decls[did].ty,
                &mut visited,
                &mut stack,
                &mut refs,
            );
            for &r in &refs {
                if (r as usize) < n {
                    uses[r as usize] = uses[r as usize].saturating_add(1);
                    non_thm_or_ty_used[r as usize] = true;
                }
            }
            if self.decls[did].val != u32::MAX {
                refs.clear();
                visited.clear();
                self.collect_expr_decl_refs(
                    self.decls[did].val,
                    &mut visited,
                    &mut stack,
                    &mut refs,
                );
                let is_non_rewritable =
                    self.decls[did].kind != BigDeclKind::Thm || self.decls[did].protected;
                for &r in &refs {
                    if (r as usize) < n {
                        uses[r as usize] = uses[r as usize].saturating_add(1);
                        if is_non_rewritable {
                            non_thm_or_ty_used[r as usize] = true;
                        }
                    }
                }
            }
        }
        for grp in &self.ind_groups {
            for rc in &grp.recs {
                if !self.decls[rc.decl_id as usize].alive {
                    continue;
                }
                for rule in &rc.rules {
                    refs.clear();
                    visited.clear();
                    self.collect_expr_decl_refs(
                        rule.rhs,
                        &mut visited,
                        &mut stack,
                        &mut refs,
                    );
                    for &r in &refs {
                        if (r as usize) < n {
                            uses[r as usize] = uses[r as usize].saturating_add(1);
                            non_thm_or_ty_used[r as usize] = true;
                        }
                    }
                }
            }
        }

        // Pass 5C root guard: a candidate that is itself a reachability root
        // cannot be killed after inlining, so inlining cannot save its
        // declaration or type DAG; on the full RH spine (--all-roots) this
        // measured +205,782 emitted exprs. Roots in shaken configs are
        // already protected, so this only changes full-spine mode. An
        // explicit schedule entry still overrides.
        let root_set: HashSet<u32> = roots.iter().copied().collect();

        let mut inline_mask = vec![false; n];
        let mut round_candidates = 0usize;
        for did in 0..n {
            let d = &self.decls[did];
            if !d.alive
                || d.kind != BigDeclKind::Thm
                || d.protected
                || d.val == u32::MAX
                || non_thm_or_ty_used[did]
            {
                continue;
            }
            let u = uses[did];
            if u == 0 {
                continue;
            }
            let is_sched = extra_inline.is_some_and(|s| s.contains(&d.id));
            if root_set.contains(&d.id) && !is_sched {
                continue;
            }
            let eligible = u == 1
                || is_sched
                || (allow_multi
                    && u <= max_multi_uses
                    && {
                        // Pass 5C smart gate. Emission (Pass 5) hash-conses
                        // globally, so inlining a monomorphic body (no level
                        // params) reuses the exact same DAG nodes at every
                        // site: its unique-node delta is <= 0 regardless of
                        // use count, and killing the decl also drops its type
                        // DAG. Polymorphic bodies create one level-instantiated
                        // variant per distinct call site, so they keep the
                        // strict (u-1)*size budget.
                        let mono = d.level_params.is_empty();
                        let cap = if mono { 4096 } else { max_multi_size };
                        let dag_size =
                            self.expr_dag_size_bounded(d.val, &mut visited, &mut stack, cap);
                        dag_size <= cap
                            && (mono || (u as usize - 1).saturating_mul(dag_size) <= 512)
                    });
            if eligible
                && !self.expr_references_decl(d.val, d.name_idx, &mut visited, &mut stack)
            {
                inline_mask[did] = true;
                round_candidates += 1;
            }
        }

        if round_candidates == 0 {
            return (0, 0);
        }

        // Do not inline a theorem into itself or into another theorem that is also being inlined in the same round
        // (avoiding chains in a single pass; multi-round handles chains cleanly!)
        for did in 0..n {
            if inline_mask[did] {
                refs.clear();
                visited.clear();
                self.collect_expr_decl_refs(
                    self.decls[did].val,
                    &mut visited,
                    &mut stack,
                    &mut refs,
                );
                if refs.iter().any(|&r| inline_mask[r as usize]) {
                    inline_mask[did] = false;
                    round_candidates -= 1;
                }
            }
        }

        if round_candidates == 0 {
            return (0, 0);
        }

        // Pass 5C measurement: exact live DAG size around this round.
        let live_before = self.live_dag_nodes();

        let orig_len = self.exprs.len();
        let mut memo = vec![u32::MAX; orig_len];
        for did in 0..n {
            if !self.decls[did].alive
                || self.decls[did].kind != BigDeclKind::Thm
                || self.decls[did].protected
                || inline_mask[did]
            {
                continue;
            }
            let val = self.decls[did].val;
            if val != u32::MAX {
                let nval = self.inline_rewrite_expr(val, &inline_mask, &mut memo);
                self.decls[did].val = nval;
            }
        }

        let killed = self.pass1_reachability(roots);
        let live_after = self.live_dag_nodes();
        eprintln!(
            "[collapse-big] pass4 round live DAG nodes: {} -> {} (delta {})",
            live_before,
            live_after,
            live_after as i64 - live_before as i64
        );
        (round_candidates, killed)
    }

    pub fn pass4_inline_v2(
        &mut self,
        rounds: usize,
        roots: &[u32],
        max_multi_uses: u32,
        max_multi_size: usize,
        extra_inline: Option<&HashSet<u32>>,
    ) -> usize {
        if rounds == 0 {
            return 0;
        }
        let mut total_inlined = 0usize;
        let n = self.decls.len();

        // Phase 4A: Single-Use Chain Drain (u == 1 + explicit schedule only)
        for round in 0..rounds {
            let (inlined, killed) =
                self.pass4_inline_round(roots, false, max_multi_uses, max_multi_size, extra_inline);
            eprintln!(
                "[collapse-big] pass4A round {}/{}: inlined={} killed={}",
                round + 1,
                rounds,
                inlined,
                killed
            );
            total_inlined += killed;
            if inlined == 0 || (n >= 1000 && inlined < 10 && killed < 10) {
                break;
            }
        }

        // Phase 4B: Multi-Use + Polymorphic Inlining
        let rounds_b = rounds.max(2) / 2;
        for round in 0..rounds_b {
            let (inlined, killed) =
                self.pass4_inline_round(roots, true, max_multi_uses, max_multi_size, extra_inline);
            eprintln!(
                "[collapse-big] pass4B round {}/{}: inlined={} killed={}",
                round + 1,
                rounds_b,
                inlined,
                killed
            );
            total_inlined += killed;
            if inlined == 0 || (n >= 1000 && inlined < 10 && killed < 10) {
                break;
            }
        }

        total_inlined
    }

    // -----------------------------------------------------------------------
    // Pass 5: Open-Addressed Hash-Consing & Clean lean4export 3.1.0 Emission
    // -----------------------------------------------------------------------

    pub fn pass5_emit_ndjson<W: Write>(&self, mut w: W) -> io::Result<(usize, usize, usize, usize)> {
        if let Some(meta) = &self.meta_line {
            w.write_all(meta.as_bytes())?;
            if !meta.ends_with('\n') {
                w.write_all(b"\n")?;
            }
        } else {
            w.write_all(
                b"{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0000000000000000000000000000000000000000\",\"version\":\"4.33.1\"}}}\n",
            )?;
        }

        // Dense remapping tables (old_id -> new_id, u32::MAX = not yet emitted)
        let mut name_remap = vec![u32::MAX; self.names.entries.len()];
        name_remap[0] = 0;
        let mut next_name_id: u32 = 1;

        let mut level_remap = vec![u32::MAX; self.levels.len()];
        level_remap[0] = 0;
        let mut next_level_id: u32 = 1;
        let mut level_hc: HashMap<(u8, u32, u32), u32> = HashMap::new();

        let mut expr_remap = vec![u32::MAX; self.exprs.len()];
        let mut next_expr_id: u32 = 0;

        // Open-addressed hash table for deduplicated Exprs (4 bytes/slot!)
        let mut hc = ExprHashCons::new(self.exprs.len().clamp(1024, 1 << 24));

        // Reusable stacks for iterative topological emission
        let mut name_stack: Vec<u32> = Vec::with_capacity(32);
        let mut level_stack: Vec<(u32, bool)> = Vec::with_capacity(64);
        let mut expr_stack: Vec<(u32, bool)> = Vec::with_capacity(256);
        let mut itoa_buf = Vec::with_capacity(32);

        // Helper closures via local structs/functions
        macro_rules! emit_name {
            ($nid:expr) => {
                emit_name_rec(
                    &self.names,
                    $nid,
                    &mut name_remap,
                    &mut next_name_id,
                    &mut name_stack,
                    &mut w,
                )?
            };
        }

        macro_rules! emit_expr {
            ($eid:expr) => {
                emit_expr_rec(
                    self,
                    $eid,
                    &mut name_remap,
                    &mut next_name_id,
                    &mut name_stack,
                    &mut level_remap,
                    &mut next_level_id,
                    &mut level_stack,
                    &mut level_hc,
                    &mut expr_remap,
                    &mut next_expr_id,
                    &mut expr_stack,
                    &mut hc,
                    &mut w,
                )?
            };
        }

        let mut emitted_ind_groups = vec![false; self.ind_groups.len()];
        let mut emitted_decls = 0usize;

        for d in &self.decls {
            if !d.alive {
                continue;
            }
            if d.ind_group != u32::MAX {
                let gi = d.ind_group as usize;
                if emitted_ind_groups[gi] {
                    continue;
                }
                emitted_ind_groups[gi] = true;
                let grp = &self.ind_groups[gi];

                // Ensure all names, levelParams, types, and rule rhss are emitted first
                for t in &grp.types {
                    let td = &self.decls[t.decl_id as usize];
                    emit_name!(td.name_idx);
                    for &lp in &td.level_params {
                        emit_name!(lp);
                    }
                    for &an in &td.all_names {
                        emit_name!(an);
                    }
                    for &cn in &t.ctors {
                        emit_name!(cn);
                    }
                    emit_expr!(td.ty);
                }
                for ct in &grp.ctors {
                    let cd = &self.decls[ct.decl_id as usize];
                    emit_name!(cd.name_idx);
                    emit_name!(ct.induct_name);
                    for &lp in &cd.level_params {
                        emit_name!(lp);
                    }
                    emit_expr!(cd.ty);
                }
                for rc in &grp.recs {
                    let rd = &self.decls[rc.decl_id as usize];
                    emit_name!(rd.name_idx);
                    for &lp in &rd.level_params {
                        emit_name!(lp);
                    }
                    for &an in &rd.all_names {
                        emit_name!(an);
                    }
                    emit_expr!(rd.ty);
                    for rule in &rc.rules {
                        emit_name!(rule.ctor_name);
                        emit_expr!(rule.rhs);
                    }
                }

                // Emit inductive JSON line
                w.write_all(b"{\"inductive\":{\"ctors\":[")?;
                for (i, ct) in grp.ctors.iter().enumerate() {
                    if i > 0 {
                        w.write_all(b",")?;
                    }
                    let cd = &self.decls[ct.decl_id as usize];
                    write!(
                        w,
                        "{{\"cidx\":{},\"induct\":{},\"isUnsafe\":{},\"levelParams\":[",
                        ct.cidx,
                        name_remap[ct.induct_name as usize],
                        cd.is_unsafe
                    )?;
                    for (li, &lp) in cd.level_params.iter().enumerate() {
                        if li > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    write!(
                        w,
                        "],\"name\":{},\"numFields\":{},\"numParams\":{},\"type\":{}}}",
                        name_remap[cd.name_idx as usize],
                        ct.num_fields,
                        ct.num_params,
                        expr_remap[cd.ty as usize]
                    )?;
                }
                w.write_all(b"],\"recs\":[")?;
                for (i, rc) in grp.recs.iter().enumerate() {
                    if i > 0 {
                        w.write_all(b",")?;
                    }
                    let rd = &self.decls[rc.decl_id as usize];
                    w.write_all(b"{\"all\":[")?;
                    for (ai, &an) in rd.all_names.iter().enumerate() {
                        if ai > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[an as usize], &mut itoa_buf)?;
                    }
                    write!(
                        w,
                        "],\"isUnsafe\":{},\"k\":{},\"levelParams\":[",
                        rd.is_unsafe, rc.k
                    )?;
                    for (li, &lp) in rd.level_params.iter().enumerate() {
                        if li > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    write!(
                        w,
                        "],\"name\":{},\"numIndices\":{},\"numMinors\":{},\"numMotives\":{},\"numParams\":{},\"rules\":[",
                        name_remap[rd.name_idx as usize],
                        rc.num_indices,
                        rc.num_minors,
                        rc.num_motives,
                        rc.num_params
                    )?;
                    for (ri, rule) in rc.rules.iter().enumerate() {
                        if ri > 0 {
                            w.write_all(b",")?;
                        }
                        write!(
                            w,
                            "{{\"ctor\":{},\"nfields\":{},\"rhs\":{}}}",
                            name_remap[rule.ctor_name as usize],
                            rule.nfields,
                            expr_remap[rule.rhs as usize]
                        )?;
                    }
                    write!(w, "],\"type\":{}}}", expr_remap[rd.ty as usize])?;
                }
                w.write_all(b"],\"types\":[")?;
                for (i, t) in grp.types.iter().enumerate() {
                    if i > 0 {
                        w.write_all(b",")?;
                    }
                    let td = &self.decls[t.decl_id as usize];
                    w.write_all(b"{\"all\":[")?;
                    for (ai, &an) in td.all_names.iter().enumerate() {
                        if ai > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[an as usize], &mut itoa_buf)?;
                    }
                    w.write_all(b"],\"ctors\":[")?;
                    for (ci, &cn) in t.ctors.iter().enumerate() {
                        if ci > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[cn as usize], &mut itoa_buf)?;
                    }
                    write!(
                        w,
                        "],\"isRec\":{},\"isReflexive\":{},\"isUnsafe\":{},\"levelParams\":[",
                        t.is_rec, t.is_reflexive, td.is_unsafe
                    )?;
                    for (li, &lp) in td.level_params.iter().enumerate() {
                        if li > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    write!(
                        w,
                        "],\"name\":{},\"numIndices\":{},\"numNested\":{},\"numParams\":{},\"type\":{}}}",
                        name_remap[td.name_idx as usize],
                        t.num_indices,
                        t.num_nested,
                        t.num_params,
                        expr_remap[td.ty as usize]
                    )?;
                }
                w.write_all(b"]}}\n")?;
                emitted_decls += grp.types.len() + grp.ctors.len() + grp.recs.len();
                continue;
            }

            emit_name!(d.name_idx);
            for &lp in &d.level_params {
                emit_name!(lp);
            }
            for &an in &d.all_names {
                emit_name!(an);
            }
            let nty = emit_expr!(d.ty);
            let nval = if d.val != u32::MAX {
                emit_expr!(d.val)
            } else {
                u32::MAX
            };

            match d.kind {
                BigDeclKind::Axiom => {
                    write!(w, "{{\"axiom\":{{\"isUnsafe\":{},\"levelParams\":[", d.is_unsafe)?;
                    for (i, &lp) in d.level_params.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    writeln!(
                        w,
                        "],\"name\":{},\"type\":{}}}}}",
                        name_remap[d.name_idx as usize], nty
                    )?;
                }
                BigDeclKind::Def => {
                    w.write_all(b"{\"def\":{\"all\":[")?;
                    for (i, &an) in d.all_names.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[an as usize], &mut itoa_buf)?;
                    }
                    w.write_all(b"]")?;
                    match d.hints {
                        HINT_OPAQUE => w.write_all(b",\"hints\":\"opaque\"")?,
                        HINT_ABBREV => w.write_all(b",\"hints\":\"abbrev\"")?,
                        HINT_REGULAR => write!(w, ",\"hints\":{{\"regular\":{}}}", d.hints_regular)?,
                        _ => {}
                    }
                    w.write_all(b",\"levelParams\":[")?;
                    for (i, &lp) in d.level_params.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    let safety_str = match d.safety {
                        SAFETY_UNSAFE => "unsafe",
                        SAFETY_PARTIAL => "partial",
                        _ => "safe",
                    };
                    writeln!(
                        w,
                        "],\"name\":{},\"safety\":\"{}\",\"type\":{},\"value\":{}}}}}",
                        name_remap[d.name_idx as usize], safety_str, nty, nval
                    )?;
                }
                BigDeclKind::Thm => {
                    w.write_all(b"{\"thm\":{\"all\":[")?;
                    for (i, &an) in d.all_names.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[an as usize], &mut itoa_buf)?;
                    }
                    w.write_all(b"],\"levelParams\":[")?;
                    for (i, &lp) in d.level_params.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    writeln!(
                        w,
                        "],\"name\":{},\"type\":{},\"value\":{}}}}}",
                        name_remap[d.name_idx as usize], nty, nval
                    )?;
                }
                BigDeclKind::Opaque => {
                    w.write_all(b"{\"opaque\":{\"all\":[")?;
                    for (i, &an) in d.all_names.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[an as usize], &mut itoa_buf)?;
                    }
                    write!(w, "],\"isUnsafe\":{},\"levelParams\":[", d.is_unsafe)?;
                    for (i, &lp) in d.level_params.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    writeln!(
                        w,
                        "],\"name\":{},\"type\":{},\"value\":{}}}}}",
                        name_remap[d.name_idx as usize], nty, nval
                    )?;
                }
                BigDeclKind::Quot => {
                    let qk = match d.quot_kind {
                        QUOT_CTOR => "ctor",
                        QUOT_LIFT => "lift",
                        QUOT_IND => "ind",
                        _ => "type",
                    };
                    write!(w, "{{\"quot\":{{\"kind\":\"{}\",\"levelParams\":[", qk)?;
                    for (i, &lp) in d.level_params.iter().enumerate() {
                        if i > 0 {
                            w.write_all(b",")?;
                        }
                        write_u32(&mut w, name_remap[lp as usize], &mut itoa_buf)?;
                    }
                    writeln!(
                        w,
                        "],\"name\":{},\"type\":{}}}}}",
                        name_remap[d.name_idx as usize], nty
                    )?;
                }
                _ => {}
            }
            emitted_decls += 1;
        }

        w.flush()?;
        Ok((
            emitted_decls,
            (next_name_id - 1) as usize,
            (next_level_id - 1) as usize,
            next_expr_id as usize,
        ))
    }
}

fn drain_live_stack(arena: &CompactArena, visited: &mut BitSet, stack: &mut Vec<u32>) -> usize {
    let mut count = 0usize;
    while let Some(eid) = stack.pop() {
        if eid == u32::MAX || !visited.insert(eid as usize) {
            continue;
        }
        count += 1;
        let e = arena.exprs[eid as usize];
        match e.tag {
            TAG_APP => {
                stack.push(e.a);
                stack.push(e.b);
            }
            TAG_LAM | TAG_FORALLE => {
                stack.push(e.b);
                stack.push(e.c);
            }
            TAG_LETE => {
                let (t, v, b) = arena.expr_let_triple(&e);
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            TAG_PROJ | TAG_MDATA => stack.push(e.c),
            _ => {}
        }
    }
    count
}

// ---------------------------------------------------------------------------
// Open-Addressed Hash-Consing Table for Pass 5 (4 bytes/slot)
// ---------------------------------------------------------------------------

struct ExprHashCons {
    slots: Vec<u32>,
    nodes: Vec<CompactExpr>,
    level_pool: Vec<u32>,
    aux_pool: Vec<u32>,
    lit_bytes: Vec<u8>,
}

impl ExprHashCons {
    fn new(initial_cap: usize) -> Self {
        let cap = initial_cap.next_power_of_two().max(1024);
        Self {
            slots: vec![u32::MAX; cap],
            nodes: Vec::with_capacity(cap / 2),
            level_pool: Vec::new(),
            aux_pool: Vec::new(),
            lit_bytes: Vec::new(),
        }
    }

    #[inline]
    fn hash_node(&self, e: &CompactExpr, lslice: &[u32], aux3: [u32; 3], lits: &[u8]) -> u64 {
        let mut h = hash_combine(e.tag as u64, ((e.flags as u64) << 16) | (e.aux as u64));
        match e.tag {
            TAG_CONST => {
                h = hash_combine(h, e.a as u64);
                for &lv in lslice {
                    h = hash_combine(h, lv as u64);
                }
            }
            TAG_LETE => {
                // v3: binder name (e.a) is alpha-irrelevant; exclude it so
                // alpha-equivalent lets hash-cons to one emitted node.
                h = hash_combine(h, aux3[0] as u64);
                h = hash_combine(h, aux3[1] as u64);
                h = hash_combine(h, aux3[2] as u64);
            }
            TAG_LAM | TAG_FORALLE => {
                h = hash_combine(h, e.b as u64);
                h = hash_combine(h, e.c as u64);
            }
            TAG_NATVAL | TAG_STRVAL => {
                h = hash_bytes(h, lits);
            }
            _ => {
                h = hash_combine(h, e.a as u64);
                h = hash_combine(h, e.b as u64);
                h = hash_combine(h, e.c as u64);
            }
        }
        h
    }

    fn eq_node(&self, id: u32, e: &CompactExpr, lslice: &[u32], aux3: [u32; 3], lits: &[u8]) -> bool {
        let o = &self.nodes[id as usize];
        if o.tag != e.tag || o.flags != e.flags {
            return false;
        }
        match e.tag {
            TAG_CONST => {
                o.a == e.a
                    && o.c == e.c
                    && &self.level_pool[o.b as usize..(o.b + o.c) as usize] == lslice
            }
            TAG_LETE => {
                self.aux_pool[o.b as usize] == aux3[0]
                    && self.aux_pool[o.b as usize + 1] == aux3[1]
                    && self.aux_pool[o.b as usize + 2] == aux3[2]
            }
            TAG_LAM | TAG_FORALLE => o.b == e.b && o.c == e.c,
            TAG_NATVAL | TAG_STRVAL => {
                &self.lit_bytes[o.a as usize..(o.a + o.b) as usize] == lits
            }
            _ => o.a == e.a && o.b == e.b && o.c == e.c,
        }
    }

    fn rehash(&mut self) {
        let new_cap = self.slots.len() * 2;
        let mut new_slots = vec![u32::MAX; new_cap];
        let mask = new_cap - 1;
        for id in 0..self.nodes.len() as u32 {
            let e = self.nodes[id as usize];
            let lslice = if e.tag == TAG_CONST {
                &self.level_pool[e.b as usize..(e.b + e.c) as usize]
            } else {
                &[]
            };
            let aux3 = if e.tag == TAG_LETE {
                [
                    self.aux_pool[e.b as usize],
                    self.aux_pool[e.b as usize + 1],
                    self.aux_pool[e.b as usize + 2],
                ]
            } else {
                [0, 0, 0]
            };
            let lits = if e.tag == TAG_NATVAL || e.tag == TAG_STRVAL {
                &self.lit_bytes[e.a as usize..(e.a + e.b) as usize]
            } else {
                &[]
            };
            let h = self.hash_node(&e, lslice, aux3, lits);
            let mut s = (h as usize) & mask;
            while new_slots[s] != u32::MAX {
                s = (s + 1) & mask;
            }
            new_slots[s] = id;
        }
        self.slots = new_slots;
    }

    /// Returns `(id, is_new)`
    fn intern(
        &mut self,
        mut e: CompactExpr,
        lslice: &[u32],
        aux3: [u32; 3],
        lits: &[u8],
    ) -> (u32, bool) {
        if (self.nodes.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rehash();
        }
        let mask = self.slots.len() - 1;
        let h = self.hash_node(&e, lslice, aux3, lits);
        let mut s = (h as usize) & mask;
        loop {
            let cur = self.slots[s];
            if cur == u32::MAX {
                let id = self.nodes.len() as u32;
                match e.tag {
                    TAG_CONST => {
                        e.b = self.level_pool.len() as u32;
                        e.c = lslice.len() as u32;
                        self.level_pool.extend_from_slice(lslice);
                    }
                    TAG_LETE => {
                        e.b = self.aux_pool.len() as u32;
                        self.aux_pool.extend_from_slice(&aux3);
                    }
                    TAG_NATVAL | TAG_STRVAL => {
                        e.a = self.lit_bytes.len() as u32;
                        e.b = lits.len() as u32;
                        self.lit_bytes.extend_from_slice(lits);
                    }
                    _ => {}
                }
                self.nodes.push(e);
                self.slots[s] = id;
                return (id, true);
            }
            if self.eq_node(cur, &e, lslice, aux3, lits) {
                return (cur, false);
            }
            s = (s + 1) & mask;
        }
    }
}

// ---------------------------------------------------------------------------
// Iterative Topological Emitters for Pass 5
// ---------------------------------------------------------------------------

fn emit_name_rec<W: Write>(
    names: &NameTable,
    nid: u32,
    remap: &mut [u32],
    next_id: &mut u32,
    stack: &mut Vec<u32>,
    w: &mut W,
) -> io::Result<u32> {
    if remap[nid as usize] != u32::MAX {
        return Ok(remap[nid as usize]);
    }
    stack.clear();
    let mut cur = nid;
    while cur != 0 && remap[cur as usize] == u32::MAX {
        stack.push(cur);
        cur = names.entries[cur as usize].parent;
    }
    for &id in stack.iter().rev() {
        if remap[id as usize] != u32::MAX {
            continue;
        }
        let e = &names.entries[id as usize];
        let new_id = *next_id;
        *next_id += 1;
        remap[id as usize] = new_id;
        let p_new = remap[e.parent as usize];
        match e.kind {
            NAME_STR => {
                write!(w, "{{\"in\":{},\"str\":{{\"pre\":{},\"str\":\"", new_id, p_new)?;
                let seg = &names.bytes[e.str_off as usize..(e.str_off + e.str_len) as usize];
                write_json_escaped(w, seg)?;
                w.write_all(b"\"}}\n")?;
            }
            NAME_NUM => {
                writeln!(
                    w,
                    "{{\"in\":{},\"num\":{{\"i\":{},\"pre\":{}}}}}",
                    new_id, e.num_val, p_new
                )?;
            }
            _ => {}
        }
    }
    Ok(remap[nid as usize])
}

#[allow(clippy::too_many_arguments)]
fn emit_level_rec<W: Write>(
    arena: &CompactArena,
    lid: u32,
    name_remap: &mut [u32],
    next_name_id: &mut u32,
    name_stack: &mut Vec<u32>,
    level_remap: &mut [u32],
    next_level_id: &mut u32,
    level_stack: &mut Vec<(u32, bool)>,
    level_hc: &mut HashMap<(u8, u32, u32), u32>,
    w: &mut W,
) -> io::Result<u32> {
    if level_remap[lid as usize] != u32::MAX {
        return Ok(level_remap[lid as usize]);
    }
    level_stack.clear();
    level_stack.push((lid, false));
    while let Some((cur, ready)) = level_stack.pop() {
        if level_remap[cur as usize] != u32::MAX {
            continue;
        }
        let lv = arena.levels[cur as usize];
        if !ready {
            level_stack.push((cur, true));
            match lv.tag {
                LVL_SUCC => {
                    if level_remap[lv.a as usize] == u32::MAX {
                        level_stack.push((lv.a, false));
                    }
                }
                LVL_MAX | LVL_IMAX => {
                    if level_remap[lv.b as usize] == u32::MAX {
                        level_stack.push((lv.b, false));
                    }
                    if level_remap[lv.a as usize] == u32::MAX {
                        level_stack.push((lv.a, false));
                    }
                }
                _ => {}
            }
        } else {
            let (ra, rb) = match lv.tag {
                LVL_SUCC => (level_remap[lv.a as usize], 0),
                LVL_MAX | LVL_IMAX => (level_remap[lv.a as usize], level_remap[lv.b as usize]),
                LVL_PARAM => {
                    let np = emit_name_rec(
                        &arena.names,
                        lv.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        w,
                    )?;
                    (np, 0)
                }
                _ => (0, 0),
            };
            if let Some(&existing) = level_hc.get(&(lv.tag, ra, rb)) {
                level_remap[cur as usize] = existing;
                continue;
            }
            let new_id = *next_level_id;
            *next_level_id += 1;
            level_remap[cur as usize] = new_id;
            level_hc.insert((lv.tag, ra, rb), new_id);
            match lv.tag {
                LVL_SUCC => {
                    writeln!(w, "{{\"il\":{},\"succ\":{}}}", new_id, ra)?;
                }
                LVL_MAX => {
                    writeln!(w, "{{\"il\":{},\"max\":[{},{}]}}", new_id, ra, rb)?;
                }
                LVL_IMAX => {
                    writeln!(w, "{{\"il\":{},\"imax\":[{},{}]}}", new_id, ra, rb)?;
                }
                LVL_PARAM => {
                    writeln!(w, "{{\"il\":{},\"param\":{}}}", new_id, ra)?;
                }
                _ => {}
            }
        }
    }
    Ok(level_remap[lid as usize])
}

#[allow(clippy::too_many_arguments)]
fn emit_expr_rec<W: Write>(
    arena: &CompactArena,
    eid: u32,
    name_remap: &mut [u32],
    next_name_id: &mut u32,
    name_stack: &mut Vec<u32>,
    level_remap: &mut [u32],
    next_level_id: &mut u32,
    level_stack: &mut Vec<(u32, bool)>,
    level_hc: &mut HashMap<(u8, u32, u32), u32>,
    expr_remap: &mut [u32],
    next_expr_id: &mut u32,
    expr_stack: &mut Vec<(u32, bool)>,
    hc: &mut ExprHashCons,
    w: &mut W,
) -> io::Result<u32> {
    if expr_remap[eid as usize] != u32::MAX {
        return Ok(expr_remap[eid as usize]);
    }
    expr_stack.clear();
    expr_stack.push((eid, false));
    let mut tmp_levels: Vec<u32> = Vec::with_capacity(8);

    while let Some((cur, ready)) = expr_stack.pop() {
        if expr_remap[cur as usize] != u32::MAX {
            continue;
        }
        let e = arena.exprs[cur as usize];
        if e.tag == TAG_MDATA {
            if expr_remap[e.c as usize] != u32::MAX {
                expr_remap[cur as usize] = expr_remap[e.c as usize];
            } else {
                expr_stack.push((cur, true));
                expr_stack.push((e.c, false));
            }
            continue;
        }
        if !ready {
            expr_stack.push((cur, true));
            match e.tag {
                TAG_APP => {
                    if expr_remap[e.b as usize] == u32::MAX {
                        expr_stack.push((e.b, false));
                    }
                    if expr_remap[e.a as usize] == u32::MAX {
                        expr_stack.push((e.a, false));
                    }
                }
                TAG_LAM | TAG_FORALLE => {
                    if expr_remap[e.c as usize] == u32::MAX {
                        expr_stack.push((e.c, false));
                    }
                    if expr_remap[e.b as usize] == u32::MAX {
                        expr_stack.push((e.b, false));
                    }
                }
                TAG_LETE => {
                    let (t, v, b) = arena.expr_let_triple(&e);
                    if expr_remap[b as usize] == u32::MAX {
                        expr_stack.push((b, false));
                    }
                    if expr_remap[v as usize] == u32::MAX {
                        expr_stack.push((v, false));
                    }
                    if expr_remap[t as usize] == u32::MAX {
                        expr_stack.push((t, false));
                    }
                }
                TAG_PROJ if expr_remap[e.c as usize] == u32::MAX => {
                    expr_stack.push((e.c, false));
                }
                _ => {}
            }
        } else {
            let mut remapped = e;
            tmp_levels.clear();
            let mut aux3 = [0u32; 3];
            let mut lits: &[u8] = &[];

            match e.tag {
                TAG_SORT => {
                    remapped.a = emit_level_rec(
                        arena,
                        e.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        level_remap,
                        next_level_id,
                        level_stack,
                        level_hc,
                        w,
                    )?;
                }
                TAG_CONST => {
                    remapped.a = emit_name_rec(
                        &arena.names,
                        e.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        w,
                    )?;
                    for &lv in arena.const_levels(&e) {
                        let nlv = emit_level_rec(
                            arena,
                            lv,
                            name_remap,
                            next_name_id,
                            name_stack,
                            level_remap,
                            next_level_id,
                            level_stack,
                            level_hc,
                            w,
                        )?;
                        tmp_levels.push(nlv);
                    }
                }
                TAG_APP => {
                    remapped.a = expr_remap[e.a as usize];
                    remapped.b = expr_remap[e.b as usize];
                }
                TAG_LAM | TAG_FORALLE => {
                    remapped.a = emit_name_rec(
                        &arena.names,
                        e.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        w,
                    )?;
                    remapped.b = expr_remap[e.b as usize];
                    remapped.c = expr_remap[e.c as usize];
                }
                TAG_LETE => {
                    remapped.a = emit_name_rec(
                        &arena.names,
                        e.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        w,
                    )?;
                    let (t, v, b) = arena.expr_let_triple(&e);
                    aux3 = [
                        expr_remap[t as usize],
                        expr_remap[v as usize],
                        expr_remap[b as usize],
                    ];
                }
                TAG_PROJ => {
                    remapped.a = emit_name_rec(
                        &arena.names,
                        e.a,
                        name_remap,
                        next_name_id,
                        name_stack,
                        w,
                    )?;
                    remapped.c = expr_remap[e.c as usize];
                }
                TAG_NATVAL | TAG_STRVAL => {
                    lits = &arena.lit_bytes[e.a as usize..(e.a + e.b) as usize];
                }
                _ => {}
            }

            let (new_id, is_new) = hc.intern(remapped, &tmp_levels, aux3, lits);
            expr_remap[cur as usize] = new_id;
            if is_new {
                if new_id >= *next_expr_id {
                    *next_expr_id = new_id + 1;
                }
                match remapped.tag {
                    TAG_BVAR => {
                        writeln!(w, "{{\"bvar\":{},\"ie\":{}}}", remapped.a, new_id)?;
                    }
                    TAG_SORT => {
                        writeln!(w, "{{\"ie\":{},\"sort\":{}}}", new_id, remapped.a)?;
                    }
                    TAG_CONST => {
                        write!(w, "{{\"const\":{{\"name\":{},\"us\":[", remapped.a)?;
                        for (i, &lv) in tmp_levels.iter().enumerate() {
                            if i > 0 {
                                w.write_all(b",")?;
                            }
                            write!(w, "{}", lv)?;
                        }
                        writeln!(w, "]}},\"ie\":{}}}", new_id)?;
                    }
                    TAG_APP => {
                        writeln!(
                            w,
                            "{{\"app\":{{\"arg\":{},\"fn\":{}}},\"ie\":{}}}",
                            remapped.b, remapped.a, new_id
                        )?;
                    }
                    TAG_LAM => {
                        let bi = binder_info_str(remapped.flags);
                        writeln!(
                            w,
                            "{{\"ie\":{},\"lam\":{{\"binderInfo\":\"{}\",\"body\":{},\"name\":{},\"type\":{}}}}}",
                            new_id, bi, remapped.c, remapped.a, remapped.b
                        )?;
                    }
                    TAG_FORALLE => {
                        let bi = binder_info_str(remapped.flags);
                        writeln!(
                            w,
                            "{{\"forallE\":{{\"binderInfo\":\"{}\",\"body\":{},\"name\":{},\"type\":{}}},\"ie\":{}}}",
                            bi, remapped.c, remapped.a, remapped.b, new_id
                        )?;
                    }
                    TAG_LETE => {
                        let nondep = remapped.flags != 0;
                        writeln!(
                            w,
                            "{{\"ie\":{},\"letE\":{{\"body\":{},\"name\":{},\"nondep\":{},\"type\":{},\"value\":{}}}}}",
                            new_id, aux3[2], remapped.a, nondep, aux3[0], aux3[1]
                        )?;
                    }
                    TAG_PROJ => {
                        writeln!(
                            w,
                            "{{\"ie\":{},\"proj\":{{\"idx\":{},\"struct\":{},\"typeName\":{}}}}}",
                            new_id, remapped.b, remapped.c, remapped.a
                        )?;
                    }
                    TAG_NATVAL => {
                        write!(w, "{{\"ie\":{},\"natVal\":\"", new_id)?;
                        write_json_escaped(w, lits)?;
                        w.write_all(b"\"}\n")?;
                    }
                    TAG_STRVAL => {
                        write!(w, "{{\"ie\":{},\"strVal\":\"", new_id)?;
                        write_json_escaped(w, lits)?;
                        w.write_all(b"\"}\n")?;
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(expr_remap[eid as usize])
}

// ---------------------------------------------------------------------------
// Challenge Protection Scanner
// ---------------------------------------------------------------------------

pub fn scan_challenge_names(path: &str) -> Result<HashSet<String>, String> {
    let f = File::open(path).map_err(|e| format!("failed to open challenge {}: {}", path, e))?;
    let mut reader = BufReader::with_capacity(2 * 1024 * 1024, f);
    let mut names = NameTable::new();
    let mut name_map = ExtIdMap::new(16384);
    name_map.insert(0, 0);

    let mut protected = HashSet::new();
    let mut line_buf = Vec::with_capacity(2048);
    let mut key_buf = Vec::with_capacity(128);
    let mut val_buf = Vec::with_capacity(256);
    let mut name_scratch = String::new();
    let mut name_stack = Vec::new();

    loop {
        line_buf.clear();
        let n = reader
            .read_until(b'\n', &mut line_buf)
            .map_err(|e| format!("I/O reading challenge {}: {}", path, e))?;
        if n == 0 {
            break;
        }
        let line = trim_ascii(&line_buf);
        if line.is_empty() {
            continue;
        }
        let mut c = JsonCursor::new(line);
        if c.expect(b'{').is_err() {
            continue;
        }
        c.skip_ws();
        if c.peek() == Some(b'}') {
            continue;
        }
        let mut in_id: Option<u64> = None;
        let mut in_str: Option<(u64, Vec<u8>)> = None;
        let mut in_num: Option<(u64, u64)> = None;

        loop {
            c.skip_ws();
            c.parse_string_into(&mut key_buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match key_buf.as_slice() {
                b"in" => in_id = Some(c.parse_u64()?),
                b"str" => {
                    let (pre, b) = parse_in_str(&mut c, &mut val_buf)?;
                    in_str = Some((pre, b.to_vec()));
                }
                b"num" => {
                    let (pre, idx) = parse_in_num(&mut c, &mut val_buf)?;
                    in_num = Some((pre, idx));
                }
                b"axiom" | b"def" | b"thm" | b"opaque" | b"quot" => {
                    collect_obj_name(&mut c, &name_map, &names, &mut val_buf, &mut name_scratch, &mut name_stack, &mut protected)?;
                }
                b"inductive" => {
                    collect_inductive_names(&mut c, &name_map, &names, &mut val_buf, &mut name_scratch, &mut name_stack, &mut protected)?;
                }
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => break,
            }
        }
        if let Some(nid) = in_id {
            let internal = if let Some((pre, bytes)) = in_str {
                let ipre = name_map.get(pre).unwrap_or(0);
                names.push_str(ipre, &bytes)
            } else if let Some((pre, idx)) = in_num {
                let ipre = name_map.get(pre).unwrap_or(0);
                names.push_num(ipre, idx)
            } else {
                0
            };
            name_map.insert(nid, internal);
        }
    }
    Ok(protected)
}

fn collect_obj_name(
    c: &mut JsonCursor,
    name_map: &ExtIdMap,
    names: &NameTable,
    key_buf: &mut Vec<u8>,
    scratch: &mut String,
    stack: &mut Vec<u32>,
    out: &mut HashSet<String>,
) -> Result<(), String> {
    c.expect(b'{')?;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(key_buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            if key_buf.as_slice() == b"name" {
                let nid = c.parse_u64()?;
                if let Some(internal) = name_map.get(nid) {
                    names.full_name_into(internal, scratch, stack);
                    out.insert(scratch.clone());
                }
            } else {
                c.skip_value()?;
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad challenge decl".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok(())
}

fn collect_inductive_names(
    c: &mut JsonCursor,
    name_map: &ExtIdMap,
    names: &NameTable,
    key_buf: &mut Vec<u8>,
    scratch: &mut String,
    stack: &mut Vec<u32>,
    out: &mut HashSet<String>,
) -> Result<(), String> {
    c.expect(b'{')?;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(key_buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match key_buf.as_slice() {
                b"types" | b"ctors" | b"recs" => {
                    c.expect(b'[')?;
                    c.skip_ws();
                    if c.peek() != Some(b']') {
                        loop {
                            c.skip_ws();
                            collect_obj_name(c, name_map, names, key_buf, scratch, stack, out)?;
                            c.skip_ws();
                            match c.peek() {
                                Some(b',') => c.pos += 1,
                                Some(b']') => {
                                    c.pos += 1;
                                    break;
                                }
                                _ => return Err("bad challenge ind array".to_string()),
                            }
                        }
                    } else {
                        c.pos += 1;
                    }
                }
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad challenge ind".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Fast Byte-Slice JSON Cursor & Helpers
// ---------------------------------------------------------------------------

struct JsonCursor<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    #[inline]
    fn new(b: &'a [u8]) -> Self {
        Self { b, pos: 0 }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.b.get(self.pos).copied()
    }

    #[inline]
    fn skip_ws(&mut self) {
        while self.pos < self.b.len() && self.b[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    #[inline]
    fn expect(&mut self, ch: u8) -> Result<(), String> {
        if self.peek() == Some(ch) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at byte {}", ch as char, self.pos))
        }
    }

    #[inline]
    fn parse_u64(&mut self) -> Result<u64, String> {
        let start = self.pos;
        let mut val = 0u64;
        while self.pos < self.b.len() {
            let c = self.b[self.pos];
            if c.is_ascii_digit() {
                val = val
                    .checked_mul(10)
                    .and_then(|v| v.checked_add((c - b'0') as u64))
                    .ok_or("u64 overflow")?;
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!("expected u64 at byte {}", self.pos));
        }
        Ok(val)
    }

    #[inline]
    fn parse_bool(&mut self) -> Result<bool, String> {
        if self.b[self.pos..].starts_with(b"true") {
            self.pos += 4;
            Ok(true)
        } else if self.b[self.pos..].starts_with(b"false") {
            self.pos += 5;
            Ok(false)
        } else {
            Err(format!("expected bool at byte {}", self.pos))
        }
    }

    fn parse_string_into(&mut self, out: &mut Vec<u8>) -> Result<(), String> {
        out.clear();
        self.expect(b'"')?;
        let start = self.pos;
        while self.pos < self.b.len() {
            let ch = self.b[self.pos];
            if ch == b'"' {
                out.extend_from_slice(&self.b[start..self.pos]);
                self.pos += 1;
                return Ok(());
            }
            if ch == b'\\' {
                out.extend_from_slice(&self.b[start..self.pos]);
                return self.parse_string_escaped_tail(out);
            }
            self.pos += 1;
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_string_escaped_tail(&mut self, out: &mut Vec<u8>) -> Result<(), String> {
        while self.pos < self.b.len() {
            let ch = self.b[self.pos];
            if ch == b'"' {
                self.pos += 1;
                return Ok(());
            }
            if ch == b'\\' {
                self.pos += 1;
                if self.pos >= self.b.len() {
                    return Err("unterminated escape".to_string());
                }
                let esc = self.b[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'/' => out.push(b'/'),
                    b'b' => out.push(0x08),
                    b'f' => out.push(0x0C),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'u' => {
                        if self.pos + 4 > self.b.len() {
                            return Err("short unicode escape".to_string());
                        }
                        let hex = std::str::from_utf8(&self.b[self.pos..self.pos + 4])
                            .map_err(|_| "bad utf8 in \\u")?;
                        let code =
                            u16::from_str_radix(hex, 16).map_err(|_| "bad hex in \\u")?;
                        self.pos += 4;
                        if let Some(c) = char::from_u32(code as u32) {
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                        }
                    }
                    _ => return Err("unknown JSON escape".to_string()),
                }
            } else {
                out.push(ch);
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_u64_array_into(&mut self, out: &mut Vec<u64>) -> Result<(), String> {
        out.clear();
        self.expect(b'[')?;
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            out.push(self.parse_u64()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err("bad u64 array".to_string()),
            }
        }
    }

    fn skip_value(&mut self) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                self.pos += 1;
                while self.pos < self.b.len() {
                    let ch = self.b[self.pos];
                    self.pos += 1;
                    if ch == b'\\' {
                        self.pos += 1;
                    } else if ch == b'"' {
                        return Ok(());
                    }
                }
                Err("unterminated string in skip".to_string())
            }
            Some(b'{') => {
                self.pos += 1;
                let mut depth = 1usize;
                let mut in_str = false;
                while self.pos < self.b.len() && depth > 0 {
                    let ch = self.b[self.pos];
                    self.pos += 1;
                    if in_str {
                        if ch == b'\\' {
                            self.pos += 1;
                        } else if ch == b'"' {
                            in_str = false;
                        }
                    } else if ch == b'"' {
                        in_str = true;
                    } else if ch == b'{' {
                        depth += 1;
                    } else if ch == b'}' {
                        depth -= 1;
                    }
                }
                Ok(())
            }
            Some(b'[') => {
                self.pos += 1;
                let mut depth = 1usize;
                let mut in_str = false;
                while self.pos < self.b.len() && depth > 0 {
                    let ch = self.b[self.pos];
                    self.pos += 1;
                    if in_str {
                        if ch == b'\\' {
                            self.pos += 1;
                        } else if ch == b'"' {
                            in_str = false;
                        }
                    } else if ch == b'"' {
                        in_str = true;
                    } else if ch == b'[' {
                        depth += 1;
                    } else if ch == b']' {
                        depth -= 1;
                    }
                }
                Ok(())
            }
            Some(_) => {
                while self.pos < self.b.len() {
                    let ch = self.b[self.pos];
                    if ch == b',' || ch == b'}' || ch == b']' || ch.is_ascii_whitespace() {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(())
            }
            None => Err("unexpected EOF in skip_value".to_string()),
        }
    }
}

fn parse_in_str<'a>(c: &mut JsonCursor, buf: &'a mut Vec<u8>) -> Result<(u64, &'a [u8]), String> {
    c.expect(b'{')?;
    let mut pre = 0u64;
    let mut str_bytes = Vec::new();
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"pre" => pre = c.parse_u64()?,
                b"str" => {
                    c.parse_string_into(buf)?;
                    str_bytes.extend_from_slice(buf);
                }
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad str object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    buf.clear();
    buf.extend_from_slice(&str_bytes);
    Ok((pre, buf.as_slice()))
}

fn parse_in_num(c: &mut JsonCursor, buf: &mut Vec<u8>) -> Result<(u64, u64), String> {
    c.expect(b'{')?;
    let mut pre = 0u64;
    let mut i = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"pre" => pre = c.parse_u64()?,
                b"i" => i = c.parse_u64()?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad num object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((pre, i))
}

fn parse_u64_pair(c: &mut JsonCursor) -> Result<(u64, u64), String> {
    c.expect(b'[')?;
    c.skip_ws();
    let a = c.parse_u64()?;
    c.skip_ws();
    c.expect(b',')?;
    c.skip_ws();
    let b = c.parse_u64()?;
    c.skip_ws();
    c.expect(b']')?;
    Ok((a, b))
}

fn parse_const_obj<'a>(
    c: &mut JsonCursor,
    buf: &mut Vec<u8>,
    us_buf: &'a mut Vec<u64>,
) -> Result<(u64, &'a [u64]), String> {
    c.expect(b'{')?;
    let mut name = 0u64;
    us_buf.clear();
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"name" => name = c.parse_u64()?,
                b"us" => c.parse_u64_array_into(us_buf)?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad const object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((name, us_buf.as_slice()))
}

fn parse_app_obj(c: &mut JsonCursor, buf: &mut Vec<u8>) -> Result<(u64, u64), String> {
    c.expect(b'{')?;
    let mut f = 0u64;
    let mut a = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"fn" => f = c.parse_u64()?,
                b"arg" => a = c.parse_u64()?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad app object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((f, a))
}

fn parse_binder_obj(c: &mut JsonCursor, buf: &mut Vec<u8>) -> Result<(u8, u64, u64, u64), String> {
    c.expect(b'{')?;
    let mut bi = BI_DEFAULT;
    let mut name = 0u64;
    let mut ty = 0u64;
    let mut body = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"binderInfo" => {
                    c.parse_string_into(buf)?;
                    bi = match buf.as_slice() {
                        b"implicit" => BI_IMPLICIT,
                        b"strictImplicit" => BI_STRICT_IMPLICIT,
                        b"instImplicit" => BI_INST_IMPLICIT,
                        _ => BI_DEFAULT,
                    };
                }
                b"name" => name = c.parse_u64()?,
                b"type" => ty = c.parse_u64()?,
                b"body" => body = c.parse_u64()?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad binder object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((bi, name, ty, body))
}

fn parse_let_obj(
    c: &mut JsonCursor,
    buf: &mut Vec<u8>,
) -> Result<(bool, u64, u64, u64, u64), String> {
    c.expect(b'{')?;
    let mut nondep = false;
    let mut name = 0u64;
    let mut ty = 0u64;
    let mut val = 0u64;
    let mut body = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"nondep" => nondep = c.parse_bool()?,
                b"name" => name = c.parse_u64()?,
                b"type" => ty = c.parse_u64()?,
                b"value" => val = c.parse_u64()?,
                b"body" => body = c.parse_u64()?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad letE object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((nondep, name, ty, val, body))
}

fn parse_proj_obj(c: &mut JsonCursor, buf: &mut Vec<u8>) -> Result<(u64, u64, u64), String> {
    c.expect(b'{')?;
    let mut tname = 0u64;
    let mut idx = 0u64;
    let mut st = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            match buf.as_slice() {
                b"typeName" => tname = c.parse_u64()?,
                b"idx" => idx = c.parse_u64()?,
                b"struct" => st = c.parse_u64()?,
                _ => c.skip_value()?,
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad proj object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok((tname, idx, st))
}

fn parse_mdata_obj(c: &mut JsonCursor, buf: &mut Vec<u8>) -> Result<u64, String> {
    c.expect(b'{')?;
    let mut inner = 0u64;
    c.skip_ws();
    if c.peek() != Some(b'}') {
        loop {
            c.skip_ws();
            c.parse_string_into(buf)?;
            c.skip_ws();
            c.expect(b':')?;
            c.skip_ws();
            if buf.as_slice() == b"expr" {
                inner = c.parse_u64()?;
            } else {
                c.skip_value()?;
            }
            c.skip_ws();
            match c.peek() {
                Some(b',') => c.pos += 1,
                Some(b'}') => {
                    c.pos += 1;
                    break;
                }
                _ => return Err("bad mdata object".to_string()),
            }
        }
    } else {
        c.pos += 1;
    }
    Ok(inner)
}

#[inline]
fn trim_ascii(mut s: &[u8]) -> &[u8] {
    while let Some(&b) = s.first() {
        if b.is_ascii_whitespace() {
            s = &s[1..];
        } else {
            break;
        }
    }
    while let Some(&b) = s.last() {
        if b.is_ascii_whitespace() {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

#[inline]
fn hash_bytes(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h = hash_combine(h, b as u64);
    }
    h
}

#[inline]
fn binder_info_str(bi: u8) -> &'static str {
    match bi {
        BI_IMPLICIT => "implicit",
        BI_STRICT_IMPLICIT => "strictImplicit",
        BI_INST_IMPLICIT => "instImplicit",
        _ => "default",
    }
}

fn write_u32<W: Write>(w: &mut W, mut v: u32, buf: &mut Vec<u8>) -> io::Result<()> {
    if v == 0 {
        return w.write_all(b"0");
    }
    buf.clear();
    while v > 0 {
        buf.push(b'0' + (v % 10) as u8);
        v /= 10;
    }
    buf.reverse();
    w.write_all(buf)
}

fn write_json_escaped<W: Write>(w: &mut W, bytes: &[u8]) -> io::Result<()> {
    let mut last = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            0x08 => Some(b"\\b"),
            0x0C => Some(b"\\f"),
            0..=0x1F => {
                if i > last {
                    w.write_all(&bytes[last..i])?;
                }
                write!(w, "\\u{:04x}", b)?;
                last = i + 1;
                None
            }
            _ => None,
        };
        if let Some(e) = esc {
            if i > last {
                w.write_all(&bytes[last..i])?;
            }
            w.write_all(e)?;
            last = i + 1;
        }
    }
    if last < bytes.len() {
        w.write_all(&bytes[last..])?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// CLI Entrypoint: `sbir-spine collapse-big`
// ---------------------------------------------------------------------------

fn is_kernel_pinned_name(name: &str) -> bool {
    matches!(
        name,
        "Nat" | "Char" | "String" | "if_pos" | "if_neg" | "decide_eq_false" | "ne_true_of_eq_false"
    ) || name.starts_with("Nat.")
        || name.starts_with("Char.")
        || name.starts_with("String.")
        || name.starts_with("WellFounded.")
        || name.starts_with("Decidable.")
        || name.starts_with("And.")
        || name.starts_with("Or.")
        || name.starts_with("Bool.")
        || name.starts_with("_private.Init.")
}

#[derive(Clone, Debug, Default)]
pub struct BigInlineSchedule {
    pub inline_names: HashSet<String>,
    pub inline_ids: HashSet<u32>,
    pub max_multi_uses: Option<u32>,
    pub max_multi_size: Option<usize>,
}

impl BigInlineSchedule {
    pub fn from_json_str(src: &str) -> Result<Self, String> {
        let j = crate::ir::parse_json(src)?;
        let mut sched = Self::default();
        if let Some(arr) = j.as_arr() {
            for item in arr {
                if let Some(s) = item.as_str() {
                    sched.inline_names.insert(s.to_string());
                } else if let Some(id) = item.as_u64() {
                    sched.inline_ids.insert(id as u32);
                }
            }
            return Ok(sched);
        }
        for key in ["inline_decls", "inline_names"] {
            if let Some(arr) = j.get(key).and_then(|v| v.as_arr()) {
                for item in arr {
                    if let Some(s) = item.as_str() {
                        sched.inline_names.insert(s.to_string());
                    } else if let Some(id) = item.as_u64() {
                        sched.inline_ids.insert(id as u32);
                    }
                }
            }
        }
        if let Some(arr) = j.get("inline_ids").and_then(|v| v.as_arr()) {
            for item in arr {
                if let Some(id) = item.as_u64() {
                    sched.inline_ids.insert(id as u32);
                }
            }
        }
        if let Some(mu) = j
            .get("max_multi_uses")
            .or_else(|| j.get("max_uses"))
            .and_then(|v| v.as_u64())
        {
            sched.max_multi_uses = Some(mu as u32);
        }
        if let Some(ms) = j
            .get("max_multi_size")
            .or_else(|| j.get("max_nodes"))
            .and_then(|v| v.as_u64())
        {
            sched.max_multi_size = Some(ms as usize);
        }
        Ok(sched)
    }
}

pub fn run_collapse_big_cli(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!(
            "Usage:\n  sbir-spine collapse-big <input.ndjson|-> [--roots r1,r2] [--all-roots] [--challenge challenge.ndjson] [--inline-rounds N] [--max-multi-uses N] [--max-multi-size M] [--schedule-json sched.json] [--out-ndjson out.ndjson|-] [--report report.json] [--out-plan plan.json]"
        );
        return 2;
    }

    let input_path = &args[0];
    let mut root_names: Vec<String> = Vec::new();
    let mut challenge_path: Option<String> = None;
    let mut inline_rounds: usize = 4;
    let mut max_multi_uses: Option<u32> = None;
    let mut max_multi_size: Option<usize> = None;
    let mut schedule_path: Option<String> = None;
    let mut skip_pass2 = false;
    let mut skip_pass3 = false;
    let mut all_roots = false;
    let mut out_ndjson: Option<String> = None;
    let mut out_report: Option<String> = None;
    let mut out_plan: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--roots" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --roots");
                    return 2;
                }
                for r in args[i].split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    root_names.push(r.to_string());
                }
            }
            "--challenge" => {
                i += 1;
                challenge_path = args.get(i).cloned();
            }
            "--inline-rounds" => {
                i += 1;
                inline_rounds = args
                    .get(i)
                    .and_then(|s| s.parse::<usize>().ok())
                    .unwrap_or(4);
            }
            "--max-multi-uses" => {
                i += 1;
                max_multi_uses = args.get(i).and_then(|s| s.parse::<u32>().ok());
            }
            "--max-multi-size" => {
                i += 1;
                max_multi_size = args.get(i).and_then(|s| s.parse::<usize>().ok());
            }
            "--schedule-json" => {
                i += 1;
                schedule_path = args.get(i).cloned();
            }
            "--no-pass2" => {
                skip_pass2 = true;
            }
            "--no-pass3" => {
                skip_pass3 = true;
            }
            "--all-roots" => {
                all_roots = true;
            }
            "--out-ndjson" => {
                i += 1;
                out_ndjson = args.get(i).cloned();
            }
            "--report" => {
                i += 1;
                out_report = args.get(i).cloned();
            }
            "--out-plan" => {
                i += 1;
                out_plan = args.get(i).cloned();
            }
            other => {
                eprintln!("unknown flag for collapse-big: {}", other);
                return 2;
            }
        }
        i += 1;
    }

    let schedule = if let Some(ref sp) = schedule_path {
        let src = match std::fs::read_to_string(sp) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("failed to read schedule {}: {}", sp, e);
                return 1;
            }
        };
        match BigInlineSchedule::from_json_str(&src) {
            Ok(s) => Some(s),
            Err(e) => {
                eprintln!("failed to parse schedule {}: {}", sp, e);
                return 1;
            }
        }
    } else {
        None
    };

    let eff_max_multi_uses = max_multi_uses
        .or_else(|| schedule.as_ref().and_then(|s| s.max_multi_uses))
        .unwrap_or(6);
    let eff_max_multi_size = max_multi_size
        .or_else(|| schedule.as_ref().and_then(|s| s.max_multi_size))
        .unwrap_or(96);

    let t0 = Instant::now();

    let protected_names = if let Some(ref cp) = challenge_path {
        match scan_challenge_names(cp) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("challenge scan error: {}", e);
                return 1;
            }
        }
    } else {
        HashSet::new()
    };

    let mut arena = if input_path == "-" {
        let stdin = io::stdin();
        let reader = BufReader::with_capacity(4 * 1024 * 1024, stdin.lock());
        match CompactArena::from_ndjson_reader(reader) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("NDJSON ingest error (stdin): {}", e);
                return 1;
            }
        }
    } else {
        let f = match File::open(input_path) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("failed to open {}: {}", input_path, e);
                return 1;
            }
        };
        let reader = BufReader::with_capacity(4 * 1024 * 1024, f);
        match CompactArena::from_ndjson_reader(reader) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("NDJSON ingest error ({}): {}", input_path, e);
                return 1;
            }
        }
    };

    let initial_decls = arena.decls.len();
    let initial_thms = arena
        .decls
        .iter()
        .filter(|d| d.kind == BigDeclKind::Thm)
        .count();
    let initial_defs = arena
        .decls
        .iter()
        .filter(|d| d.kind == BigDeclKind::Def)
        .count();
    let initial_names = arena.names.entries.len().saturating_sub(1);
    let initial_levels = arena.levels.len().saturating_sub(1);
    let initial_exprs = arena.exprs.len();

    // Mark protected decls from --challenge and kernel-pinned Init namespaces, and resolve roots
    let mut name_lookup: HashMap<String, u32> = HashMap::new();
    let mut extra_inline_ids: HashSet<u32> = schedule
        .as_ref()
        .map(|sc| sc.inline_ids.clone())
        .unwrap_or_default();
    {
        let mut s = String::new();
        let mut st = Vec::new();
        for d in &mut arena.decls {
            arena.names.full_name_into(d.name_idx, &mut s, &mut st);
            if protected_names.contains(&s)
                || is_kernel_pinned_name(&s)
                || root_names.iter().any(|r| r == &s)
            {
                d.protected = true;
            }
            if d.protected {
                name_lookup.insert(s.clone(), d.id);
            }
            if let Some(ref sc) = schedule {
                if sc.inline_names.contains(&s) {
                    extra_inline_ids.insert(d.id);
                }
            }
        }
    }
    let extra_inline_opt = if extra_inline_ids.is_empty() {
        None
    } else {
        Some(&extra_inline_ids)
    };

    let mut roots: Vec<u32> = Vec::new();
    for r in &root_names {
        match name_lookup.get(r) {
            Some(&did) => roots.push(did),
            None => {
                eprintln!("root declaration '{}' not found", r);
                return 1;
            }
        }
    }
    for d in &arena.decls {
        if d.protected {
            roots.push(d.id);
        }
    }
    if all_roots {
        // Full-spine mode: every declaration is a reachability root (no tree-shake).
        // Protected flags are untouched, so dedup/inlining can still rewrite call
        // sites; merged/inlined non-protected helpers stay emitted as roots.
        roots = arena.decls.iter().map(|d| d.id).collect();
    }
    if roots.is_empty() {
        roots = arena.decls.iter().map(|d| d.id).collect();
    }

    eprintln!(
        "[collapse-big] ingest done in {:.2}s: decls={} (thms={}, defs={}) names={} levels={} exprs={}",
        t0.elapsed().as_secs_f64(),
        initial_decls,
        initial_thms,
        initial_defs,
        initial_names,
        initial_levels,
        initial_exprs
    );

    // v3 Pass 5 measurement: global vs per-declaration DAG size before passes.
    let initial_live_dag_nodes = arena.live_dag_nodes();
    let initial_sum_decl_dag_nodes = arena.sum_decl_dag_nodes();
    eprintln!(
        "[collapse-big] initial live DAG nodes={} sum-of-decl-DAG nodes={} (cross-decl sharing={})",
        initial_live_dag_nodes,
        initial_sum_decl_dag_nodes,
        initial_sum_decl_dag_nodes.saturating_sub(initial_live_dag_nodes as u64)
    );

    // Pass 1: Reachability
    let pass1_dead = arena.pass1_reachability(&roots);
    eprintln!(
        "[collapse-big] pass1 done at {:.2}s: dead_decls={}",
        t0.elapsed().as_secs_f64(),
        pass1_dead
    );

    // Pass 2: Alpha-canonical theorem & non-protected def dedup
    let (pass2_merged_thms, pass2_merged_defs, dup_groups) = if skip_pass2 {
        (0, 0, Vec::new())
    } else {
        arena.pass2_canonical_dedup_v2(&roots, true)
    };
    eprintln!(
        "[collapse-big] pass2 done at {:.2}s: merged_thms={} merged_defs={} dup_groups={}",
        t0.elapsed().as_secs_f64(),
        pass2_merged_thms,
        pass2_merged_defs,
        dup_groups.len()
    );

    // Pass 2B (v3): hypothesis-permutation quotienting
    let pass2_perm_merged = if skip_pass2 {
        0
    } else {
        arena.pass2_perm_dedup(&roots)
    };
    eprintln!(
        "[collapse-big] pass2B done at {:.2}s: perm_merged_thms={}",
        t0.elapsed().as_secs_f64(),
        pass2_perm_merged
    );

    // Pass 3: Sound kernel-term normalization (no eta)
    let pass3_rewrites = if skip_pass3 {
        0
    } else {
        arena.pass3_normalize()
    };
    eprintln!(
        "[collapse-big] pass3 done at {:.2}s: rewrites={}",
        t0.elapsed().as_secs_f64(),
        pass3_rewrites
    );

    // Pass 4: Multi-round fixed-point bounded multi-use mono/poly theorem inlining
    let pass4_inlined = arena.pass4_inline_v2(
        inline_rounds,
        &roots,
        eff_max_multi_uses,
        eff_max_multi_size,
        extra_inline_opt,
    );
    eprintln!(
        "[collapse-big] pass4 done at {:.2}s: inlined_thms={}",
        t0.elapsed().as_secs_f64(),
        pass4_inlined
    );

    // Post-inline second cleanup cycle: Pass 3b + Pass 2b + Pass 4b
    let pass3b_rewrites = if skip_pass3 {
        0
    } else {
        arena.pass3_normalize()
    };
    let (pass2b_merged_thms, pass2b_merged_defs, _dup_groups_b) = if skip_pass2 {
        (0, 0, Vec::new())
    } else {
        arena.pass2_canonical_dedup_v2(&roots, true)
    };
    let pass2b_perm_merged = if skip_pass2 {
        0
    } else {
        arena.pass2_perm_dedup(&roots)
    };
    let pass4b_inlined = if inline_rounds > 0 {
        arena.pass4_inline_v2(
            2,
            &roots,
            eff_max_multi_uses,
            eff_max_multi_size,
            extra_inline_opt,
        )
    } else {
        0
    };
    // Fixed-point tail (v3): normalize once more after the last inlining wave.
    let pass3c_rewrites = if skip_pass3 {
        0
    } else {
        arena.pass3_normalize()
    };
    eprintln!(
        "[collapse-big] post-inline cleanup done at {:.2}s: pass3b_rewrites={} pass2b_thms={} pass2b_defs={} pass2b_perm={} pass4b_inlined={} pass3c_rewrites={}",
        t0.elapsed().as_secs_f64(),
        pass3b_rewrites,
        pass2b_merged_thms,
        pass2b_merged_defs,
        pass2b_perm_merged,
        pass4b_inlined,
        pass3c_rewrites
    );

    let pass2_merged = pass2_merged_thms + pass2b_merged_thms;
    let total_merged_defs = pass2_merged_defs + pass2b_merged_defs;
    let total_pass3_rewrites = pass3_rewrites + pass3b_rewrites + pass3c_rewrites;
    let final_live_dag_nodes = arena.live_dag_nodes();
    let total_pass4_inlined = pass4_inlined + pass4b_inlined;

    // Pass 5: Hash-cons & emit NDJSON
    let (final_decls, final_names, final_levels, final_exprs) = if let Some(ref out_path) = out_ndjson {
        if out_path == "-" {
            let stdout = io::stdout();
            let writer = BufWriter::with_capacity(4 * 1024 * 1024, stdout.lock());
            match arena.pass5_emit_ndjson(writer) {
                Ok(counts) => counts,
                Err(e) => {
                    eprintln!("NDJSON emit error (stdout): {}", e);
                    return 1;
                }
            }
        } else {
            let f = match File::create(out_path) {
                Ok(f) => f,
                Err(e) => {
                    eprintln!("failed to create {}: {}", out_path, e);
                    return 1;
                }
            };
            let writer = BufWriter::with_capacity(4 * 1024 * 1024, f);
            match arena.pass5_emit_ndjson(writer) {
                Ok(counts) => counts,
                Err(e) => {
                    eprintln!("NDJSON emit error ({}): {}", out_path, e);
                    return 1;
                }
            }
        }
    } else {
        match arena.pass5_emit_ndjson(io::sink()) {
            Ok(counts) => counts,
            Err(e) => {
                eprintln!("NDJSON pass5 error: {}", e);
                return 1;
            }
        }
    };

    let final_thms = arena
        .decls
        .iter()
        .filter(|d| d.alive && d.kind == BigDeclKind::Thm)
        .count();
    let final_defs = arena
        .decls
        .iter()
        .filter(|d| d.alive && d.kind == BigDeclKind::Def)
        .count();
    let mut axioms: Vec<String> = arena
        .decls
        .iter()
        .filter(|d| d.alive && d.kind == BigDeclKind::Axiom)
        .map(|d| arena.names.full_name(d.name_idx))
        .collect();
    axioms.sort();

    let elapsed_sec = t0.elapsed().as_secs_f64();

    let axioms_json: Vec<String> = axioms
        .iter()
        .map(|a| format!("\"{}\"", a.replace('\\', "\\\\").replace('"', "\\\"")))
        .collect();

    let report_json = format!(
        "{{\n  \"initial_decls\": {},\n  \"initial_thms\": {},\n  \"initial_defs\": {},\n  \"initial_names\": {},\n  \"initial_levels\": {},\n  \"initial_exprs\": {},\n  \"pass1_dead_decls\": {},\n  \"pass2_merged_thms\": {},\n  \"pass2_merged_defs\": {},\n  \"pass3_rewrites\": {},\n  \"pass3b_rewrites\": {},\n  \"pass2b_merged_thms\": {},\n  \"pass2b_merged_defs\": {},\n  \"pass4_inlined_thms\": {},\n  \"pass4b_inlined_thms\": {},\n  \"pass2_perm_merged_thms\": {},\n  \"pass2b_perm_merged_thms\": {},\n  \"pass3c_rewrites\": {},\n  \"v3_eq_rec_refl\": {},\n  \"v3_congr_arg_refl\": {},\n  \"v3_function_comp\": {},\n  \"v3_prod_const_proj\": {},\n  \"v3_proj_ctor\": {},\n  \"v3_symm_refl\": {},\n  \"initial_live_dag_nodes\": {},\n  \"initial_sum_decl_dag_nodes\": {},\n  \"final_live_dag_nodes\": {},\n  \"final_decls\": {},\n  \"final_thms\": {},\n  \"final_defs\": {},\n  \"final_names\": {},\n  \"final_levels\": {},\n  \"final_exprs\": {},\n  \"axioms\": [{}],\n  \"elapsed_sec\": {:.4}\n}}\n",
        initial_decls,
        initial_thms,
        initial_defs,
        initial_names,
        initial_levels,
        initial_exprs,
        pass1_dead,
        pass2_merged,
        total_merged_defs,
        total_pass3_rewrites,
        pass3b_rewrites,
        pass2b_merged_thms,
        pass2b_merged_defs,
        total_pass4_inlined,
        pass4b_inlined,
        pass2_perm_merged,
        pass2b_perm_merged,
        pass3c_rewrites,
        arena.stat_eq_rec_refl,
        arena.stat_congr_arg_refl,
        arena.stat_function_comp,
        arena.stat_prod_const_proj,
        arena.stat_proj_ctor,
        arena.stat_symm_refl,
        initial_live_dag_nodes,
        initial_sum_decl_dag_nodes,
        final_live_dag_nodes,
        final_decls,
        final_thms,
        final_defs,
        final_names,
        final_levels,
        final_exprs,
        axioms_json.join(", "),
        elapsed_sec
    );

    if let Some(ref rp) = out_report {
        if let Err(e) = std::fs::write(rp, &report_json) {
            eprintln!("failed to write report {}: {}", rp, e);
            return 1;
        }
    } else if out_ndjson.as_deref() != Some("-") {
        print!("{}", report_json);
    } else {
        eprint!("{}", report_json);
    }

    if let Some(ref pp) = out_plan {
        let mut plan_items = Vec::new();
        for (nm, cnt) in dup_groups.iter().take(50) {
            plan_items.push(format!(
                "    {{\"canon\": \"{}\", \"merged_count\": {}}}",
                nm.replace('\\', "\\\\").replace('"', "\\\""),
                cnt
            ));
        }
        let plan_json = format!(
            "{{\n  \"pass2_duplicate_groups\": {},\n  \"pass2_merged_total\": {},\n  \"top_duplicate_groups\": [\n{}\n  ]\n}}\n",
            dup_groups.len(),
            pass2_merged,
            plan_items.join(",\n")
        );
        if let Err(e) = std::fs::write(pp, plan_json) {
            eprintln!("failed to write plan {}: {}", pp, e);
            return 1;
        }
    }

    0
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compact_expr_size_16() {
        assert_eq!(std::mem::size_of::<CompactExpr>(), 16);
        assert_eq!(std::mem::size_of::<CompactLevel>(), 12);
    }

    #[test]
    fn test_ndjson_roundtrip_and_passes() {
        let sample = concat!(
            "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"abc\",\"version\":\"4.33.1\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Prop\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"ax1\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"thm1\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"thm2\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"dead_thm\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"root_thm\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":0,\"type\":0}}\n",
            "{\"ie\":5,\"app\":{\"arg\":1,\"fn\":4}}\n",
            "{\"ie\":6,\"app\":{\"arg\":3,\"fn\":2}}\n",
            "{\"ie\":7,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":0,\"type\":0}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":0,\"value\":1}}\n",
            "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":0,\"value\":5}}\n",
            "{\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":0,\"value\":1}}\n",
            "{\"thm\":{\"all\":[6],\"levelParams\":[],\"name\":6,\"type\":7,\"value\":6}}\n",
        );

        let mut arena = CompactArena::from_ndjson_reader(sample.as_bytes()).expect("parse");
        assert_eq!(arena.decls.len(), 5);

        let root_id = arena
            .decls
            .iter()
            .find(|d| arena.names.full_name(d.name_idx) == "root_thm")
            .unwrap()
            .id;

        let dead = arena.pass1_reachability(&[root_id]);
        assert!(dead >= 1, "dead_thm should be shaken");

        let (merged, _) = arena.pass2_canonical_dedup(&[root_id]);
        assert_eq!(merged, 1, "thm2 should merge into thm1");

        let _rewrites = arena.pass3_normalize();
        let _inlined = arena.pass4_inline(4, &[root_id]);

        let mut out = Vec::new();
        let (fdecls, fnames, _flevels, _fexprs) = arena.pass5_emit_ndjson(&mut out).expect("emit");
        assert!(fdecls >= 2);
        assert!(fnames >= 2);

        // Round-trip re-parse emitted NDJSON!
        let re = CompactArena::from_ndjson_reader(out.as_slice()).unwrap_or_else(|e| {
            panic!("re-parse emitted NDJSON: {}:\n{}", e, String::from_utf8_lossy(&out));
        });
        assert_eq!(re.decls.len(), fdecls);
    }

    #[test]
    fn test_pass3_subst_bvar_and_eq_rewrites() {
        let sample = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"refl\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"symm\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"id\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":2,\"app\":{\"arg\":0,\"fn\":1}}\n",
            "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":4,\"app\":{\"arg\":3,\"fn\":2}}\n",
            "{\"ie\":5,\"mdata\":{\"data\":[],\"expr\":4}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"type\":0}}\n",
            "{\"thm\":{\"all\":[6],\"levelParams\":[],\"name\":6,\"type\":0,\"value\":5}}\n",
        );

        let mut arena = CompactArena::from_ndjson_reader(sample.as_bytes()).expect("parse");
        let rewrites = arena.pass3_normalize();
        assert!(rewrites >= 2, "expected mdata + id rewrite");
        let t_decl = arena
            .decls
            .iter()
            .find(|d| arena.names.full_name(d.name_idx) == "t")
            .unwrap();
        // Should simplify all the way down to `Const("p", [])`
        let v = arena.exprs[t_decl.val as usize];
        assert_eq!(v.tag, TAG_CONST);
        assert_eq!(arena.names.full_name(v.a), "p");
    }

    #[test]
    fn test_v2_def_dedup_and_poly_multi_inline() {
        let sample = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"v\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"d1\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"d2\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"d_prot\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"poly_t\"}}\n",
            "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"use1\"}}\n",
            "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"use2\"}}\n",
            "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"root\"}}\n",
            "{\"il\":1,\"param\":2}\n",
            "{\"il\":2,\"param\":3}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"ie\":2,\"sort\":2}\n",
            "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":4,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":5,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":6,\"const\":{\"name\":6,\"us\":[]}}\n",
            "{\"ie\":7,\"const\":{\"name\":7,\"us\":[1]}}\n",
            "{\"ie\":8,\"const\":{\"name\":8,\"us\":[]}}\n",
            "{\"ie\":9,\"const\":{\"name\":9,\"us\":[]}}\n",
            "{\"ie\":10,\"app\":{\"arg\":4,\"fn\":5}}\n",
            "{\"ie\":11,\"app\":{\"arg\":6,\"fn\":10}}\n",
            "{\"ie\":12,\"app\":{\"arg\":8,\"fn\":9}}\n",
            "{\"ie\":13,\"app\":{\"arg\":11,\"fn\":12}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"def\":{\"all\":[4],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":0,\"value\":3}}\n",
            "{\"def\":{\"all\":[5],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":5,\"safety\":\"safe\",\"type\":0,\"value\":3}}\n",
            "{\"def\":{\"all\":[6],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":6,\"safety\":\"safe\",\"type\":0,\"value\":3}}\n",
            "{\"thm\":{\"all\":[7],\"levelParams\":[2],\"name\":7,\"type\":1,\"value\":3}}\n",
            "{\"thm\":{\"all\":[8],\"levelParams\":[],\"name\":8,\"type\":0,\"value\":7}}\n",
            "{\"thm\":{\"all\":[9],\"levelParams\":[],\"name\":9,\"type\":0,\"value\":7}}\n",
            "{\"thm\":{\"all\":[10],\"levelParams\":[],\"name\":10,\"type\":2,\"value\":13}}\n",
        );

        let mut arena = CompactArena::from_ndjson_reader(sample.as_bytes()).expect("parse");
        // Mark d_prot as protected
        for d in &mut arena.decls {
            if arena.names.full_name(d.name_idx) == "d_prot" {
                d.protected = true;
            }
        }
        let root_id = arena
            .decls
            .iter()
            .find(|d| arena.names.full_name(d.name_idx) == "root")
            .unwrap()
            .id;
        let prot_id = arena
            .decls
            .iter()
            .find(|d| arena.names.full_name(d.name_idx) == "d_prot")
            .unwrap()
            .id;
        let roots = vec![root_id, prot_id];

        let (m_thms, m_defs, _) = arena.pass2_canonical_dedup_v2(&roots, true);
        assert_eq!(m_thms, 1, "use2 should merge into use1");
        assert_eq!(m_defs, 1, "d2 should merge into d1, but d_prot must NOT merge");

        let d_prot = arena
            .decls
            .iter()
            .find(|d| arena.names.full_name(d.name_idx) == "d_prot")
            .unwrap();
        assert!(d_prot.alive, "protected def must stay alive");

        // Now test polymorphic multi-use inlining on poly_t
        let inlined = arena.pass4_inline_v2(4, &roots, 6, 96, None);
        assert!(inlined >= 1, "poly_t / use1 should inline");
    }

    #[test]
    fn test_big_inline_schedule_parse() {
        let js = r#"{"inline_decls": ["Foo.bar", "Baz.qux"], "inline_ids": [42, 99], "max_multi_uses": 8, "max_multi_size": 128}"#;
        let sched = BigInlineSchedule::from_json_str(js).expect("parse sched");
        assert!(sched.inline_names.contains("Foo.bar"));
        assert!(sched.inline_names.contains("Baz.qux"));
        assert!(sched.inline_ids.contains(&42));
        assert!(sched.inline_ids.contains(&99));
        assert_eq!(sched.max_multi_uses, Some(8));
        assert_eq!(sched.max_multi_size, Some(128));
    }

    #[test]
    fn test_expr_dag_size_bounded_and_two_phase_pass4() {
        // Build a small NDJSON where:
        // - `multi` (thm, u=2) is used by `chain2` and `other`
        // - `chain2` (thm, u=1) is used by `chain1`
        // - `chain1` (thm, u=1) is used by `root`
        // - `root` (protected) uses `chain1` and `other`
        // - `other` (thm, u=1 -> or protected) uses `multi`
        // Wait: make `other` protected or used by `root`? If `other` is protected, `root` uses `chain1`, `other` uses `multi`.
        // Also build a multi-node expr for `multi` (App chain of depth 5) to test `expr_dag_size_bounded` early-exit.
        let sample = concat!(
            "{\"meta\":{\"format\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"ax\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"f\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"multi\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"chain2\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"chain1\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"other\"}}\n",
            "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"root\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":4,\"app\":{\"fn\":3,\"arg\":2}}\n",
            "{\"ie\":5,\"app\":{\"fn\":3,\"arg\":4}}\n",
            "{\"ie\":6,\"app\":{\"fn\":3,\"arg\":5}}\n",
            "{\"ie\":7,\"app\":{\"fn\":3,\"arg\":6}}\n",
            "{\"ie\":8,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":9,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":10,\"const\":{\"name\":6,\"us\":[]}}\n",
            "{\"ie\":11,\"app\":{\"fn\":3,\"arg\":8}}\n",
            "{\"ie\":12,\"app\":{\"fn\":3,\"arg\":9}}\n",
            "{\"ie\":13,\"app\":{\"fn\":3,\"arg\":10}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":1}}\n",
            "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":1,\"value\":7}}\n",
            "{\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":1,\"value\":11}}\n",
            "{\"thm\":{\"all\":[6],\"levelParams\":[],\"name\":6,\"type\":1,\"value\":12}}\n",
            "{\"thm\":{\"all\":[7],\"levelParams\":[],\"name\":7,\"type\":1,\"value\":11}}\n",
            "{\"thm\":{\"all\":[8],\"levelParams\":[],\"name\":8,\"type\":1,\"value\":13}}\n",
        );

        let mut arena = CompactArena::from_ndjson_reader(sample.as_bytes()).expect("parse");

        // 1. Test expr_dag_size_bounded early exit on expr 7: f(f(f(f(ax)))) has 6 distinct DAG nodes
        let mut visited = BitSet::new(arena.exprs.len());
        let mut stack = Vec::new();
        assert_eq!(arena.expr_dag_size_bounded(7, &mut visited, &mut stack, 100), 6);
        assert_eq!(arena.expr_dag_size_bounded(7, &mut visited, &mut stack, 3), 4);
        assert_eq!(arena.expr_dag_size_bounded(7, &mut visited, &mut stack, 0), 1);

        // 2. Test two-phase pass4_inline_v2:
        // Pass `other` and `root` as roots so `chain1`, `chain2` (u=1) drain in Phase 4A,
        // and `multi` (u=2, dag_size=6 <= 96) inlines in Phase 4B.
        let other_id = arena.decls.iter().find(|d| arena.names.full_name(d.name_idx) == "other").unwrap().id;
        let root_id = arena.decls.iter().find(|d| arena.names.full_name(d.name_idx) == "root").unwrap().id;
        let roots = vec![other_id, root_id];

        let inlined = arena.pass4_inline_v2(4, &roots, 6, 96, None);
        assert_eq!(inlined, 3, "chain2, chain1 (Phase 4A) + multi (Phase 4B) should all inline");

        for nm in ["chain1", "chain2", "multi"] {
            let d = arena.decls.iter().find(|d| arena.names.full_name(d.name_idx) == nm).unwrap();
            assert!(!d.alive, "{} should be dead after Phase 4A+4B", nm);
        }
        for nm in ["other", "root"] {
            let d = arena.decls.iter().find(|d| arena.names.full_name(d.name_idx) == nm).unwrap();
            assert!(d.alive, "{} should remain alive", nm);
        }
    }

    #[test]
    fn test_level_hashcons_and_alpha_eq_memo_and_pass4_non_thm_exclusion() {
        // 1. LevelHashCons deduplicates identical universe levels in pass5_emit_ndjson
        let sample = concat!(
            "{\"meta\":{\"exporter\":\"lean4export\",\"version\":\"3.1.0\"}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"il\":1,\"param\":1}\n",
            "{\"il\":2,\"param\":1}\n",
            "{\"il\":3,\"succ\":1}\n",
            "{\"il\":4,\"succ\":2}\n",
            "{\"ie\":0,\"sort\":3}\n",
            "{\"ie\":1,\"sort\":4}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[1],\"name\":2,\"type\":0}}\n",
        );
        let lvl_arena = CompactArena::from_ndjson_reader(sample.as_bytes()).expect("parse");
        let mut out = Vec::new();
        let (_, _, final_levels, _) = lvl_arena.pass5_emit_ndjson(&mut out).expect("emit");
        assert_eq!(final_levels, 2, "duplicate param and succ levels must be deduplicated");

        // 2. alpha_eq_expr memoization handles deep diamond DAGs without exponential blowup
        let mut d_arena = CompactArena::from_ndjson_reader(
            b"{\"meta\":{\"exporter\":\"lean4export\",\"version\":\"3.1.0\"}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n".as_slice()
        ).expect("parse");
        let mut cur1 = 1u32;
        let mut cur2 = 1u32;
        for _ in 0..40 {
            d_arena.exprs.push(CompactExpr { tag: TAG_APP, flags: 0, aux: 0, a: cur1, b: cur1, c: 0 });
            cur1 = (d_arena.exprs.len() - 1) as u32;
            d_arena.exprs.push(CompactExpr { tag: TAG_APP, flags: 0, aux: 0, a: cur2, b: cur2, c: 0 });
            cur2 = (d_arena.exprs.len() - 1) as u32;
        }
        assert!(d_arena.alpha_eq_expr(cur1, &[], cur2, &[]));

        // 3. pass4_inline_round excludes theorems referenced in d.ty / Def.val so they do not
        //    block other theorems via the anti-chain filter, and returns exact killed count.
        let sample4 = concat!(
            "{\"meta\":{\"exporter\":\"lean4export\",\"version\":\"3.1.0\"}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"ax\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"ty_thm\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"chain\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"root_def\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":4,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n",
            "{\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":1,\"value\":2}}\n",
            "{\"thm\":{\"all\":[4],\"levelParams\":[],\"name\":4,\"type\":1,\"value\":3}}\n",
            "{\"def\":{\"all\":[5],\"hints\":\"opaque\",\"levelParams\":[],\"name\":5,\"type\":3,\"value\":4}}\n",
        );
        let mut a4 = CompactArena::from_ndjson_reader(sample4.as_bytes()).expect("parse");
        let root_def_id = a4.decls.iter().find(|d| a4.names.full_name(d.name_idx) == "root_def").unwrap().id;
        let killed = a4.pass4_inline_v2(2, &[root_def_id], 4, 32, None);
        assert_eq!(killed, 0, "neither ty_thm nor chain (used by Def.val) can be killed");
    }

    fn v3_push_thm(arena: &mut CompactArena, name: &str, ty: u32, val: u32) -> u32 {
        let name_idx = arena.names.push_str(0, name.as_bytes());
        let id = arena.decls.len() as u32;
        arena.decls.push(BigDecl {
            id,
            name_idx,
            kind: BigDeclKind::Thm,
            level_params: Vec::new(),
            all_names: Vec::new(),
            ty,
            val,
            alive: true,
            protected: false,
            is_unsafe: false,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: u32::MAX,
        });
        arena
            .name_to_decl
            .resize(arena.names.entries.len(), u32::MAX);
        arena.name_to_decl[name_idx as usize] = id;
        id
    }

    fn v3_base_arena() -> CompactArena {
        // expr 0 = Sort 0, expr 1 = Const("P")
        CompactArena::from_ndjson_reader(
            b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n".as_slice(),
        )
        .expect("parse")
    }

    #[test]
    fn test_v3_pass3b_eq_rec_congr_comp_and_proj_ctor() {
        let mut arena = v3_base_arena();
        let sort0 = 0u32;
        let p_const = 1u32;
        let eq = arena.names.push_str(0, b"Eq");
        let eq_refl = arena.names.push_str(eq, b"refl");
        let eq_rec = arena.names.push_str(eq, b"rec");
        let congr = arena.names.push_str(0, b"congrArg");
        let func = arena.names.push_str(0, b"Function");
        let comp = arena.names.push_str(func, b"comp");
        arena.detect_special_names();
        assert_eq!(arena.nid_eq_rec, eq_rec);
        assert_eq!(arena.nid_congr_arg, congr);
        assert_eq!(arena.nid_function_comp, comp);

        let refl_c = arena.push_const(eq_refl, &[]);
        let refl1 = arena.push_app(refl_c, sort0);
        let refl_app = arena.push_app(refl1, sort0);

        // @Eq.rec [_, _, _, minor, _, Eq.refl ..] -> minor
        let rec_c = arena.push_const(eq_rec, &[]);
        let mut rec_app = rec_c;
        for a in [sort0, sort0, sort0, p_const, sort0, refl_app] {
            rec_app = arena.push_app(rec_app, a);
        }
        let t_rec = v3_push_thm(&mut arena, "t_rec", sort0, rec_app);

        // @Function.comp [_, _, _, f, g, x] -> f (g x)
        let comp_c = arena.push_const(comp, &[]);
        let mut comp_app = comp_c;
        for a in [sort0, sort0, sort0, p_const, p_const, p_const] {
            comp_app = arena.push_app(comp_app, a);
        }
        let t_comp = v3_push_thm(&mut arena, "t_comp", sort0, comp_app);

        // @congrArg.{0,0} [_, β, a, _, f, Eq.refl ..] -> @Eq.refl β (f a)
        let congr_c = arena.push_const(congr, &[0, 0]);
        let mut congr_app = congr_c;
        for a in [sort0, sort0, sort0, sort0, p_const, refl_app] {
            congr_app = arena.push_app(congr_app, a);
        }
        let t_congr = v3_push_thm(&mut arena, "t_congr", sort0, congr_app);

        // Proj(Pair2, 1, @Pair2.mk param f1 f2) -> f2  (num_params = 1)
        let ind_name = arena.names.push_str(0, b"Pair2");
        let ctor_name = arena.names.push_str(ind_name, b"mk");
        let ind_id = arena.decls.len() as u32;
        arena.decls.push(BigDecl {
            id: ind_id,
            name_idx: ind_name,
            kind: BigDeclKind::IndType,
            level_params: Vec::new(),
            all_names: Vec::new(),
            ty: sort0,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe: false,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: 0,
        });
        let ctor_id = arena.decls.len() as u32;
        arena.decls.push(BigDecl {
            id: ctor_id,
            name_idx: ctor_name,
            kind: BigDeclKind::Ctor,
            level_params: Vec::new(),
            all_names: Vec::new(),
            ty: sort0,
            val: u32::MAX,
            alive: true,
            protected: false,
            is_unsafe: false,
            hints: HINT_NONE,
            hints_regular: 0,
            safety: SAFETY_SAFE,
            quot_kind: 0,
            ind_group: 0,
        });
        arena.ind_groups.push(InductiveGroup {
            types: vec![IndTypeExtra {
                decl_id: ind_id,
                ctors: vec![ctor_name],
                num_params: 1,
                num_indices: 0,
                num_nested: 0,
                is_rec: false,
                is_reflexive: false,
            }],
            ctors: vec![CtorExtra {
                decl_id: ctor_id,
                induct_name: ind_name,
                cidx: 0,
                num_params: 1,
                num_fields: 2,
            }],
            recs: Vec::new(),
        });
        let mk_c = arena.push_const(ctor_name, &[]);
        let f2 = arena.push_app(p_const, sort0); // distinctive field-1 term
        let mut mk_app = mk_c;
        for a in [sort0, p_const, f2] {
            mk_app = arena.push_app(mk_app, a);
        }
        let proj = arena.push_expr(CompactExpr {
            tag: TAG_PROJ,
            flags: 0,
            aux: 0,
            a: ind_name,
            b: 1,
            c: mk_app,
        });
        let t_proj = v3_push_thm(&mut arena, "t_proj", sort0, proj);

        arena.pass3_normalize();
        assert_eq!(arena.decls[t_rec as usize].val, p_const);
        assert!(arena.stat_eq_rec_refl >= 1);
        let comp_val = arena.decls[t_comp as usize].val;
        assert_eq!(arena.exprs[comp_val as usize].tag, TAG_APP);
        assert_eq!(arena.exprs[comp_val as usize].a, p_const);
        assert!(arena.stat_function_comp >= 1);
        let congr_val = arena.decls[t_congr as usize].val;
        let (head, argc) = arena.spine_head_count(congr_val);
        assert_eq!(argc, 2);
        assert_eq!(arena.exprs[head as usize].a, eq_refl);
        assert!(arena.stat_congr_arg_refl >= 1);
        assert_eq!(arena.decls[t_proj as usize].val, f2);
        assert!(arena.stat_proj_ctor >= 1);
    }

    #[test]
    fn test_v3_pass2b_hypothesis_permutation_dedup() {
        let mut arena = v3_base_arena();
        let sort0 = 0u32;
        let p_const = 1u32;
        // Q and R as additional Prop-valued constants (dummy doms/ret)
        let q_name = arena.names.push_str(0, b"Q");
        let r_name = arena.names.push_str(0, b"R");
        let q_const = arena.push_const(q_name, &[]);
        let r_const = arena.push_const(r_name, &[]);

        let mk_forall = |arena: &mut CompactArena, dom: u32, body: u32| {
            arena.push_expr(CompactExpr {
                tag: TAG_FORALLE,
                flags: BI_DEFAULT,
                aux: 0,
                a: 0,
                b: dom,
                c: body,
            })
        };
        let ty1_inner = mk_forall(&mut arena, q_const, r_const);
        let ty1 = mk_forall(&mut arena, p_const, ty1_inner);
        let ty2_inner = mk_forall(&mut arena, p_const, r_const);
        let ty2 = mk_forall(&mut arena, q_const, ty2_inner);

        let t1 = v3_push_thm(&mut arena, "perm_t1", ty1, p_const);
        let t1_name = arena.decls[t1 as usize].name_idx;
        let t2 = v3_push_thm(&mut arena, "perm_t2", ty2, p_const);
        let t2_name = arena.decls[t2 as usize].name_idx;

        let t2_c = arena.push_const(t2_name, &[]);
        let call1 = arena.push_app(t2_c, p_const);
        let call2 = arena.push_app(call1, q_const);
        let caller = v3_push_thm(&mut arena, "perm_caller", sort0, call2);

        let merged = arena.pass2_perm_dedup(&[caller]);
        assert_eq!(merged, 1);
        assert!(arena.decls[t1 as usize].alive);
        assert!(!arena.decls[t2 as usize].alive);
        let mut visited = BitSet::new(arena.exprs.len());
        let mut stack = Vec::new();
        assert!(arena.expr_references_decl(
            arena.decls[caller as usize].val,
            t1_name,
            &mut visited,
            &mut stack
        ));
        assert!(!arena.expr_references_decl(
            arena.decls[caller as usize].val,
            t2_name,
            &mut visited,
            &mut stack
        ));

        // Emitted NDJSON must re-parse with the same declaration count.
        let mut out = Vec::new();
        let (fdecls, _, _, _) = arena.pass5_emit_ndjson(&mut out).expect("emit");
        let re = CompactArena::from_ndjson_reader(out.as_slice()).expect("re-parse");
        assert_eq!(re.decls.len(), fdecls);
    }

    #[test]
    fn test_v3_pass5c_mono_multi_use_inline_and_binder_hashcons() {
        let mut arena = v3_base_arena();
        let sort0 = 0u32;
        let p_const = 1u32;
        // 120-deep application chain: DAG size > 96 (old multi-use cap).
        let mut body = p_const;
        for _ in 0..120 {
            body = arena.push_app(p_const, body);
        }
        let multi = v3_push_thm(&mut arena, "mono_multi", sort0, body);
        let multi_name = arena.decls[multi as usize].name_idx;
        let multi_c = arena.push_const(multi_name, &[]);
        let u1 = v3_push_thm(&mut arena, "mono_use1", sort0, multi_c);
        let u2 = v3_push_thm(&mut arena, "mono_use2", sort0, multi_c);

        let inlined = arena.pass4_inline_v2(2, &[u1, u2], 6, 96, None);
        assert!(inlined >= 1, "mono multi-use thm with DAG>96 must inline in v3");
        assert!(!arena.decls[multi as usize].alive);

        // Alpha-equivalent lams (binder names x vs y) emit one `lam` node.
        let mut arena2 = v3_base_arena();
        let x = arena2.names.push_str(0, b"x");
        let y = arena2.names.push_str(0, b"y");
        let b0 = arena2.push_bvar(0);
        let lam_x = arena2.push_expr(CompactExpr {
            tag: TAG_LAM,
            flags: BI_DEFAULT,
            aux: 0,
            a: x,
            b: sort0,
            c: b0,
        });
        let lam_y = arena2.push_expr(CompactExpr {
            tag: TAG_LAM,
            flags: BI_DEFAULT,
            aux: 0,
            a: y,
            b: sort0,
            c: b0,
        });
        v3_push_thm(&mut arena2, "lam_x_thm", sort0, lam_x);
        v3_push_thm(&mut arena2, "lam_y_thm", sort0, lam_y);
        let mut out = Vec::new();
        arena2.pass5_emit_ndjson(&mut out).expect("emit");
        let text = String::from_utf8_lossy(&out);
        assert_eq!(text.matches("\"lam\"").count(), 1);
        assert!(arena2.live_dag_nodes() > 0);
        assert!(arena2.sum_decl_dag_nodes() >= arena2.live_dag_nodes() as u64);
    }

    #[test]
    fn test_v3_pass5c_root_candidate_not_inlined() {
        let mut arena = v3_base_arena();
        let sort0 = 0u32;
        let p_const = 1u32;
        let helper = v3_push_thm(&mut arena, "root_helper", sort0, p_const);
        let helper_name = arena.decls[helper as usize].name_idx;
        let helper_c = arena.push_const(helper_name, &[]);
        let caller = v3_push_thm(&mut arena, "root_caller", sort0, helper_c);

        // helper is itself a root (full-spine mode): it cannot be killed, so
        // inlining it would only duplicate its body. It must stay alive.
        let inlined = arena.pass4_inline_v2(2, &[caller, helper], 6, 96, None);
        assert_eq!(inlined, 0);
        assert!(arena.decls[helper as usize].alive);
        assert_eq!(arena.decls[caller as usize].val, helper_c);
    }
}
