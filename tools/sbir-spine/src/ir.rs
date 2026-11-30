use std::collections::HashMap;

use sbir_format::*;

pub type LevelId = u32;
pub type ExprId = u32;
pub type DeclId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprNode {
    BVar(u32),
    Sort(LevelId),
    Const(DeclId, Vec<LevelId>),
    App(ExprId, ExprId),
    Lam(ExprId, ExprId),
    ForallE(ExprId, ExprId),
    LetE(ExprId, ExprId, ExprId),
    Proj(DeclId, u32, ExprId),
    LitNat(Vec<u32>),
    LitBitString {
        bit_len: u32,
        words: Vec<u32>,
    },
    LitDyadic {
        m_sign: u8,
        m_words: Vec<u32>,
        m_exp: i32,
        err_words: Vec<u32>,
        err_exp: i32,
    },
    LitStr(String),
}

#[derive(Clone, Copy, Debug)]
pub struct ExprMeta {
    pub lbv: u32,
    pub size: u32,
    pub depth: u32,
    pub hash64: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Axiom,
    Def,
    Thm,
    Inductive,
    Ctor,
    Rec,
    Quot,
    Opaque,
}

impl DeclKind {
    pub fn to_wire(self) -> u8 {
        match self {
            DeclKind::Axiom => DEP_AXIOM,
            DeclKind::Def => DEP_DEF,
            DeclKind::Thm => DEP_THM,
            DeclKind::Inductive => DEP_INDUCTIVE,
            DeclKind::Ctor => DEP_CTOR,
            DeclKind::Rec => DEP_REC,
            DeclKind::Quot => DEP_QUOT,
            DeclKind::Opaque => DEP_OPAQUE,
        }
    }

    pub fn from_wire(k: u8) -> Result<Self, String> {
        match k {
            DEP_AXIOM => Ok(DeclKind::Axiom),
            DEP_DEF => Ok(DeclKind::Def),
            DEP_THM => Ok(DeclKind::Thm),
            DEP_INDUCTIVE => Ok(DeclKind::Inductive),
            DEP_CTOR => Ok(DeclKind::Ctor),
            DEP_REC => Ok(DeclKind::Rec),
            DEP_QUOT => Ok(DeclKind::Quot),
            DEP_OPAQUE => Ok(DeclKind::Opaque),
            _ => Err(format!("unknown SBIR dep kind {}", k)),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub id: DeclId,
    pub name: String,
    pub kind: DeclKind,
    pub flags: u8,
    pub level_params: Vec<String>,
    pub ty: ExprId,
    pub val: Option<ExprId>,
    pub spec: Vec<u32>,
    pub aux: [u32; 3],
    pub alive: bool,
}

#[derive(Clone, Debug)]
pub struct SpineGraph {
    pub levels: Vec<LevelNode>,
    pub level_map: HashMap<LevelNode, LevelId>,
    pub exprs: Vec<ExprNode>,
    pub expr_meta: Vec<ExprMeta>,
    pub expr_map: HashMap<ExprNode, ExprId>,
    pub decls: Vec<Decl>,
    pub name_to_decl: HashMap<String, DeclId>,
    pub from_sbir: bool,
    pub sbir_header_flags: u32,
    pub sbir_step_budget: u32,
    pub sbir_max_limbs: u32,
    pub sbir_level_budget: u32,
    pub sbir_max_ctx_depth: u32,
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline]
fn hash_combine(h: u64, v: u64) -> u64 {
    splitmix64(h ^ v.wrapping_add(0x9E37_79B9_7F4A_7C15).wrapping_add(h << 6).wrapping_add(h >> 2))
}

impl Default for SpineGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl SpineGraph {
    pub fn new() -> Self {
        let mut g = Self {
            levels: Vec::new(),
            level_map: HashMap::new(),
            exprs: Vec::new(),
            expr_meta: Vec::new(),
            expr_map: HashMap::new(),
            decls: Vec::new(),
            name_to_decl: HashMap::new(),
            from_sbir: false,
            sbir_header_flags: 0,
            sbir_step_budget: 1_000_000,
            sbir_max_limbs: MAX_LIMBS_CAP,
            sbir_level_budget: 4096,
            sbir_max_ctx_depth: 1024,
        };
        g.intern_level(LevelNode::Zero);
        g
    }

    pub fn intern_level(&mut self, node: LevelNode) -> LevelId {
        if let Some(&id) = self.level_map.get(&node) {
            return id;
        }
        let id = self.levels.len() as LevelId;
        self.levels.push(node.clone());
        self.level_map.insert(node, id);
        id
    }

    pub fn level_zero(&mut self) -> LevelId {
        self.intern_level(LevelNode::Zero)
    }

    pub fn level_succ(&mut self, a: LevelId) -> LevelId {
        self.intern_level(LevelNode::Succ(a))
    }

    pub fn level_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if a == b {
            return a;
        }
        self.intern_level(LevelNode::Max(a, b))
    }

    pub fn level_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if matches!(self.levels[b as usize], LevelNode::Zero) {
            return b;
        }
        self.intern_level(LevelNode::IMax(a, b))
    }

    pub fn level_param(&mut self, idx: u32) -> LevelId {
        self.intern_level(LevelNode::Param(idx))
    }

    pub fn level_hash64(&self, lv: LevelId) -> u64 {
        match &self.levels[lv as usize] {
            LevelNode::Zero => 0x1111_0001,
            LevelNode::Succ(a) => hash_combine(0x1111_0002, self.level_hash64(*a)),
            LevelNode::Max(a, b) => {
                let ha = self.level_hash64(*a);
                let hb = self.level_hash64(*b);
                hash_combine(hash_combine(0x1111_0003, ha), hb)
            }
            LevelNode::IMax(a, b) => {
                let ha = self.level_hash64(*a);
                let hb = self.level_hash64(*b);
                hash_combine(hash_combine(0x1111_0004, ha), hb)
            }
            LevelNode::Param(i) => hash_combine(0x1111_0005, *i as u64),
        }
    }

    pub fn intern_expr(&mut self, node: ExprNode) -> ExprId {
        if let Some(&id) = self.expr_map.get(&node) {
            return id;
        }
        let meta = match &node {
            ExprNode::BVar(k) => ExprMeta {
                lbv: k.saturating_add(1),
                size: 1,
                depth: 1,
                hash64: hash_combine(0x2222_0001, *k as u64),
            },
            ExprNode::Sort(lv) => ExprMeta {
                lbv: 0,
                size: 1,
                depth: 1,
                hash64: hash_combine(0x2222_0002, self.level_hash64(*lv)),
            },
            ExprNode::Const(d, us) => {
                let mut h = hash_combine(0x2222_0003, *d as u64);
                h = hash_combine(h, us.len() as u64);
                for &u in us {
                    h = hash_combine(h, self.level_hash64(u));
                }
                ExprMeta {
                    lbv: 0,
                    size: 1,
                    depth: 1,
                    hash64: h,
                }
            }
            ExprNode::App(f, a) => {
                let mf = self.expr_meta[*f as usize];
                let ma = self.expr_meta[*a as usize];
                ExprMeta {
                    lbv: mf.lbv.max(ma.lbv),
                    size: 1u32.saturating_add(mf.size).saturating_add(ma.size),
                    depth: 1u32.saturating_add(mf.depth.max(ma.depth)),
                    hash64: hash_combine(hash_combine(0x2222_0004, mf.hash64), ma.hash64),
                }
            }
            ExprNode::Lam(dom, body) => {
                let md = self.expr_meta[*dom as usize];
                let mb = self.expr_meta[*body as usize];
                ExprMeta {
                    lbv: md.lbv.max(mb.lbv.saturating_sub(1)),
                    size: 1u32.saturating_add(md.size).saturating_add(mb.size),
                    depth: 1u32.saturating_add(md.depth.max(mb.depth)),
                    hash64: hash_combine(hash_combine(0x2222_0005, md.hash64), mb.hash64),
                }
            }
            ExprNode::ForallE(dom, body) => {
                let md = self.expr_meta[*dom as usize];
                let mb = self.expr_meta[*body as usize];
                ExprMeta {
                    lbv: md.lbv.max(mb.lbv.saturating_sub(1)),
                    size: 1u32.saturating_add(md.size).saturating_add(mb.size),
                    depth: 1u32.saturating_add(md.depth.max(mb.depth)),
                    hash64: hash_combine(hash_combine(0x2222_0006, md.hash64), mb.hash64),
                }
            }
            ExprNode::LetE(ty, val, body) => {
                let mt = self.expr_meta[*ty as usize];
                let mv = self.expr_meta[*val as usize];
                let mb = self.expr_meta[*body as usize];
                let mut h = hash_combine(0x2222_0007, mt.hash64);
                h = hash_combine(h, mv.hash64);
                h = hash_combine(h, mb.hash64);
                ExprMeta {
                    lbv: mt.lbv.max(mv.lbv).max(mb.lbv.saturating_sub(1)),
                    size: 1u32
                        .saturating_add(mt.size)
                        .saturating_add(mv.size)
                        .saturating_add(mb.size),
                    depth: 1u32.saturating_add(mt.depth.max(mv.depth).max(mb.depth)),
                    hash64: h,
                }
            }
            ExprNode::Proj(ind, idx, s) => {
                let ms = self.expr_meta[*s as usize];
                let mut h = hash_combine(0x2222_0008, *ind as u64);
                h = hash_combine(h, *idx as u64);
                h = hash_combine(h, ms.hash64);
                ExprMeta {
                    lbv: ms.lbv,
                    size: 1u32.saturating_add(ms.size),
                    depth: 1u32.saturating_add(ms.depth),
                    hash64: h,
                }
            }
            ExprNode::LitNat(limbs) => {
                let mut h = hash_combine(0x2222_0009, limbs.len() as u64);
                for &w in limbs {
                    h = hash_combine(h, w as u64);
                }
                ExprMeta {
                    lbv: 0,
                    size: 1,
                    depth: 1,
                    hash64: h,
                }
            }
            ExprNode::LitBitString { bit_len, words } => {
                let mut h = hash_combine(0x2222_000A, *bit_len as u64);
                for &w in words {
                    h = hash_combine(h, w as u64);
                }
                ExprMeta {
                    lbv: 0,
                    size: 1,
                    depth: 1,
                    hash64: h,
                }
            }
            ExprNode::LitDyadic {
                m_sign,
                m_words,
                m_exp,
                err_words,
                err_exp,
            } => {
                let mut h = hash_combine(0x2222_000B, *m_sign as u64);
                h = hash_combine(h, *m_exp as u32 as u64);
                for &w in m_words {
                    h = hash_combine(h, w as u64);
                }
                h = hash_combine(h, *err_exp as u32 as u64);
                for &w in err_words {
                    h = hash_combine(h, w as u64);
                }
                ExprMeta {
                    lbv: 0,
                    size: 1,
                    depth: 1,
                    hash64: h,
                }
            }
            ExprNode::LitStr(s) => {
                let mut h = hash_combine(0x2222_000C, s.len() as u64);
                for &b in s.as_bytes() {
                    h = hash_combine(h, b as u64);
                }
                ExprMeta {
                    lbv: 0,
                    size: 1,
                    depth: 1,
                    hash64: h,
                }
            }
        };
        let id = self.exprs.len() as ExprId;
        self.exprs.push(node.clone());
        self.expr_meta.push(meta);
        self.expr_map.insert(node, id);
        id
    }

    pub fn add_decl(&mut self, mut decl: Decl) -> DeclId {
        let id = self.decls.len() as DeclId;
        decl.id = id;
        self.name_to_decl.insert(decl.name.clone(), id);
        self.decls.push(decl);
        id
    }

    pub fn expr_size(&self, e: ExprId) -> u32 {
        self.expr_meta[e as usize].size
    }

    pub fn expr_depth(&self, e: ExprId) -> u32 {
        self.expr_meta[e as usize].depth
    }

    pub fn expr_lbv(&self, e: ExprId) -> u32 {
        self.expr_meta[e as usize].lbv
    }

    pub fn expr_hash64(&self, e: ExprId) -> u64 {
        self.expr_meta[e as usize].hash64
    }

    pub fn inst_level(&mut self, lv: LevelId, args: &[LevelId]) -> LevelId {
        match self.levels[lv as usize].clone() {
            LevelNode::Zero => lv,
            LevelNode::Succ(a) => {
                let na = self.inst_level(a, args);
                self.level_succ(na)
            }
            LevelNode::Max(a, b) => {
                let na = self.inst_level(a, args);
                let nb = self.inst_level(b, args);
                self.level_max(na, nb)
            }
            LevelNode::IMax(a, b) => {
                let na = self.inst_level(a, args);
                let nb = self.inst_level(b, args);
                self.level_imax(na, nb)
            }
            LevelNode::Param(i) => args.get(i as usize).copied().unwrap_or(lv),
        }
    }

    pub fn collect_level_params(&self, lv: LevelId, used: &mut [bool]) {
        match &self.levels[lv as usize] {
            LevelNode::Zero => {}
            LevelNode::Succ(a) => self.collect_level_params(*a, used),
            LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
                self.collect_level_params(*a, used);
                self.collect_level_params(*b, used);
            }
            LevelNode::Param(i) => {
                if (*i as usize) < used.len() {
                    used[*i as usize] = true;
                }
            }
        }
    }

    pub fn remap_level_params(&mut self, lv: LevelId, map: &[Option<u32>]) -> LevelId {
        match self.levels[lv as usize].clone() {
            LevelNode::Zero => lv,
            LevelNode::Succ(a) => {
                let na = self.remap_level_params(a, map);
                self.level_succ(na)
            }
            LevelNode::Max(a, b) => {
                let na = self.remap_level_params(a, map);
                let nb = self.remap_level_params(b, map);
                self.level_max(na, nb)
            }
            LevelNode::IMax(a, b) => {
                let na = self.remap_level_params(a, map);
                let nb = self.remap_level_params(b, map);
                self.level_imax(na, nb)
            }
            LevelNode::Param(i) => {
                if let Some(Some(new_idx)) = map.get(i as usize) {
                    self.level_param(*new_idx)
                } else {
                    lv
                }
            }
        }
    }

    pub fn inst_expr_levels(&mut self, e: ExprId, args: &[LevelId], cache: &mut HashMap<ExprId, ExprId>) -> ExprId {
        if args.is_empty() {
            return e;
        }
        if let Some(&res) = cache.get(&e) {
            return res;
        }
        let res = match self.exprs[e as usize].clone() {
            ExprNode::BVar(_)
            | ExprNode::LitNat(_)
            | ExprNode::LitBitString { .. }
            | ExprNode::LitDyadic { .. }
            | ExprNode::LitStr(_) => e,
            ExprNode::Sort(lv) => {
                let nlv = self.inst_level(lv, args);
                self.intern_expr(ExprNode::Sort(nlv))
            }
            ExprNode::Const(d, us) => {
                let nus: Vec<LevelId> = us.iter().map(|&u| self.inst_level(u, args)).collect();
                self.intern_expr(ExprNode::Const(d, nus))
            }
            ExprNode::App(f, a) => {
                let nf = self.inst_expr_levels(f, args, cache);
                let na = self.inst_expr_levels(a, args, cache);
                self.intern_expr(ExprNode::App(nf, na))
            }
            ExprNode::Lam(d, b) => {
                let nd = self.inst_expr_levels(d, args, cache);
                let nb = self.inst_expr_levels(b, args, cache);
                self.intern_expr(ExprNode::Lam(nd, nb))
            }
            ExprNode::ForallE(d, b) => {
                let nd = self.inst_expr_levels(d, args, cache);
                let nb = self.inst_expr_levels(b, args, cache);
                self.intern_expr(ExprNode::ForallE(nd, nb))
            }
            ExprNode::LetE(t, v, b) => {
                let nt = self.inst_expr_levels(t, args, cache);
                let nv = self.inst_expr_levels(v, args, cache);
                let nb = self.inst_expr_levels(b, args, cache);
                self.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExprNode::Proj(ind, idx, s) => {
                let ns = self.inst_expr_levels(s, args, cache);
                self.intern_expr(ExprNode::Proj(ind, idx, ns))
            }
        };
        cache.insert(e, res);
        res
    }

    pub fn lift_bvars(&mut self, e: ExprId, amount: i32, cutoff: u32) -> ExprId {
        if amount == 0 || self.expr_lbv(e) <= cutoff {
            return e;
        }
        let mut cache = HashMap::new();
        self.lift_bvars_cached(e, amount, cutoff, &mut cache)
    }

    fn lift_bvars_cached(
        &mut self,
        e: ExprId,
        amount: i32,
        cutoff: u32,
        cache: &mut HashMap<(ExprId, u32), ExprId>,
    ) -> ExprId {
        if self.expr_lbv(e) <= cutoff {
            return e;
        }
        if let Some(&res) = cache.get(&(e, cutoff)) {
            return res;
        }
        let res = match self.exprs[e as usize].clone() {
            ExprNode::BVar(k) => {
                if k >= cutoff {
                    let nk = (k as i64 + amount as i64).max(0) as u32;
                    self.intern_expr(ExprNode::BVar(nk))
                } else {
                    e
                }
            }
            ExprNode::App(f, a) => {
                let nf = self.lift_bvars_cached(f, amount, cutoff, cache);
                let na = self.lift_bvars_cached(a, amount, cutoff, cache);
                self.intern_expr(ExprNode::App(nf, na))
            }
            ExprNode::Lam(d, b) => {
                let nd = self.lift_bvars_cached(d, amount, cutoff, cache);
                let nb = self.lift_bvars_cached(b, amount, cutoff + 1, cache);
                self.intern_expr(ExprNode::Lam(nd, nb))
            }
            ExprNode::ForallE(d, b) => {
                let nd = self.lift_bvars_cached(d, amount, cutoff, cache);
                let nb = self.lift_bvars_cached(b, amount, cutoff + 1, cache);
                self.intern_expr(ExprNode::ForallE(nd, nb))
            }
            ExprNode::LetE(t, v, b) => {
                let nt = self.lift_bvars_cached(t, amount, cutoff, cache);
                let nv = self.lift_bvars_cached(v, amount, cutoff, cache);
                let nb = self.lift_bvars_cached(b, amount, cutoff + 1, cache);
                self.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExprNode::Proj(ind, idx, s) => {
                let ns = self.lift_bvars_cached(s, amount, cutoff, cache);
                self.intern_expr(ExprNode::Proj(ind, idx, ns))
            }
            _ => e,
        };
        cache.insert((e, cutoff), res);
        res
    }

    pub fn instantiate(&mut self, body: ExprId, arg: ExprId) -> ExprId {
        if self.expr_lbv(body) == 0 {
            return body;
        }
        let mut cache = HashMap::new();
        self.instantiate_at(body, arg, 0, &mut cache)
    }

    fn instantiate_at(
        &mut self,
        e: ExprId,
        arg: ExprId,
        depth: u32,
        cache: &mut HashMap<(ExprId, u32), ExprId>,
    ) -> ExprId {
        if self.expr_lbv(e) <= depth {
            return e;
        }
        if let Some(&res) = cache.get(&(e, depth)) {
            return res;
        }
        let res = match self.exprs[e as usize].clone() {
            ExprNode::BVar(k) => {
                if k == depth {
                    self.lift_bvars(arg, depth as i32, 0)
                } else if k > depth {
                    self.intern_expr(ExprNode::BVar(k - 1))
                } else {
                    e
                }
            }
            ExprNode::App(f, a) => {
                let nf = self.instantiate_at(f, arg, depth, cache);
                let na = self.instantiate_at(a, arg, depth, cache);
                self.intern_expr(ExprNode::App(nf, na))
            }
            ExprNode::Lam(d, b) => {
                let nd = self.instantiate_at(d, arg, depth, cache);
                let nb = self.instantiate_at(b, arg, depth + 1, cache);
                self.intern_expr(ExprNode::Lam(nd, nb))
            }
            ExprNode::ForallE(d, b) => {
                let nd = self.instantiate_at(d, arg, depth, cache);
                let nb = self.instantiate_at(b, arg, depth + 1, cache);
                self.intern_expr(ExprNode::ForallE(nd, nb))
            }
            ExprNode::LetE(t, v, b) => {
                let nt = self.instantiate_at(t, arg, depth, cache);
                let nv = self.instantiate_at(v, arg, depth, cache);
                let nb = self.instantiate_at(b, arg, depth + 1, cache);
                self.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExprNode::Proj(ind, idx, s) => {
                let ns = self.instantiate_at(s, arg, depth, cache);
                self.intern_expr(ExprNode::Proj(ind, idx, ns))
            }
            _ => e,
        };
        cache.insert((e, depth), res);
        res
    }

    pub fn has_free_bvar(&self, e: ExprId, target: u32) -> bool {
        if self.expr_lbv(e) <= target {
            return false;
        }
        match &self.exprs[e as usize] {
            ExprNode::BVar(k) => *k == target,
            ExprNode::App(f, a) => self.has_free_bvar(*f, target) || self.has_free_bvar(*a, target),
            ExprNode::Lam(d, b) | ExprNode::ForallE(d, b) => {
                self.has_free_bvar(*d, target) || self.has_free_bvar(*b, target + 1)
            }
            ExprNode::LetE(t, v, b) => {
                self.has_free_bvar(*t, target)
                    || self.has_free_bvar(*v, target)
                    || self.has_free_bvar(*b, target + 1)
            }
            ExprNode::Proj(_, _, s) => self.has_free_bvar(*s, target),
            _ => false,
        }
    }

    /// Swap bvar `depth` and `depth + 1` in `e`.
    pub fn swap_adjacent_bvars(&mut self, e: ExprId, depth: u32) -> ExprId {
        if self.expr_lbv(e) <= depth {
            return e;
        }
        let mut cache = HashMap::new();
        self.swap_adj_cached(e, depth, &mut cache)
    }

    fn swap_adj_cached(
        &mut self,
        e: ExprId,
        depth: u32,
        cache: &mut HashMap<(ExprId, u32), ExprId>,
    ) -> ExprId {
        if self.expr_lbv(e) <= depth {
            return e;
        }
        if let Some(&res) = cache.get(&(e, depth)) {
            return res;
        }
        let res = match self.exprs[e as usize].clone() {
            ExprNode::BVar(k) => {
                if k == depth {
                    self.intern_expr(ExprNode::BVar(depth + 1))
                } else if k == depth + 1 {
                    self.intern_expr(ExprNode::BVar(depth))
                } else {
                    e
                }
            }
            ExprNode::App(f, a) => {
                let nf = self.swap_adj_cached(f, depth, cache);
                let na = self.swap_adj_cached(a, depth, cache);
                self.intern_expr(ExprNode::App(nf, na))
            }
            ExprNode::Lam(d, b) => {
                let nd = self.swap_adj_cached(d, depth, cache);
                let nb = self.swap_adj_cached(b, depth + 1, cache);
                self.intern_expr(ExprNode::Lam(nd, nb))
            }
            ExprNode::ForallE(d, b) => {
                let nd = self.swap_adj_cached(d, depth, cache);
                let nb = self.swap_adj_cached(b, depth + 1, cache);
                self.intern_expr(ExprNode::ForallE(nd, nb))
            }
            ExprNode::LetE(t, v, b) => {
                let nt = self.swap_adj_cached(t, depth, cache);
                let nv = self.swap_adj_cached(v, depth, cache);
                let nb = self.swap_adj_cached(b, depth + 1, cache);
                self.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExprNode::Proj(ind, idx, s) => {
                let ns = self.swap_adj_cached(s, depth, cache);
                self.intern_expr(ExprNode::Proj(ind, idx, ns))
            }
            _ => e,
        };
        cache.insert((e, depth), res);
        res
    }

    pub fn from_sbir(bytes: &[u8]) -> Result<Self, String> {
        let view = SbirView::parse(bytes).map_err(|e| format!("SBIR parse error: {:?}", e))?;
        let mut g = Self::new();
        g.from_sbir = true;
        g.sbir_header_flags = view.header.flags;
        g.sbir_step_budget = view.header.step_budget;
        g.sbir_max_limbs = view.header.max_limbs;
        g.sbir_level_budget = view.header.level_budget;
        g.sbir_max_ctx_depth = view.header.max_ctx_depth;

        let mut lv_map = Vec::with_capacity(view.level_count() as usize);
        for i in 0..view.level_count() {
            let lv = view.level(i).ok_or_else(|| format!("missing level {}", i))?;
            let id = match lv.tag {
                LVL_ZERO => g.level_zero(),
                LVL_PARAM => g.level_param(lv.a),
                LVL_SUCC => g.level_succ(lv_map[lv.a as usize]),
                LVL_MAX => g.level_max(lv_map[lv.a as usize], lv_map[lv.b as usize]),
                LVL_IMAX => g.level_imax(lv_map[lv.a as usize], lv_map[lv.b as usize]),
                t => return Err(format!("unknown level tag {}", t)),
            };
            lv_map.push(id);
        }

        // Pre-populate decls with placeholder ty/val so NODE_CONST / NODE_PROJ can reference them,
        // though SBIR nodes only reference deps declared earlier or in topological order.
        let dep_count = view.dep_count();
        for i in 0..dep_count {
            let d = view.dep(i).ok_or_else(|| format!("missing dep {}", i))?;
            let kind = DeclKind::from_wire(d.kind)?;
            let level_params = (0..d.num_uparams).map(|u| format!("u{}", u)).collect();
            let mut spec = Vec::with_capacity(d.spec_len as usize);
            for k in 0..d.spec_len {
                spec.push(
                    view.list_elem(d.spec_off + k)
                        .ok_or_else(|| format!("missing spec elem {}", k))?,
                );
            }
            g.add_decl(Decl {
                id: i,
                name: format!("decl_{}", i),
                kind,
                flags: d.flags,
                level_params,
                ty: 0,
                val: None,
                spec,
                aux: [d.aux0, d.aux1, d.aux2],
                alive: true,
            });
        }

        let mut node_map = Vec::with_capacity(view.node_count() as usize);
        for i in 0..view.node_count() {
            let n = view.node(i).ok_or_else(|| format!("missing node {}", i))?;
            let id = match n.tag {
                NODE_SORT => g.intern_expr(ExprNode::Sort(lv_map[n.a as usize])),
                NODE_BVAR => g.intern_expr(ExprNode::BVar(n.a)),
                NODE_CONST => {
                    let mut us = Vec::with_capacity(n.c as usize);
                    for k in 0..n.c {
                        let lvid = view
                            .list_elem(n.b + k)
                            .ok_or_else(|| format!("missing const level {}", k))?;
                        us.push(lv_map[lvid as usize]);
                    }
                    g.intern_expr(ExprNode::Const(n.a, us))
                }
                NODE_APP => g.intern_expr(ExprNode::App(node_map[n.a as usize], node_map[n.b as usize])),
                NODE_LAM => g.intern_expr(ExprNode::Lam(node_map[n.a as usize], node_map[n.b as usize])),
                NODE_PI => g.intern_expr(ExprNode::ForallE(node_map[n.a as usize], node_map[n.b as usize])),
                NODE_LET => g.intern_expr(ExprNode::LetE(
                    node_map[n.a as usize],
                    node_map[n.b as usize],
                    node_map[n.c as usize],
                )),
                NODE_PROJ => g.intern_expr(ExprNode::Proj(n.a, n.b, node_map[n.c as usize])),
                NODE_LIT_NAT => {
                    let mut limbs = Vec::with_capacity(n.b as usize);
                    for k in 0..n.b {
                        limbs.push(
                            view.limb(n.a + k)
                                .ok_or_else(|| format!("missing nat limb {}", k))?,
                        );
                    }
                    g.intern_expr(ExprNode::LitNat(limbs))
                }
                NODE_LIT_BITSTRING => {
                    let bs = view
                        .bitstring(n.a)
                        .ok_or_else(|| format!("missing bitstring {}", n.a))?;
                    let words_len = bs.bit_len.div_ceil(32);
                    let mut words = Vec::with_capacity(words_len as usize);
                    for k in 0..words_len {
                        words.push(
                            view.limb(bs.word_off + k)
                                .ok_or_else(|| format!("missing bs word {}", k))?,
                        );
                    }
                    g.intern_expr(ExprNode::LitBitString {
                        bit_len: bs.bit_len,
                        words,
                    })
                }
                NODE_LIT_DYADIC => {
                    let dy = view
                        .dyadic(n.a)
                        .ok_or_else(|| format!("missing dyadic {}", n.a))?;
                    let mut m_words = Vec::with_capacity(dy.m_limb_len as usize);
                    for k in 0..dy.m_limb_len {
                        m_words.push(
                            view.limb(dy.m_limb_off + k)
                                .ok_or_else(|| format!("missing dyadic m limb {}", k))?,
                        );
                    }
                    let mut err_words = Vec::with_capacity(dy.err_limb_len as usize);
                    for k in 0..dy.err_limb_len {
                        err_words.push(
                            view.limb(dy.err_limb_off + k)
                                .ok_or_else(|| format!("missing dyadic err limb {}", k))?,
                        );
                    }
                    g.intern_expr(ExprNode::LitDyadic {
                        m_sign: dy.m_sign,
                        m_words,
                        m_exp: dy.m_exp,
                        err_words,
                        err_exp: dy.err_exp,
                    })
                }
                t => return Err(format!("unknown node tag {}", t)),
            };
            node_map.push(id);
        }

        for i in 0..dep_count {
            let d = view.dep(i).unwrap();
            g.decls[i as usize].ty = node_map[d.ty_node as usize];
            g.decls[i as usize].val = if d.val_node == NONE {
                None
            } else {
                Some(node_map[d.val_node as usize])
            };
        }

        Ok(g)
    }

    pub fn to_sbir(&self) -> Result<Vec<u8>, String> {
        let mut b = SbirBuilder::new();
        b.flags = self.sbir_header_flags;
        b.step_budget = self.sbir_step_budget;
        b.max_limbs = self.sbir_max_limbs;
        b.level_budget = self.sbir_level_budget;
        b.max_ctx_depth = self.sbir_max_ctx_depth;

        let mut decl_remap: Vec<Option<u32>> = vec![None; self.decls.len()];
        let mut alive_ids = Vec::new();
        for (i, d) in self.decls.iter().enumerate() {
            if d.alive {
                decl_remap[i] = Some(alive_ids.len() as u32);
                alive_ids.push(i as DeclId);
            }
        }

        let mut lv_cache: HashMap<LevelId, u32> = HashMap::new();
        let mut node_cache: HashMap<ExprId, u32> = HashMap::new();

        for &did in &alive_ids {
            let d = &self.decls[did as usize];
            let ty_node = self.emit_sbir_expr(d.ty, &decl_remap, &mut lv_cache, &mut node_cache, &mut b)?;
            let val_node = match d.val {
                Some(v) => self.emit_sbir_expr(v, &decl_remap, &mut lv_cache, &mut node_cache, &mut b)?,
                None => NONE,
            };
            let mut spec = Vec::with_capacity(d.spec.len());
            if d.kind == DeclKind::Inductive {
                for &cid in &d.spec {
                    let mapped = decl_remap
                        .get(cid as usize)
                        .and_then(|x| *x)
                        .ok_or_else(|| format!("inductive ctor {} not alive", cid))?;
                    spec.push(mapped);
                }
            } else {
                spec.extend_from_slice(&d.spec);
            }
            let mut aux = d.aux;
            if d.kind == DeclKind::Ctor {
                aux[0] = decl_remap
                    .get(d.aux[0] as usize)
                    .and_then(|x| *x)
                    .ok_or_else(|| format!("ctor inductive {} not alive", d.aux[0]))?;
            }
            b.add_dep(
                d.kind.to_wire(),
                d.flags,
                d.level_params.len() as u16,
                ty_node,
                val_node,
                &spec,
                aux[0],
                aux[1],
                aux[2],
            );
        }

        Ok(b.build())
    }

    fn emit_sbir_level(
        &self,
        lv: LevelId,
        lv_cache: &mut HashMap<LevelId, u32>,
        b: &mut SbirBuilder,
    ) -> u32 {
        if let Some(&id) = lv_cache.get(&lv) {
            return id;
        }
        let id = match &self.levels[lv as usize] {
            LevelNode::Zero => b.add_level_zero(),
            LevelNode::Succ(a) => {
                let la = self.emit_sbir_level(*a, lv_cache, b);
                b.add_level_succ(la)
            }
            LevelNode::Max(a, c) => {
                let la = self.emit_sbir_level(*a, lv_cache, b);
                let lc = self.emit_sbir_level(*c, lv_cache, b);
                b.add_level_max(la, lc)
            }
            LevelNode::IMax(a, c) => {
                let la = self.emit_sbir_level(*a, lv_cache, b);
                let lc = self.emit_sbir_level(*c, lv_cache, b);
                b.add_level_imax(la, lc)
            }
            LevelNode::Param(p) => b.add_level_param(*p),
        };
        lv_cache.insert(lv, id);
        id
    }

    fn emit_sbir_expr(
        &self,
        e: ExprId,
        decl_remap: &[Option<u32>],
        lv_cache: &mut HashMap<LevelId, u32>,
        node_cache: &mut HashMap<ExprId, u32>,
        b: &mut SbirBuilder,
    ) -> Result<u32, String> {
        if let Some(&id) = node_cache.get(&e) {
            return Ok(id);
        }
        let id = match &self.exprs[e as usize] {
            ExprNode::BVar(k) => b.add_bvar(*k),
            ExprNode::Sort(lv) => {
                let l = self.emit_sbir_level(*lv, lv_cache, b);
                b.add_sort(l)
            }
            ExprNode::Const(d, us) => {
                let mapped = decl_remap
                    .get(*d as usize)
                    .and_then(|x| *x)
                    .ok_or_else(|| format!("const decl {} not alive", d))?;
                let ls: Vec<u32> = us
                    .iter()
                    .map(|&u| self.emit_sbir_level(u, lv_cache, b))
                    .collect();
                b.add_const(mapped, &ls)
            }
            ExprNode::App(f, a) => {
                let nf = self.emit_sbir_expr(*f, decl_remap, lv_cache, node_cache, b)?;
                let na = self.emit_sbir_expr(*a, decl_remap, lv_cache, node_cache, b)?;
                b.add_app(nf, na)
            }
            ExprNode::Lam(d, body) => {
                let nd = self.emit_sbir_expr(*d, decl_remap, lv_cache, node_cache, b)?;
                let nb = self.emit_sbir_expr(*body, decl_remap, lv_cache, node_cache, b)?;
                b.add_lam(nd, nb)
            }
            ExprNode::ForallE(d, body) => {
                let nd = self.emit_sbir_expr(*d, decl_remap, lv_cache, node_cache, b)?;
                let nb = self.emit_sbir_expr(*body, decl_remap, lv_cache, node_cache, b)?;
                b.add_pi(nd, nb)
            }
            ExprNode::LetE(t, v, body) => {
                let nt = self.emit_sbir_expr(*t, decl_remap, lv_cache, node_cache, b)?;
                let nv = self.emit_sbir_expr(*v, decl_remap, lv_cache, node_cache, b)?;
                let nb = self.emit_sbir_expr(*body, decl_remap, lv_cache, node_cache, b)?;
                b.add_let(nt, nv, nb)
            }
            ExprNode::Proj(ind, idx, s) => {
                let mapped = decl_remap
                    .get(*ind as usize)
                    .and_then(|x| *x)
                    .ok_or_else(|| format!("proj ind {} not alive", ind))?;
                let ns = self.emit_sbir_expr(*s, decl_remap, lv_cache, node_cache, b)?;
                b.add_proj(mapped, *idx, ns)
            }
            ExprNode::LitNat(limbs) => b.add_lit_nat_limbs(limbs),
            ExprNode::LitBitString { bit_len, words } => b.add_bitstring(*bit_len, words),
            ExprNode::LitDyadic {
                m_sign,
                m_words,
                m_exp,
                err_words,
                err_exp,
            } => b.add_lit_dyadic(*m_sign, m_words, *m_exp, err_words, *err_exp),
            ExprNode::LitStr(_) => {
                return Err("strVal literal is outside Core SBIR v1 subset".into());
            }
        };
        node_cache.insert(e, id);
        Ok(id)
    }

    pub fn from_ndjson(text: &str) -> Result<Self, String> {
        let mut names: HashMap<u64, String> = HashMap::new();
        names.insert(0, String::new());
        let mut levels: HashMap<u64, ExportLevel> = HashMap::new();
        levels.insert(0, ExportLevel::Zero);
        let mut exprs: HashMap<u64, ExportExpr> = HashMap::new();
        let mut name_to_dep: HashMap<u64, DeclId> = HashMap::new();

        let mut g = Self::new();

        for (line_no, raw_line) in text.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() {
                continue;
            }
            let j = parse_json(line)
                .map_err(|e| format!("NDJSON parse error at line {}: {}", line_no + 1, e))?;

            if j.get("meta").is_some() {
                continue;
            }

            if let Some(nid) = j.get("in").and_then(|v| v.as_u64()) {
                let full = if let Some(s) = j.get("str") {
                    let pre = s.get("pre").and_then(|v| v.as_u64()).unwrap_or(0);
                    let part = s.get("str").and_then(|v| v.as_str()).unwrap_or("");
                    let p = names.get(&pre).map(|x| x.as_str()).unwrap_or("");
                    if p.is_empty() {
                        part.to_string()
                    } else {
                        format!("{}.{}", p, part)
                    }
                } else if let Some(n) = j.get("num") {
                    let pre = n.get("pre").and_then(|v| v.as_u64()).unwrap_or(0);
                    let idx = n.get("i").and_then(|v| v.as_u64()).unwrap_or(0);
                    let p = names.get(&pre).map(|x| x.as_str()).unwrap_or("");
                    if p.is_empty() {
                        idx.to_string()
                    } else {
                        format!("{}.{}", p, idx)
                    }
                } else {
                    String::new()
                };
                names.insert(nid, full);
                continue;
            }

            if let Some(lid) = j.get("il").and_then(|v| v.as_u64()) {
                let lv = if let Some(a) = j.get("succ").and_then(|v| v.as_u64()) {
                    ExportLevel::Succ(a)
                } else if let Some(arr) = j.get("max").and_then(|v| v.as_arr()) {
                    if arr.len() != 2 {
                        return Err(format!("line {}: bad max level", line_no + 1));
                    }
                    ExportLevel::Max(
                        arr[0].as_u64().unwrap_or(0),
                        arr[1].as_u64().unwrap_or(0),
                    )
                } else if let Some(arr) = j.get("imax").and_then(|v| v.as_arr()) {
                    if arr.len() != 2 {
                        return Err(format!("line {}: bad imax level", line_no + 1));
                    }
                    ExportLevel::IMax(
                        arr[0].as_u64().unwrap_or(0),
                        arr[1].as_u64().unwrap_or(0),
                    )
                } else if let Some(p) = j.get("param").and_then(|v| v.as_u64()) {
                    ExportLevel::Param(p)
                } else {
                    return Err(format!("line {}: unknown level kind", line_no + 1));
                };
                levels.insert(lid, lv);
                continue;
            }

            if let Some(eid) = j.get("ie").and_then(|v| v.as_u64()) {
                let ex = if let Some(k) = j.get("bvar").and_then(|v| v.as_u64()) {
                    ExportExpr::BVar(k)
                } else if let Some(lv) = j.get("sort").and_then(|v| v.as_u64()) {
                    ExportExpr::Sort(lv)
                } else if let Some(c) = j.get("const") {
                    let n = c.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                    let us = c
                        .get("us")
                        .and_then(|v| v.as_arr())
                        .map(|a| a.iter().filter_map(|x| x.as_u64()).collect())
                        .unwrap_or_default();
                    ExportExpr::Const(n, us)
                } else if let Some(a) = j.get("app") {
                    ExportExpr::App(
                        a.get("fn").and_then(|v| v.as_u64()).unwrap_or(0),
                        a.get("arg").and_then(|v| v.as_u64()).unwrap_or(0),
                    )
                } else if let Some(l) = j.get("lam") {
                    ExportExpr::Lam(
                        l.get("type").and_then(|v| v.as_u64()).unwrap_or(0),
                        l.get("body").and_then(|v| v.as_u64()).unwrap_or(0),
                    )
                } else if let Some(f) = j.get("forallE") {
                    ExportExpr::ForallE(
                        f.get("type").and_then(|v| v.as_u64()).unwrap_or(0),
                        f.get("body").and_then(|v| v.as_u64()).unwrap_or(0),
                    )
                } else if let Some(lt) = j.get("letE") {
                    ExportExpr::LetE(
                        lt.get("type").and_then(|v| v.as_u64()).unwrap_or(0),
                        lt.get("value").and_then(|v| v.as_u64()).unwrap_or(0),
                        lt.get("body").and_then(|v| v.as_u64()).unwrap_or(0),
                    )
                } else if let Some(pr) = j.get("proj") {
                    ExportExpr::Proj(
                        pr.get("typeName").and_then(|v| v.as_u64()).unwrap_or(0),
                        pr.get("idx").and_then(|v| v.as_u64()).unwrap_or(0),
                        pr.get("struct").and_then(|v| v.as_u64()).unwrap_or(0),
                    )
                } else if let Some(md) = j.get("mdata") {
                    ExportExpr::MData(md.get("expr").and_then(|v| v.as_u64()).unwrap_or(0))
                } else if let Some(ns) = j.get("natVal").and_then(|v| v.as_str()) {
                    ExportExpr::NatVal(ns.to_string())
                } else if let Some(sv) = j.get("strVal").and_then(|v| v.as_str()) {
                    ExportExpr::StrVal(sv.to_string())
                } else {
                    return Err(format!("line {}: unknown expr kind", line_no + 1));
                };
                exprs.insert(eid, ex);
                continue;
            }

            if let Some(ax) = j.get("axiom") {
                let nid = ax.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                let nm = names.get(&nid).cloned().unwrap_or_else(|| format!("axiom_{}", nid));
                let uparam_ids = parse_u64_vec(ax.get("levelParams"));
                let level_params = uparam_ids
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                    .collect();
                let ty_id = ax.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                let mut ecache = HashMap::new();
                let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                let is_forbidden = matches!(
                    nm.as_str(),
                    "Lean.ofReduceBool" | "Lean.trustCompiler" | "sorryAx"
                ) || nm.contains("_native.native_decide.ax_");
                let flags = if is_forbidden {
                    DEP_FLAG_FORBIDDEN_AXIOM
                } else {
                    DEP_FLAG_IS_STD_AXIOM
                };
                let did = g.add_decl(Decl {
                    id: 0,
                    name: nm,
                    kind: DeclKind::Axiom,
                    flags,
                    level_params,
                    ty,
                    val: None,
                    spec: Vec::new(),
                    aux: [0, 0, 0],
                    alive: true,
                });
                name_to_dep.insert(nid, did);
                continue;
            }

            if let Some(df) = j
                .get("def")
                .or_else(|| j.get("thm"))
                .or_else(|| j.get("opaque"))
            {
                let is_thm = j.get("thm").is_some();
                let is_opaque = j.get("opaque").is_some();
                let nid = df.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                let nm = names.get(&nid).cloned().unwrap_or_else(|| format!("decl_{}", nid));
                let uparam_ids = parse_u64_vec(df.get("levelParams"));
                let level_params = uparam_ids
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                    .collect();
                let ty_id = df.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                let val_id_opt = df.get("value").and_then(|v| v.as_u64());
                let mut ecache = HashMap::new();
                let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                let val = match val_id_opt {
                    Some(vid) => Some(g.lower_export_expr(
                        &names,
                        &levels,
                        &exprs,
                        &mut name_to_dep,
                        &uparam_ids,
                        vid,
                        &mut ecache,
                    )?),
                    None => None,
                };
                let kind = if is_thm {
                    DeclKind::Thm
                } else if is_opaque {
                    DeclKind::Opaque
                } else {
                    DeclKind::Def
                };
                let did = g.add_decl(Decl {
                    id: 0,
                    name: nm,
                    kind,
                    flags: 0,
                    level_params,
                    ty,
                    val,
                    spec: Vec::new(),
                    aux: [0, 0, 0],
                    alive: true,
                });
                name_to_dep.insert(nid, did);
                continue;
            }

            if let Some(ind) = j.get("inductive") {
                let types = ind
                    .get("types")
                    .and_then(|v| v.as_arr())
                    .ok_or_else(|| format!("line {}: inductive missing types", line_no + 1))?;
                let ctors = ind
                    .get("ctors")
                    .and_then(|v| v.as_arr())
                    .unwrap_or(&[]);
                let recs = ind
                    .get("recs")
                    .and_then(|v| v.as_arr())
                    .unwrap_or(&[]);

                let base_id = g.decls.len() as u32;
                let mut ind_ids = Vec::with_capacity(types.len());
                let mut ind_is_prop = Vec::with_capacity(types.len());
                for (tidx, t) in types.iter().enumerate() {
                    let ind_nid = t.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                    let ind_id = base_id + tidx as u32;
                    name_to_dep.insert(ind_nid, ind_id);
                    ind_ids.push((ind_nid, t));
                    ind_is_prop.push(matches!(t.get("isProp"), Some(Json::Bool(true))));
                }
                let ctor_base = base_id + types.len() as u32;
                let mut per_type_ctors: Vec<Vec<u32>> = vec![Vec::new(); types.len()];
                let mut ctor_owners: Vec<usize> = Vec::with_capacity(ctors.len());
                for (cidx, c) in ctors.iter().enumerate() {
                    let cnid = c.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                    let ctor_did = ctor_base + cidx as u32;
                    name_to_dep.insert(cnid, ctor_did);
                    let c_induct_nid = c
                        .get("induct")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(ind_ids[0].0);
                    let owner_tidx = ind_ids
                        .iter()
                        .position(|(nid, _)| *nid == c_induct_nid)
                        .unwrap_or(0);
                    per_type_ctors[owner_tidx].push(ctor_did);
                    ctor_owners.push(owner_tidx);
                }

                for (tidx, (ind_nid, t)) in ind_ids.iter().enumerate() {
                    let nm = names
                        .get(ind_nid)
                        .cloned()
                        .unwrap_or_else(|| format!("ind_{}", ind_nid));
                    let uparam_ids = parse_u64_vec(t.get("levelParams"));
                    let level_params = uparam_ids
                        .iter()
                        .enumerate()
                        .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                        .collect();
                    let ty_id = t.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                    let np = t.get("numParams").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                    let ni = t.get("numIndices").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                    let is_prop = ind_is_prop[tidx];
                    let allows_large = match t.get("allowsLargeElim") {
                        Some(Json::Bool(x)) => *x,
                        _ => !is_prop,
                    };
                    let mut ind_flags = 0u8;
                    if is_prop {
                        ind_flags |= DEP_FLAG_IS_PROP_IND;
                    }
                    if allows_large {
                        ind_flags |= DEP_FLAG_ALLOWS_LARGE_ELIM;
                    }
                    let mut ecache = HashMap::new();
                    let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                    let ctor_dep_ids = per_type_ctors[tidx].clone();
                    let n_ctors = ctor_dep_ids.len() as u32;
                    g.add_decl(Decl {
                        id: 0,
                        name: nm,
                        kind: DeclKind::Inductive,
                        flags: ind_flags,
                        level_params,
                        ty,
                        val: None,
                        spec: ctor_dep_ids,
                        aux: [np, ni, n_ctors],
                        alive: true,
                    });
                }

                for (cidx, c) in ctors.iter().enumerate() {
                    let owner_tidx = ctor_owners[cidx];
                    let cnid = c.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                    let nm = names
                        .get(&cnid)
                        .cloned()
                        .unwrap_or_else(|| format!("ctor_{}", cnid));
                    let uparam_ids = if let Some(lp) = c.get("levelParams") {
                        parse_u64_vec(Some(lp))
                    } else {
                        parse_u64_vec(types[owner_tidx].get("levelParams"))
                    };
                    let level_params = uparam_ids
                        .iter()
                        .enumerate()
                        .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                        .collect();
                    let cty_id = c.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                    let nf = c.get("numFields").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                    let mut ecache = HashMap::new();
                    let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, cty_id, &mut ecache)?;
                    g.add_decl(Decl {
                        id: 0,
                        name: nm,
                        kind: DeclKind::Ctor,
                        flags: if ind_is_prop[owner_tidx] { DEP_FLAG_IS_PROP_IND } else { 0 },
                        level_params,
                        ty,
                        val: None,
                        spec: Vec::new(),
                        aux: [base_id + owner_tidx as u32, cidx as u32, nf],
                        alive: true,
                    });
                }

                for rc in recs {
                    let nid = rc.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                    let nm = names.get(&nid).cloned().unwrap_or_else(|| format!("rec_{}", nid));
                    let uparam_ids = parse_u64_vec(rc.get("levelParams"));
                    let level_params = uparam_ids
                        .iter()
                        .enumerate()
                        .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                        .collect();
                    let ty_id = rc.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                    let mut ecache = HashMap::new();
                    let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                    let did = g.add_decl(Decl {
                        id: 0,
                        name: nm,
                        kind: DeclKind::Rec,
                        flags: 0,
                        level_params,
                        ty,
                        val: None,
                        spec: Vec::new(),
                        aux: [0, 0, 0],
                        alive: true,
                    });
                    name_to_dep.insert(nid, did);
                }
                continue;
            }

            if let Some(rc) = j.get("rec") {
                let nid = rc.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                let nm = names.get(&nid).cloned().unwrap_or_else(|| format!("rec_{}", nid));
                let uparam_ids = parse_u64_vec(rc.get("levelParams"));
                let level_params = uparam_ids
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                    .collect();
                let ty_id = rc.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                let mut ecache = HashMap::new();
                let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                let did = g.add_decl(Decl {
                    id: 0,
                    name: nm,
                    kind: DeclKind::Rec,
                    flags: 0,
                    level_params,
                    ty,
                    val: None,
                    spec: Vec::new(),
                    aux: [0, 0, 0],
                    alive: true,
                });
                name_to_dep.insert(nid, did);
                continue;
            }

            if let Some(qt) = j.get("quot") {
                let nid = qt.get("name").and_then(|v| v.as_u64()).unwrap_or(0);
                let nm = names.get(&nid).cloned().unwrap_or_else(|| format!("quot_{}", nid));
                let uparam_ids = parse_u64_vec(qt.get("levelParams"));
                let level_params = uparam_ids
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| names.get(p).cloned().unwrap_or_else(|| format!("u{}", idx)))
                    .collect();
                let ty_id = qt.get("type").and_then(|v| v.as_u64()).unwrap_or(0);
                let mut ecache = HashMap::new();
                let ty = g.lower_export_expr(&names, &levels, &exprs, &mut name_to_dep, &uparam_ids, ty_id, &mut ecache)?;
                let quot_kind: u32 = match qt.get("kind").and_then(|v| v.as_str()) {
                    Some("type") => 0,
                    Some("ctor") => 1,
                    Some("lift") => 2,
                    Some("ind") => 3,
                    _ => match qt.get("kind").and_then(|v| v.as_u64()) {
                        Some(k) => k as u32,
                        None => match nm.as_str() {
                            "Quot" => 0,
                            "Quot.mk" => 1,
                            "Quot.lift" => 2,
                            "Quot.ind" => 3,
                            _ => 0,
                        },
                    },
                };
                let did = g.add_decl(Decl {
                    id: 0,
                    name: nm,
                    kind: DeclKind::Quot,
                    flags: 0,
                    level_params,
                    ty,
                    val: None,
                    spec: Vec::new(),
                    aux: [quot_kind, 0, 0],
                    alive: true,
                });
                name_to_dep.insert(nid, did);
                continue;
            }
        }

        Ok(g)
    }

    fn lower_export_level(
        &mut self,
        levels: &HashMap<u64, ExportLevel>,
        uparams: &[u64],
        lid: u64,
    ) -> Result<LevelId, String> {
        let lv = levels
            .get(&lid)
            .ok_or_else(|| format!("missing level {}", lid))?;
        match *lv {
            ExportLevel::Zero => Ok(self.level_zero()),
            ExportLevel::Succ(a) => {
                let la = self.lower_export_level(levels, uparams, a)?;
                Ok(self.level_succ(la))
            }
            ExportLevel::Max(a, b) => {
                let la = self.lower_export_level(levels, uparams, a)?;
                let lb = self.lower_export_level(levels, uparams, b)?;
                Ok(self.level_max(la, lb))
            }
            ExportLevel::IMax(a, b) => {
                let la = self.lower_export_level(levels, uparams, a)?;
                let lb = self.lower_export_level(levels, uparams, b)?;
                Ok(self.level_imax(la, lb))
            }
            ExportLevel::Param(p) => {
                let idx = uparams
                    .iter()
                    .position(|&x| x == p)
                    .ok_or_else(|| format!("unbound level param {}", p))?;
                Ok(self.level_param(idx as u32))
            }
        }
    }

    fn get_or_stub_dep(
        &mut self,
        names: &HashMap<u64, String>,
        name_to_dep: &mut HashMap<u64, DeclId>,
        nid: u64,
        default_kind: DeclKind,
    ) -> DeclId {
        if let Some(&id) = name_to_dep.get(&nid) {
            return id;
        }
        let nm = names
            .get(&nid)
            .cloned()
            .unwrap_or_else(|| format!("ext_{}", nid));
        let kind = if nm.ends_with(".rec") || nm.ends_with(".recOn") {
            DeclKind::Rec
        } else {
            default_kind
        };
        let z = self.level_zero();
        let prop = self.intern_expr(ExprNode::Sort(z));
        let did = self.add_decl(Decl {
            id: 0,
            name: nm,
            kind,
            flags: DEP_FLAG_IS_STD_AXIOM,
            level_params: Vec::new(),
            ty: prop,
            val: None,
            spec: Vec::new(),
            aux: [0, 0, 0],
            alive: true,
        });
        name_to_dep.insert(nid, did);
        did
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_export_expr(
        &mut self,
        names: &HashMap<u64, String>,
        levels: &HashMap<u64, ExportLevel>,
        exprs: &HashMap<u64, ExportExpr>,
        name_to_dep: &mut HashMap<u64, DeclId>,
        uparams: &[u64],
        eid: u64,
        cache: &mut HashMap<u64, ExprId>,
    ) -> Result<ExprId, String> {
        if let Some(&id) = cache.get(&eid) {
            return Ok(id);
        }
        let ex = exprs
            .get(&eid)
            .ok_or_else(|| format!("missing expr {}", eid))?;
        let id = match ex {
            ExportExpr::BVar(k) => self.intern_expr(ExprNode::BVar(*k as u32)),
            ExportExpr::Sort(lv) => {
                let l = self.lower_export_level(levels, uparams, *lv)?;
                self.intern_expr(ExprNode::Sort(l))
            }
            ExportExpr::Const(nid, us) => {
                let dep_id = self.get_or_stub_dep(names, name_to_dep, *nid, DeclKind::Opaque);
                let mut ls = Vec::with_capacity(us.len());
                for &u in us {
                    ls.push(self.lower_export_level(levels, uparams, u)?);
                }
                self.intern_expr(ExprNode::Const(dep_id, ls))
            }
            ExportExpr::App(f, a) => {
                let nf = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *f, cache)?;
                let na = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *a, cache)?;
                self.intern_expr(ExprNode::App(nf, na))
            }
            ExportExpr::Lam(t, body) => {
                let nt = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *t, cache)?;
                let nb = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *body, cache)?;
                self.intern_expr(ExprNode::Lam(nt, nb))
            }
            ExportExpr::ForallE(t, body) => {
                let nt = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *t, cache)?;
                let nb = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *body, cache)?;
                self.intern_expr(ExprNode::ForallE(nt, nb))
            }
            ExportExpr::LetE(t, v, body) => {
                let nt = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *t, cache)?;
                let nv = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *v, cache)?;
                let nb = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *body, cache)?;
                self.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExportExpr::Proj(ind_nid, idx, s) => {
                let ind_id = self.get_or_stub_dep(names, name_to_dep, *ind_nid, DeclKind::Inductive);
                let ns = self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *s, cache)?;
                self.intern_expr(ExprNode::Proj(ind_id, *idx as u32, ns))
            }
            ExportExpr::MData(inner) => {
                self.lower_export_expr(names, levels, exprs, name_to_dep, uparams, *inner, cache)?
            }
            ExportExpr::NatVal(ns) => {
                let limbs = parse_decimal_limbs(ns)?;
                self.intern_expr(ExprNode::LitNat(limbs))
            }
            ExportExpr::StrVal(sv) => self.intern_expr(ExprNode::LitStr(sv.clone())),
        };
        cache.insert(eid, id);
        Ok(id)
    }
}

pub fn parse_decimal_limbs(s: &str) -> Result<Vec<u32>, String> {
    if s.is_empty() {
        return Err("empty natVal".into());
    }
    let mut limbs: Vec<u32> = Vec::new();
    for &b in s.as_bytes() {
        if !b.is_ascii_digit() {
            return Err(format!("invalid digit in natVal '{}'", s));
        }
        let d = (b - b'0') as u64;
        let mut carry = d;
        for w in &mut limbs {
            let v = (*w as u64) * 10 + carry;
            *w = v as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            limbs.push(carry as u32);
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    Ok(limbs)
}

pub fn limbs_to_decimal(limbs: &[u32]) -> String {
    if limbs.is_empty() {
        return "0".to_string();
    }
    let mut tmp = limbs.to_vec();
    let mut digits = Vec::new();
    while !tmp.is_empty() {
        let mut rem: u64 = 0;
        for w in tmp.iter_mut().rev() {
            let cur = (rem << 32) | (*w as u64);
            *w = (cur / 10) as u32;
            rem = cur % 10;
        }
        digits.push((b'0' + rem as u8) as char);
        while tmp.last() == Some(&0) {
            tmp.pop();
        }
    }
    digits.iter().rev().collect()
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
    NatVal(String),
    StrVal(String),
}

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
    let v = p.parse_val()?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err("trailing characters in JSON".into());
    }
    Ok(v)
}

fn parse_u64_vec(v: Option<&Json>) -> Vec<u64> {
    v.and_then(|x| x.as_arr())
        .map(|a| a.iter().filter_map(|e| e.as_u64()).collect())
        .unwrap_or_default()
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }
    fn parse_val(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek().ok_or("unexpected EOF")? {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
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
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' {
                let esc = *self.b.get(self.i).ok_or("truncated escape")?;
                self.i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.i + 4 > self.b.len() {
                            return Err("truncated \\u escape".into());
                        }
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                            .map_err(|_| "bad utf8 in \\u")?;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| "bad hex in \\u")?;
                        self.i += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    _ => out.push(esc as char),
                }
            } else {
                // Handle multi-byte UTF-8 properly
                if c < 0x80 {
                    out.push(c as char);
                } else {
                    let start = self.i - 1;
                    let len = if c & 0xE0 == 0xC0 {
                        2
                    } else if c & 0xF0 == 0xE0 {
                        3
                    } else {
                        4
                    };
                    if start + len > self.b.len() {
                        return Err("truncated utf8".into());
                    }
                    let s = std::str::from_utf8(&self.b[start..start + len])
                        .map_err(|_| "invalid utf8")?;
                    out.push_str(s);
                    self.i = start + len;
                }
            }
        }
        Err("unterminated string".into())
    }
    fn parse_arr(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.i += 1;
            return Ok(Json::Arr(out));
        }
        loop {
            out.push(self.parse_val()?);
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
    fn parse_obj(&mut self) -> Result<Json, String> {
        self.i += 1;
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
            let v = self.parse_val()?;
            map.insert(k, v);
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
