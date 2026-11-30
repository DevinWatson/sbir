//! Deterministic serializer/builder for valid `.sbir` v1 buffers (`alloc` feature).

use alloc::vec::Vec;

use crate::sha256::{merkle_root_12, Sha256};
use crate::wire::*;

#[derive(Clone, Debug)]
pub struct SbirBuilder {
    pub version: u32,
    pub flags: u32,
    pub step_budget: u32,
    pub max_limbs: u32,
    pub level_budget: u32,
    pub max_ctx_depth: u32,
    pub decl_digest: [u8; 32],

    pub levels: Vec<LevelRec>,
    pub lists: Vec<u32>,
    pub limbs: Vec<u32>,
    pub bitstrings: Vec<BitStringRec>,
    pub dyadics: Vec<DyadicRec>,
    pub nodes: Vec<NodeRec>,
    pub deps: Vec<DepRec>,
    pub engines: Vec<EngineRec>,
    pub vm_code: Vec<VmInstr>,
    pub contexts: Vec<CtxRec>,
    pub steps: Vec<StepRec>,
}

impl Default for SbirBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl SbirBuilder {
    pub fn new() -> Self {
        Self {
            version: VERSION,
            flags: 0,
            step_budget: 1_000_000,
            max_limbs: MAX_LIMBS_CAP,
            level_budget: 4096,
            max_ctx_depth: 1024,
            decl_digest: [0u8; 32],
            levels: Vec::new(),
            lists: Vec::new(),
            limbs: Vec::new(),
            bitstrings: Vec::new(),
            dyadics: Vec::new(),
            nodes: Vec::new(),
            deps: Vec::new(),
            engines: Vec::new(),
            vm_code: Vec::new(),
            contexts: Vec::new(),
            steps: Vec::new(),
        }
    }

    pub fn new_v2() -> Self {
        let mut b = Self::new();
        b.version = VERSION_V2;
        b
    }

    pub fn add_level_zero(&mut self) -> u32 {
        let id = self.levels.len() as u32;
        self.levels.push(LevelRec {
            tag: LVL_ZERO,
            a: 0,
            b: 0,
            depth: 0,
        });
        id
    }

    pub fn add_level_param(&mut self, param_idx: u32) -> u32 {
        let id = self.levels.len() as u32;
        self.levels.push(LevelRec {
            tag: LVL_PARAM,
            a: param_idx,
            b: 0,
            depth: 0,
        });
        id
    }

    pub fn add_level_succ(&mut self, inner: u32) -> u32 {
        let depth = self.levels[inner as usize].depth + 1;
        let id = self.levels.len() as u32;
        self.levels.push(LevelRec {
            tag: LVL_SUCC,
            a: inner,
            b: 0,
            depth,
        });
        id
    }

    pub fn add_level_max(&mut self, a: u32, b: u32) -> u32 {
        let depth = self.levels[a as usize]
            .depth
            .max(self.levels[b as usize].depth)
            + 1;
        let id = self.levels.len() as u32;
        self.levels.push(LevelRec {
            tag: LVL_MAX,
            a,
            b,
            depth,
        });
        id
    }

    pub fn add_level_imax(&mut self, a: u32, b: u32) -> u32 {
        let depth = self.levels[a as usize]
            .depth
            .max(self.levels[b as usize].depth)
            + 1;
        let id = self.levels.len() as u32;
        self.levels.push(LevelRec {
            tag: LVL_IMAX,
            a,
            b,
            depth,
        });
        id
    }

    pub fn add_list(&mut self, items: &[u32]) -> (u32, u32) {
        let off = self.lists.len() as u32;
        self.lists.extend_from_slice(items);
        (off, items.len() as u32)
    }

    pub fn add_limbs_canonical(&mut self, words: &[u32]) -> (u32, u32) {
        let mut len = words.len();
        while len > 0 && words[len - 1] == 0 {
            len -= 1;
        }
        let off = self.limbs.len() as u32;
        self.limbs.extend_from_slice(&words[..len]);
        (off, len as u32)
    }

    pub fn add_nat_u64(&mut self, v: u64) -> (u32, u32) {
        if v == 0 {
            (self.limbs.len() as u32, 0)
        } else if v <= u32::MAX as u64 {
            self.add_limbs_canonical(&[v as u32])
        } else {
            self.add_limbs_canonical(&[v as u32, (v >> 32) as u32])
        }
    }

    pub fn add_bitstring(&mut self, bit_len: u32, words: &[u32]) -> u32 {
        let needed = bit_len.div_ceil(32) as usize;
        let off = self.limbs.len() as u32;
        for i in 0..needed {
            let mut w = if i < words.len() { words[i] } else { 0 };
            if i + 1 == needed && bit_len % 32 != 0 {
                w &= (1u32 << (bit_len % 32)) - 1;
            }
            self.limbs.push(w);
        }
        let id = self.bitstrings.len() as u32;
        self.bitstrings.push(BitStringRec {
            bit_len,
            word_off: off,
            flags: 0,
        });
        id
    }

    pub fn add_dyadic(
        &mut self,
        m_sign: u8,
        m_words: &[u32],
        m_exp: i32,
        err_words: &[u32],
        err_exp: i32,
    ) -> u32 {
        let (m_off, m_len) = self.add_limbs_canonical(m_words);
        let (e_off, e_len) = self.add_limbs_canonical(err_words);
        let sign = if m_len == 0 { 0 } else { m_sign };
        let id = self.dyadics.len() as u32;
        self.dyadics.push(DyadicRec {
            m_sign: sign,
            m_limb_off: m_off,
            m_limb_len: m_len,
            m_exp,
            err_limb_off: e_off,
            err_limb_len: e_len,
            err_exp,
        });
        id
    }

    fn push_node(&mut self, tag: u8, a: u32, b: u32, c: u32, lbv: u32) -> u32 {
        let (hlo, hhi) = self.compute_node_hash(tag, a, b, c);
        let id = self.nodes.len() as u32;
        self.nodes.push(NodeRec {
            tag,
            flags: 0,
            a,
            b,
            c,
            lbv,
            hash_lo: hlo,
            hash_hi: hhi,
        });
        id
    }

    fn compute_node_hash(&self, tag: u8, a: u32, b: u32, c: u32) -> (u32, u32) {
        let mut h = Sha256::new();
        h.update_u8(0x03);
        h.update_u8(tag);
        match tag {
            NODE_SORT => {
                let lv = self.levels[a as usize];
                h.update_u8(lv.tag);
                h.update_u32_le(lv.a);
                h.update_u32_le(lv.b);
            }
            NODE_BVAR => h.update_u32_le(a),
            NODE_CONST => {
                h.update_u32_le(a);
                h.update_u32_le(c);
                for k in 0..c {
                    let lv = self.levels[self.lists[(b + k) as usize] as usize];
                    h.update_u8(lv.tag);
                    h.update_u32_le(lv.a);
                    h.update_u32_le(lv.b);
                }
            }
            NODE_APP | NODE_LAM | NODE_PI => {
                let na = self.nodes[a as usize];
                let nb = self.nodes[b as usize];
                h.update_u8(na.tag);
                h.update_u32_le(na.hash_lo);
                h.update_u32_le(na.hash_hi);
                h.update_u8(nb.tag);
                h.update_u32_le(nb.hash_lo);
                h.update_u32_le(nb.hash_hi);
            }
            NODE_LET => {
                for id in [a, b, c] {
                    let nn = self.nodes[id as usize];
                    h.update_u8(nn.tag);
                    h.update_u32_le(nn.hash_lo);
                    h.update_u32_le(nn.hash_hi);
                }
            }
            NODE_PROJ => {
                h.update_u32_le(a);
                h.update_u32_le(b);
                let nc = self.nodes[c as usize];
                h.update_u8(nc.tag);
                h.update_u32_le(nc.hash_lo);
                h.update_u32_le(nc.hash_hi);
            }
            NODE_LIT_NAT => {
                h.update_u32_le(b);
                for k in 0..b {
                    h.update_u32_le(self.limbs[(a + k) as usize]);
                }
            }
            NODE_LIT_BITSTRING => {
                let bs = self.bitstrings[a as usize];
                h.update_u32_le(bs.bit_len);
                let words = bs.bit_len.div_ceil(32);
                for k in 0..words {
                    h.update_u32_le(self.limbs[(bs.word_off + k) as usize]);
                }
            }
            NODE_LIT_DYADIC => {
                let dy = self.dyadics[a as usize];
                h.update_u8(dy.m_sign);
                h.update_u32_le(dy.m_limb_len);
                for k in 0..dy.m_limb_len {
                    h.update_u32_le(self.limbs[(dy.m_limb_off + k) as usize]);
                }
                h.update_u32_le(dy.m_exp as u32);
                h.update_u32_le(dy.err_limb_len);
                for k in 0..dy.err_limb_len {
                    h.update_u32_le(self.limbs[(dy.err_limb_off + k) as usize]);
                }
                h.update_u32_le(dy.err_exp as u32);
            }
            _ => {}
        }
        let d = h.finalize();
        (read_u32_le(&d, 0), read_u32_le(&d, 4))
    }

    pub fn add_sort(&mut self, level: u32) -> u32 {
        self.push_node(NODE_SORT, level, 0, 0, 0)
    }

    pub fn add_bvar(&mut self, idx: u32) -> u32 {
        let lbv = idx.checked_add(1).expect("bvar idx overflow");
        self.push_node(NODE_BVAR, idx, 0, 0, lbv)
    }

    pub fn add_const(&mut self, dep_id: u32, levels: &[u32]) -> u32 {
        let (off, len) = self.add_list(levels);
        self.push_node(NODE_CONST, dep_id, off, len, 0)
    }

    pub fn add_app(&mut self, f: u32, a: u32) -> u32 {
        let lbv = self.nodes[f as usize].lbv.max(self.nodes[a as usize].lbv);
        self.push_node(NODE_APP, f, a, 0, lbv)
    }

    pub fn add_lam(&mut self, dom: u32, body: u32) -> u32 {
        let lbv = self.nodes[dom as usize]
            .lbv
            .max(self.nodes[body as usize].lbv.saturating_sub(1));
        self.push_node(NODE_LAM, dom, body, 0, lbv)
    }

    pub fn add_pi(&mut self, dom: u32, body: u32) -> u32 {
        let lbv = self.nodes[dom as usize]
            .lbv
            .max(self.nodes[body as usize].lbv.saturating_sub(1));
        self.push_node(NODE_PI, dom, body, 0, lbv)
    }

    pub fn add_let(&mut self, ty: u32, val: u32, body: u32) -> u32 {
        let lbv = self.nodes[ty as usize]
            .lbv
            .max(self.nodes[val as usize].lbv)
            .max(self.nodes[body as usize].lbv.saturating_sub(1));
        self.push_node(NODE_LET, ty, val, body, lbv)
    }

    pub fn add_proj(&mut self, ind_dep: u32, field: u32, s: u32) -> u32 {
        let lbv = self.nodes[s as usize].lbv;
        self.push_node(NODE_PROJ, ind_dep, field, s, lbv)
    }

    pub fn add_lit_nat_u64(&mut self, v: u64) -> u32 {
        let (off, len) = self.add_nat_u64(v);
        self.push_node(NODE_LIT_NAT, off, len, 0, 0)
    }

    pub fn add_lit_nat_limbs(&mut self, words: &[u32]) -> u32 {
        let (off, len) = self.add_limbs_canonical(words);
        self.push_node(NODE_LIT_NAT, off, len, 0, 0)
    }

    pub fn add_lit_bitstring(&mut self, bit_len: u32, words: &[u32]) -> u32 {
        let bs_id = self.add_bitstring(bit_len, words);
        self.push_node(NODE_LIT_BITSTRING, bs_id, 0, 0, 0)
    }

    pub fn add_lit_dyadic(
        &mut self,
        m_sign: u8,
        m_words: &[u32],
        m_exp: i32,
        err_words: &[u32],
        err_exp: i32,
    ) -> u32 {
        let dy_id = self.add_dyadic(m_sign, m_words, m_exp, err_words, err_exp);
        self.push_node(NODE_LIT_DYADIC, dy_id, 0, 0, 0)
    }

    /// Declare a builtin constant (errata 1, spec §2a): a bodyless,
    /// parameter-free axiom flagged `DEP_FLAG_BUILTIN` with `aux0 = id`.
    /// `ty_node` must have the exact shape the spec requires for `id`.
    pub fn add_builtin(&mut self, id: u32, ty_node: u32) -> u32 {
        self.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, ty_node, NONE, &[], id, 0, 0)
    }

    // One parameter per field of the 64-byte DEPS wire record.
    #[allow(clippy::too_many_arguments)]
    pub fn add_dep(
        &mut self,
        kind: u8,
        flags: u8,
        num_uparams: u16,
        ty_node: u32,
        val_node: u32,
        spec: &[u32],
        aux0: u32,
        aux1: u32,
        aux2: u32,
    ) -> u32 {
        let (spec_off, spec_len) = self.add_list(spec);
        let mut h = Sha256::new();
        h.update_u8(0x02);
        h.update_u8(kind);
        h.update_u8(flags & !DEP_FLAG_IS_LOCAL_DECL);
        h.update_u16_le(num_uparams);
        let ty = self.nodes[ty_node as usize];
        h.update_u8(ty.tag);
        h.update_u32_le(ty.hash_lo);
        h.update_u32_le(ty.hash_hi);
        if val_node != NONE {
            h.update_u8(1);
            let vn = self.nodes[val_node as usize];
            h.update_u8(vn.tag);
            h.update_u32_le(vn.hash_lo);
            h.update_u32_le(vn.hash_hi);
        } else {
            h.update_u8(0);
        }
        h.update_u32_le(aux0);
        h.update_u32_le(aux1);
        h.update_u32_le(aux2);
        h.update_u32_le(spec_len);
        for &w in spec {
            h.update_u32_le(w);
        }
        let stmt_digest = h.finalize();
        let id = self.deps.len() as u32;
        self.deps.push(DepRec {
            kind,
            flags,
            num_uparams,
            ty_node,
            val_node,
            spec_off,
            spec_len,
            aux0,
            aux1,
            aux2,
            stmt_digest,
        });
        id
    }

    pub fn add_engine(&mut self, engine_id: u32, exact_integer: u32, max_opcodes: u32) -> u32 {
        let id = self.engines.len() as u32;
        self.engines.push(EngineRec {
            engine_id,
            exact_integer,
            max_opcodes,
            flags: 0,
        });
        id
    }

    pub fn add_vm_instr(&mut self, opcode: u16, dst: u32, src0: u32, src1: u32) -> u32 {
        let id = self.vm_code.len() as u32;
        self.vm_code.push(VmInstr {
            opcode,
            flags: 0,
            dst,
            src0,
            src1,
        });
        id
    }

    pub fn add_ctx(&mut self, parent: u32, ty_node: u32, val_node: u32) -> u32 {
        let depth = if parent == NONE {
            1
        } else {
            self.contexts[parent as usize].depth + 1
        };
        let id = self.contexts.len() as u32;
        self.contexts.push(CtxRec {
            parent,
            ty_node,
            val_node,
            depth,
        });
        id
    }

    pub fn add_step(&mut self, kind: u8, rule: u8, level: u32, ctx_id: u32, r: [u32; 8]) -> u32 {
        let id = self.steps.len() as u32;
        self.steps.push(StepRec {
            kind,
            rule,
            flags: 0,
            level,
            ctx_id,
            r,
        });
        id
    }

    pub fn build(&self) -> Vec<u8> {
        let mut sec_blobs: [Vec<u8>; SECTION_COUNT] = Default::default();

        // 0: LEVELS
        for lv in &self.levels {
            sec_blobs[0].push(lv.tag);
            sec_blobs[0].extend_from_slice(&[0u8; 3]);
            sec_blobs[0].extend_from_slice(&lv.a.to_le_bytes());
            sec_blobs[0].extend_from_slice(&lv.b.to_le_bytes());
            sec_blobs[0].extend_from_slice(&lv.depth.to_le_bytes());
        }
        // 1: LISTS
        for &w in &self.lists {
            sec_blobs[1].extend_from_slice(&w.to_le_bytes());
        }
        // 2: LIMBS
        for &w in &self.limbs {
            sec_blobs[2].extend_from_slice(&w.to_le_bytes());
        }
        // 3: BITSTRINGS
        for bs in &self.bitstrings {
            sec_blobs[3].extend_from_slice(&bs.bit_len.to_le_bytes());
            sec_blobs[3].extend_from_slice(&bs.word_off.to_le_bytes());
            sec_blobs[3].extend_from_slice(&bs.flags.to_le_bytes());
            sec_blobs[3].extend_from_slice(&0u32.to_le_bytes());
        }
        // 4: DYADICS
        for dy in &self.dyadics {
            sec_blobs[4].push(dy.m_sign);
            sec_blobs[4].extend_from_slice(&[0u8; 3]);
            sec_blobs[4].extend_from_slice(&dy.m_limb_off.to_le_bytes());
            sec_blobs[4].extend_from_slice(&dy.m_limb_len.to_le_bytes());
            sec_blobs[4].extend_from_slice(&dy.m_exp.to_le_bytes());
            sec_blobs[4].extend_from_slice(&dy.err_limb_off.to_le_bytes());
            sec_blobs[4].extend_from_slice(&dy.err_limb_len.to_le_bytes());
            sec_blobs[4].extend_from_slice(&dy.err_exp.to_le_bytes());
            sec_blobs[4].extend_from_slice(&0u32.to_le_bytes());
        }
        // 5: NODES
        for n in &self.nodes {
            sec_blobs[5].push(n.tag);
            sec_blobs[5].push(n.flags);
            sec_blobs[5].extend_from_slice(&0u16.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.a.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.b.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.c.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.lbv.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.hash_lo.to_le_bytes());
            sec_blobs[5].extend_from_slice(&n.hash_hi.to_le_bytes());
            sec_blobs[5].extend_from_slice(&0u32.to_le_bytes());
        }
        // 6: DEPS
        for d in &self.deps {
            sec_blobs[6].push(d.kind);
            sec_blobs[6].push(d.flags);
            sec_blobs[6].extend_from_slice(&d.num_uparams.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.ty_node.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.val_node.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.spec_off.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.spec_len.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.aux0.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.aux1.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.aux2.to_le_bytes());
            sec_blobs[6].extend_from_slice(&d.stmt_digest);
        }
        // 7: ENGINE_TABLE
        for e in &self.engines {
            sec_blobs[7].extend_from_slice(&e.engine_id.to_le_bytes());
            sec_blobs[7].extend_from_slice(&e.exact_integer.to_le_bytes());
            sec_blobs[7].extend_from_slice(&e.max_opcodes.to_le_bytes());
            sec_blobs[7].extend_from_slice(&e.flags.to_le_bytes());
        }
        // 8: VM_CODE
        for ins in &self.vm_code {
            sec_blobs[8].extend_from_slice(&ins.opcode.to_le_bytes());
            sec_blobs[8].extend_from_slice(&ins.flags.to_le_bytes());
            sec_blobs[8].extend_from_slice(&ins.dst.to_le_bytes());
            sec_blobs[8].extend_from_slice(&ins.src0.to_le_bytes());
            sec_blobs[8].extend_from_slice(&ins.src1.to_le_bytes());
        }
        // 9: CONTEXTS
        for c in &self.contexts {
            sec_blobs[9].extend_from_slice(&c.parent.to_le_bytes());
            sec_blobs[9].extend_from_slice(&c.ty_node.to_le_bytes());
            sec_blobs[9].extend_from_slice(&c.val_node.to_le_bytes());
            sec_blobs[9].extend_from_slice(&c.depth.to_le_bytes());
        }
        // 10: STEPS
        for st in &self.steps {
            sec_blobs[10].push(st.kind);
            sec_blobs[10].push(st.rule);
            sec_blobs[10].extend_from_slice(&st.flags.to_le_bytes());
            sec_blobs[10].extend_from_slice(&st.level.to_le_bytes());
            sec_blobs[10].extend_from_slice(&st.ctx_id.to_le_bytes());
            for &x in &st.r {
                sec_blobs[10].extend_from_slice(&x.to_le_bytes());
            }
            sec_blobs[10].extend_from_slice(&0u32.to_le_bytes());
        }

        let counts: [u32; SECTION_COUNT] = [
            self.levels.len() as u32,
            self.lists.len() as u32,
            self.limbs.len() as u32,
            self.bitstrings.len() as u32,
            self.dyadics.len() as u32,
            self.nodes.len() as u32,
            self.deps.len() as u32,
            self.engines.len() as u32,
            self.vm_code.len() as u32,
            self.contexts.len() as u32,
            self.steps.len() as u32,
        ];

        let mut leaves = [[0u8; 32]; 12];
        {
            let mut h = Sha256::new();
            h.update_u8(0x00);
            h.update_u32_le(self.version);
            h.update_u32_le(self.flags);
            h.update_u32_le(self.step_budget);
            h.update_u32_le(self.max_limbs);
            h.update_u32_le(self.level_budget);
            h.update_u32_le(self.max_ctx_depth);
            h.update(&self.decl_digest);
            leaves[0] = h.finalize();
        }

        let mut dir_bytes = Vec::with_capacity(SECTION_COUNT * SECTION_ENTRY_SIZE);
        let mut cur_off = DIR_END as u64;
        for i in 0..SECTION_COUNT {
            let blob = &sec_blobs[i];
            let sha = Sha256::digest(blob);
            let byte_len = blob.len() as u64;

            let mut lh = Sha256::new();
            lh.update_u8(0x00);
            lh.update_u32_le(i as u32);
            lh.update_u32_le(SECTION_RECORD_SIZES[i]);
            lh.update_u32_le(counts[i]);
            lh.update_u64_le(byte_len);
            lh.update(&sha);
            leaves[i + 1] = lh.finalize();

            dir_bytes.extend_from_slice(&(i as u32).to_le_bytes());
            dir_bytes.extend_from_slice(&SECTION_RECORD_SIZES[i].to_le_bytes());
            dir_bytes.extend_from_slice(&counts[i].to_le_bytes());
            dir_bytes.extend_from_slice(&0u32.to_le_bytes());
            dir_bytes.extend_from_slice(&cur_off.to_le_bytes());
            dir_bytes.extend_from_slice(&byte_len.to_le_bytes());
            dir_bytes.extend_from_slice(&sha);

            cur_off = align16((cur_off + byte_len) as usize) as u64;
        }

        let merkle = merkle_root_12(&leaves);
        let mut out = Vec::with_capacity(cur_off as usize);
        let magic = if self.version == VERSION_V2 {
            &MAGIC_V2
        } else {
            &MAGIC
        };
        out.extend_from_slice(magic);
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&(SECTION_COUNT as u32).to_le_bytes());
        out.extend_from_slice(&self.step_budget.to_le_bytes());
        out.extend_from_slice(&self.max_limbs.to_le_bytes());
        out.extend_from_slice(&self.level_budget.to_le_bytes());
        out.extend_from_slice(&self.max_ctx_depth.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&merkle);
        out.extend_from_slice(&self.decl_digest);
        out.extend_from_slice(&[0u8; 24]);
        debug_assert_eq!(out.len(), HEADER_SIZE);

        out.extend_from_slice(&dir_bytes);
        debug_assert_eq!(out.len(), DIR_END);

        for blob in &sec_blobs {
            out.extend_from_slice(blob);
            let padded = align16(out.len());
            out.resize(padded, 0);
        }
        out
    }
}
