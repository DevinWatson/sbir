//! Zero-copy `#![no_std]` parser and structural validator for `.sbir` v1 buffers.

use crate::sha256::{merkle_root_12, Sha256};
use crate::wire::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FormatError {
    Truncated,
    BadMagic,
    UnsupportedVersion,
    InvalidHeaderFlags,
    InvalidSectionCount,
    BudgetOutOfRange,
    NonZeroReserved,
    BadSectionOrder(u32),
    BadRecordSize(u32),
    BadSectionAlignment(u32),
    BadSectionBounds(u32),
    NonZeroPadding,
    TrailingBytes,
    SectionHashMismatch(u32),
    MerkleRootMismatch,
    BadLevel(u32),
    BadBitString(u32),
    BadDyadic(u32),
    BadNode(u32),
    BadLbv(u32),
    BadDep(u32),
    DepDigestMismatch(u32),
    ForbiddenEngine(u32),
    BadVmInstr(u32),
    BadContext(u32),
    BadStepOrder(u32),
}

#[derive(Clone, Copy)]
pub struct SbirView<'a> {
    pub bytes: &'a [u8],
    pub header: Header,
    pub sections: [SectionEntry; SECTION_COUNT],
}

impl<'a> SbirView<'a> {
    /// Parse and validate the 128-byte `.sbir` v1/v2 header with zero heap allocation.
    pub fn parse_header(bytes: &[u8]) -> Result<Header, FormatError> {
        if bytes.len() < HEADER_SIZE {
            return Err(FormatError::Truncated);
        }
        let magic = &bytes[0..8];
        let version = read_u32_le(bytes, 8);
        let valid_flags_mask = if magic == MAGIC {
            if version != VERSION {
                return Err(FormatError::UnsupportedVersion);
            }
            HEADER_FLAGS_VALID_MASK
        } else if magic == MAGIC_V2 {
            if version != VERSION_V2 {
                return Err(FormatError::UnsupportedVersion);
            }
            HEADER_FLAGS_V2_VALID_MASK
        } else {
            return Err(FormatError::BadMagic);
        };
        let flags = read_u32_le(bytes, 12);
        if (flags & !valid_flags_mask) != 0 {
            return Err(FormatError::InvalidHeaderFlags);
        }
        let section_count = read_u32_le(bytes, 16);
        if section_count as usize != SECTION_COUNT {
            return Err(FormatError::InvalidSectionCount);
        }
        let step_budget = read_u32_le(bytes, 20);
        let max_limbs = read_u32_le(bytes, 24);
        let level_budget = read_u32_le(bytes, 28);
        let max_ctx_depth = read_u32_le(bytes, 32);
        if step_budget == 0
            || step_budget > MAX_STEP_BUDGET
            || max_limbs == 0
            || max_limbs > MAX_LIMBS_CAP
            || level_budget == 0
            || level_budget > MAX_LEVEL_BUDGET
            || max_ctx_depth == 0
            || max_ctx_depth > MAX_CTX_DEPTH_CAP
        {
            return Err(FormatError::BudgetOutOfRange);
        }
        if read_u32_le(bytes, 36) != 0 {
            return Err(FormatError::NonZeroReserved);
        }
        let mut core_merkle_root = [0u8; 32];
        core_merkle_root.copy_from_slice(&bytes[40..72]);
        let mut decl_digest = [0u8; 32];
        decl_digest.copy_from_slice(&bytes[72..104]);
        if read_u64_le(bytes, 104) != 0
            || read_u64_le(bytes, 112) != 0
            || read_u64_le(bytes, 120) != 0
        {
            return Err(FormatError::NonZeroReserved);
        }

        Ok(Header {
            version,
            flags,
            section_count,
            step_budget,
            max_limbs,
            level_budget,
            max_ctx_depth,
            core_merkle_root,
            decl_digest,
        })
    }

    /// Parse and structurally validate `.sbir` v1 header and section directory
    /// (alignment, bounds, overflow, padding, trailing bytes) without SHA-256 or DAG traversal.
    pub fn parse_structural(bytes: &'a [u8]) -> Result<Self, FormatError> {
        if bytes.len() < DIR_END {
            return Err(FormatError::Truncated);
        }
        let header = Self::parse_header(bytes)?;

        let mut sections = [SectionEntry {
            kind: 0,
            record_size: 0,
            record_count: 0,
            flags: 0,
            offset: 0,
            byte_len: 0,
            sha256: [0u8; 32],
        }; SECTION_COUNT];

        let mut expected_off = DIR_END as u64;

        for i in 0..SECTION_COUNT {
            let base = HEADER_SIZE + i * SECTION_ENTRY_SIZE;
            let kind = read_u32_le(bytes, base);
            if kind as usize != i {
                return Err(FormatError::BadSectionOrder(kind));
            }
            let record_size = read_u32_le(bytes, base + 4);
            if record_size != SECTION_RECORD_SIZES[i] {
                return Err(FormatError::BadRecordSize(kind));
            }
            let record_count = read_u32_le(bytes, base + 8);
            let sflags = read_u32_le(bytes, base + 12);
            if sflags != 0 {
                return Err(FormatError::NonZeroReserved);
            }
            let offset = read_u64_le(bytes, base + 16);
            let byte_len = read_u64_le(bytes, base + 24);
            if offset % 16 != 0 || offset != expected_off {
                return Err(FormatError::BadSectionAlignment(kind));
            }
            let calc_len = (record_count as u64)
                .checked_mul(record_size as u64)
                .ok_or(FormatError::BadSectionBounds(kind))?;
            if byte_len != calc_len {
                return Err(FormatError::BadSectionBounds(kind));
            }
            let end = offset
                .checked_add(byte_len)
                .ok_or(FormatError::BadSectionBounds(kind))?;
            let padded_end = end
                .checked_add(15)
                .ok_or(FormatError::BadSectionBounds(kind))?
                & !15;
            let padded_end_usize =
                usize::try_from(padded_end).map_err(|_| FormatError::Truncated)?;
            if padded_end_usize > bytes.len() {
                return Err(FormatError::Truncated);
            }
            if bytes[end as usize..padded_end_usize]
                .iter()
                .any(|&b| b != 0)
            {
                return Err(FormatError::NonZeroPadding);
            }

            let mut sha256 = [0u8; 32];
            sha256.copy_from_slice(&bytes[base + 32..base + 64]);

            sections[i] = SectionEntry {
                kind,
                record_size,
                record_count,
                flags: sflags,
                offset,
                byte_len,
                sha256,
            };
            expected_off = padded_end;
        }

        if usize::try_from(expected_off).ok() != Some(bytes.len()) {
            return Err(FormatError::TrailingBytes);
        }

        Ok(Self {
            bytes,
            header,
            sections,
        })
    }

    /// Verify per-section SHA-256 digests and the 12-leaf core Merkle root.
    pub fn verify_merkle(&self) -> Result<(), FormatError> {
        let mut leaves = [[0u8; 32]; 12];

        // Leaf 0: budgets & header metadata
        {
            let mut h = Sha256::new();
            h.update_u8(0x00);
            h.update_u32_le(self.header.version);
            h.update_u32_le(self.header.flags);
            h.update_u32_le(self.header.step_budget);
            h.update_u32_le(self.header.max_limbs);
            h.update_u32_le(self.header.level_budget);
            h.update_u32_le(self.header.max_ctx_depth);
            h.update(&self.header.decl_digest);
            leaves[0] = h.finalize();
        }

        for i in 0..SECTION_COUNT {
            let s = &self.sections[i];
            let end = s.offset + s.byte_len;
            let actual = Sha256::digest(&self.bytes[s.offset as usize..end as usize]);
            if actual != s.sha256 {
                return Err(FormatError::SectionHashMismatch(s.kind));
            }

            let mut lh = Sha256::new();
            lh.update_u8(0x00);
            lh.update_u32_le(s.kind);
            lh.update_u32_le(s.record_size);
            lh.update_u32_le(s.record_count);
            lh.update_u64_le(s.byte_len);
            lh.update(&s.sha256);
            leaves[i + 1] = lh.finalize();
        }

        if merkle_root_12(&leaves) != self.header.core_merkle_root {
            return Err(FormatError::MerkleRootMismatch);
        }

        Ok(())
    }

    /// Parse and structurally validate a `.sbir` v1 buffer with zero heap allocation.
    pub fn parse(bytes: &'a [u8]) -> Result<Self, FormatError> {
        let view = Self::parse_structural(bytes)?;
        view.verify_merkle()?;
        view.validate_internals()?;
        Ok(view)
    }

    #[inline]
    fn section_slice(&self, kind: u32) -> &'a [u8] {
        let s = &self.sections[kind as usize];
        &self.bytes[s.offset as usize..(s.offset + s.byte_len) as usize]
    }

    #[inline]
    pub fn level_count(&self) -> u32 {
        self.sections[SEC_LEVELS as usize].record_count
    }

    #[inline]
    pub fn list_count(&self) -> u32 {
        self.sections[SEC_LISTS as usize].record_count
    }

    #[inline]
    pub fn limb_count(&self) -> u32 {
        self.sections[SEC_LIMBS as usize].record_count
    }

    #[inline]
    pub fn bitstring_count(&self) -> u32 {
        self.sections[SEC_BITSTRINGS as usize].record_count
    }

    #[inline]
    pub fn dyadic_count(&self) -> u32 {
        self.sections[SEC_DYADICS as usize].record_count
    }

    #[inline]
    pub fn node_count(&self) -> u32 {
        self.sections[SEC_NODES as usize].record_count
    }

    #[inline]
    pub fn dep_count(&self) -> u32 {
        self.sections[SEC_DEPS as usize].record_count
    }

    #[inline]
    pub fn engine_count(&self) -> u32 {
        self.sections[SEC_ENGINE_TABLE as usize].record_count
    }

    #[inline]
    pub fn vm_count(&self) -> u32 {
        self.sections[SEC_VM_CODE as usize].record_count
    }

    #[inline]
    pub fn ctx_count(&self) -> u32 {
        self.sections[SEC_CONTEXTS as usize].record_count
    }

    #[inline]
    pub fn step_count(&self) -> u32 {
        self.sections[SEC_STEPS as usize].record_count
    }

    pub fn level(&self, idx: u32) -> Option<LevelRec> {
        if idx >= self.level_count() {
            return None;
        }
        let s = self.section_slice(SEC_LEVELS);
        let o = (idx as usize) * 16;
        Some(LevelRec {
            tag: s[o],
            a: read_u32_le(s, o + 4),
            b: read_u32_le(s, o + 8),
            depth: read_u32_le(s, o + 12),
        })
    }

    pub fn list_elem(&self, idx: u32) -> Option<u32> {
        if idx >= self.list_count() {
            return None;
        }
        let s = self.section_slice(SEC_LISTS);
        Some(read_u32_le(s, (idx as usize) * 4))
    }

    pub fn limb(&self, idx: u32) -> Option<u32> {
        if idx >= self.limb_count() {
            return None;
        }
        let s = self.section_slice(SEC_LIMBS);
        Some(read_u32_le(s, (idx as usize) * 4))
    }

    pub fn bitstring(&self, idx: u32) -> Option<BitStringRec> {
        if idx >= self.bitstring_count() {
            return None;
        }
        let s = self.section_slice(SEC_BITSTRINGS);
        let o = (idx as usize) * 16;
        Some(BitStringRec {
            bit_len: read_u32_le(s, o),
            word_off: read_u32_le(s, o + 4),
            flags: read_u32_le(s, o + 8),
        })
    }

    pub fn dyadic(&self, idx: u32) -> Option<DyadicRec> {
        if idx >= self.dyadic_count() {
            return None;
        }
        let s = self.section_slice(SEC_DYADICS);
        let o = (idx as usize) * 32;
        Some(DyadicRec {
            m_sign: s[o],
            m_limb_off: read_u32_le(s, o + 4),
            m_limb_len: read_u32_le(s, o + 8),
            m_exp: read_i32_le(s, o + 12),
            err_limb_off: read_u32_le(s, o + 16),
            err_limb_len: read_u32_le(s, o + 20),
            err_exp: read_i32_le(s, o + 24),
        })
    }

    pub fn node(&self, idx: u32) -> Option<NodeRec> {
        if idx >= self.node_count() {
            return None;
        }
        let s = self.section_slice(SEC_NODES);
        let o = (idx as usize) * 32;
        Some(NodeRec {
            tag: s[o],
            flags: s[o + 1],
            a: read_u32_le(s, o + 4),
            b: read_u32_le(s, o + 8),
            c: read_u32_le(s, o + 12),
            lbv: read_u32_le(s, o + 16),
            hash_lo: read_u32_le(s, o + 20),
            hash_hi: read_u32_le(s, o + 24),
        })
    }

    pub fn dep(&self, idx: u32) -> Option<DepRec> {
        if idx >= self.dep_count() {
            return None;
        }
        let s = self.section_slice(SEC_DEPS);
        let o = (idx as usize) * 64;
        let mut stmt_digest = [0u8; 32];
        stmt_digest.copy_from_slice(&s[o + 32..o + 64]);
        Some(DepRec {
            kind: s[o],
            flags: s[o + 1],
            num_uparams: read_u16_le(s, o + 2),
            ty_node: read_u32_le(s, o + 4),
            val_node: read_u32_le(s, o + 8),
            spec_off: read_u32_le(s, o + 12),
            spec_len: read_u32_le(s, o + 16),
            aux0: read_u32_le(s, o + 20),
            aux1: read_u32_le(s, o + 24),
            aux2: read_u32_le(s, o + 28),
            stmt_digest,
        })
    }

    pub fn engine(&self, idx: u32) -> Option<EngineRec> {
        if idx >= self.engine_count() {
            return None;
        }
        let s = self.section_slice(SEC_ENGINE_TABLE);
        let o = (idx as usize) * 16;
        Some(EngineRec {
            engine_id: read_u32_le(s, o),
            exact_integer: read_u32_le(s, o + 4),
            max_opcodes: read_u32_le(s, o + 8),
            flags: read_u32_le(s, o + 12),
        })
    }

    pub fn vm_instr(&self, idx: u32) -> Option<VmInstr> {
        if idx >= self.vm_count() {
            return None;
        }
        let s = self.section_slice(SEC_VM_CODE);
        let o = (idx as usize) * 16;
        Some(VmInstr {
            opcode: read_u16_le(s, o),
            flags: read_u16_le(s, o + 2),
            dst: read_u32_le(s, o + 4),
            src0: read_u32_le(s, o + 8),
            src1: read_u32_le(s, o + 12),
        })
    }

    pub fn ctx(&self, idx: u32) -> Option<CtxRec> {
        if idx >= self.ctx_count() {
            return None;
        }
        let s = self.section_slice(SEC_CONTEXTS);
        let o = (idx as usize) * 16;
        Some(CtxRec {
            parent: read_u32_le(s, o),
            ty_node: read_u32_le(s, o + 4),
            val_node: read_u32_le(s, o + 8),
            depth: read_u32_le(s, o + 12),
        })
    }

    pub fn step(&self, idx: u32) -> Option<StepRec> {
        if idx >= self.step_count() {
            return None;
        }
        let s = self.section_slice(SEC_STEPS);
        let o = (idx as usize) * 48;
        let mut r = [0u32; 8];
        for (j, slot) in r.iter_mut().enumerate() {
            *slot = read_u32_le(s, o + 12 + j * 4);
        }
        Some(StepRec {
            kind: s[o],
            rule: s[o + 1],
            flags: read_u16_le(s, o + 2),
            level: read_u32_le(s, o + 4),
            ctx_id: read_u32_le(s, o + 8),
            r,
        })
    }

    fn check_limb_slice(&self, off: u32, len: u32) -> bool {
        if len > self.header.max_limbs {
            return false;
        }
        let Some(end) = off.checked_add(len) else {
            return false;
        };
        if end > self.limb_count() {
            return false;
        }
        if len > 0 {
            matches!(self.limb(end - 1), Some(hi) if hi != 0)
        } else {
            true
        }
    }

    fn check_list_slice(&self, off: u32, len: u32) -> bool {
        match off.checked_add(len) {
            Some(end) => end <= self.list_count(),
            None => false,
        }
    }

    /// Recompute canonical structural statement digest for `DEPS[idx]`.
    pub fn compute_dep_digest(&self, dep: &DepRec) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update_u8(0x02);
        h.update_u8(dep.kind);
        h.update_u8(dep.flags & !DEP_FLAG_IS_LOCAL_DECL);
        h.update_u16_le(dep.num_uparams);
        self.hash_node_structural(&mut h, dep.ty_node);
        if dep.val_node != NONE {
            h.update_u8(1);
            self.hash_node_structural(&mut h, dep.val_node);
        } else {
            h.update_u8(0);
        }
        h.update_u32_le(dep.aux0);
        h.update_u32_le(dep.aux1);
        h.update_u32_le(dep.aux2);
        h.update_u32_le(dep.spec_len);
        for k in 0..dep.spec_len {
            if let Some(w) = self.list_elem(dep.spec_off + k) {
                h.update_u32_le(w);
            }
        }
        h.finalize()
    }

    fn hash_node_structural(&self, h: &mut Sha256, node_id: u32) {
        if let Some(n) = self.node(node_id) {
            h.update_u8(n.tag);
            h.update_u32_le(n.hash_lo);
            h.update_u32_le(n.hash_hi);
        }
    }

    pub fn compute_node_hash64(&self, n: &NodeRec) -> (u32, u32) {
        let mut h = Sha256::new();
        h.update_u8(0x03);
        h.update_u8(n.tag);
        match n.tag {
            NODE_SORT => self.hash_level(&mut h, n.a),
            NODE_BVAR => h.update_u32_le(n.a),
            NODE_CONST => {
                h.update_u32_le(n.a);
                h.update_u32_le(n.c);
                for k in 0..n.c {
                    if let Some(lv) = self.list_elem(n.b + k) {
                        self.hash_level(&mut h, lv);
                    }
                }
            }
            NODE_APP | NODE_LAM | NODE_PI => {
                self.hash_node_structural(&mut h, n.a);
                self.hash_node_structural(&mut h, n.b);
            }
            NODE_LET => {
                self.hash_node_structural(&mut h, n.a);
                self.hash_node_structural(&mut h, n.b);
                self.hash_node_structural(&mut h, n.c);
            }
            NODE_PROJ => {
                h.update_u32_le(n.a);
                h.update_u32_le(n.b);
                self.hash_node_structural(&mut h, n.c);
            }
            NODE_LIT_NAT => {
                h.update_u32_le(n.b);
                for k in 0..n.b {
                    if let Some(w) = self.limb(n.a + k) {
                        h.update_u32_le(w);
                    }
                }
            }
            NODE_LIT_BITSTRING => {
                if let Some(bs) = self.bitstring(n.a) {
                    h.update_u32_le(bs.bit_len);
                    let words = bs.bit_len.div_ceil(32);
                    for k in 0..words {
                        if let Some(w) = self.limb(bs.word_off + k) {
                            h.update_u32_le(w);
                        }
                    }
                }
            }
            NODE_LIT_DYADIC => {
                if let Some(dy) = self.dyadic(n.a) {
                    h.update_u8(dy.m_sign);
                    h.update_u32_le(dy.m_limb_len);
                    for k in 0..dy.m_limb_len {
                        if let Some(w) = self.limb(dy.m_limb_off + k) {
                            h.update_u32_le(w);
                        }
                    }
                    h.update_u32_le(dy.m_exp as u32);
                    h.update_u32_le(dy.err_limb_len);
                    for k in 0..dy.err_limb_len {
                        if let Some(w) = self.limb(dy.err_limb_off + k) {
                            h.update_u32_le(w);
                        }
                    }
                    h.update_u32_le(dy.err_exp as u32);
                }
            }
            _ => {}
        }
        let d = h.finalize();
        (read_u32_le(&d, 0), read_u32_le(&d, 4))
    }

    fn hash_level(&self, h: &mut Sha256, lv_id: u32) {
        if let Some(lv) = self.level(lv_id) {
            h.update_u8(lv.tag);
            h.update_u32_le(lv.a);
            h.update_u32_le(lv.b);
        }
    }

    pub(crate) fn validate_internals(&self) -> Result<(), FormatError> {
        // 1. LEVELS DAG
        let lv_slice = self.section_slice(SEC_LEVELS);
        for i in 0..self.level_count() {
            let o = (i as usize) * 16;
            if lv_slice[o + 1] != 0 || lv_slice[o + 2] != 0 || lv_slice[o + 3] != 0 {
                return Err(FormatError::NonZeroReserved);
            }
            let lv = self.level(i).ok_or(FormatError::BadLevel(i))?;
            let exp_depth = match lv.tag {
                LVL_ZERO => {
                    if lv.a != 0 || lv.b != 0 {
                        return Err(FormatError::BadLevel(i));
                    }
                    0
                }
                LVL_PARAM => {
                    if lv.b != 0 {
                        return Err(FormatError::BadLevel(i));
                    }
                    0
                }
                LVL_SUCC => {
                    if lv.a >= i || lv.b != 0 {
                        return Err(FormatError::BadLevel(i));
                    }
                    self.level(lv.a).ok_or(FormatError::BadLevel(i))?.depth + 1
                }
                LVL_MAX | LVL_IMAX => {
                    if lv.a >= i || lv.b >= i {
                        return Err(FormatError::BadLevel(i));
                    }
                    let da = self.level(lv.a).ok_or(FormatError::BadLevel(i))?.depth;
                    let db = self.level(lv.b).ok_or(FormatError::BadLevel(i))?.depth;
                    da.max(db) + 1
                }
                _ => return Err(FormatError::BadLevel(i)),
            };
            if lv.depth != exp_depth || exp_depth > self.header.level_budget {
                return Err(FormatError::BadLevel(i));
            }
        }

        // 2. BITSTRINGS canonicality & bounds
        let bs_slice = self.section_slice(SEC_BITSTRINGS);
        for i in 0..self.bitstring_count() {
            let o = (i as usize) * 16;
            if read_u32_le(bs_slice, o + 12) != 0 {
                return Err(FormatError::NonZeroReserved);
            }
            let bs = self.bitstring(i).ok_or(FormatError::BadBitString(i))?;
            if bs.flags != 0 {
                return Err(FormatError::BadBitString(i));
            }
            let words = bs.bit_len.div_ceil(32);
            if words > self.header.max_limbs {
                return Err(FormatError::BadBitString(i));
            }
            let Some(end) = bs.word_off.checked_add(words) else {
                return Err(FormatError::BadBitString(i));
            };
            if end > self.limb_count() {
                return Err(FormatError::BadBitString(i));
            }
            let rem = bs.bit_len % 32;
            if rem != 0 && words > 0 {
                let last = self.limb(end - 1).ok_or(FormatError::BadBitString(i))?;
                let mask = (1u32 << rem) - 1;
                if (last & !mask) != 0 {
                    return Err(FormatError::BadBitString(i));
                }
            }
        }

        // 3. DYADICS canonicality & bounds
        let dy_slice = self.section_slice(SEC_DYADICS);
        for i in 0..self.dyadic_count() {
            let o = (i as usize) * 32;
            if dy_slice[o + 1] != 0
                || read_u16_le(dy_slice, o + 2) != 0
                || read_u32_le(dy_slice, o + 28) != 0
            {
                return Err(FormatError::NonZeroReserved);
            }
            let dy = self.dyadic(i).ok_or(FormatError::BadDyadic(i))?;
            if dy.m_sign > 1 {
                return Err(FormatError::BadDyadic(i));
            }
            if dy.m_limb_len == 0 && dy.m_sign != 0 {
                return Err(FormatError::BadDyadic(i)); // forbid -0
            }
            if !self.check_limb_slice(dy.m_limb_off, dy.m_limb_len)
                || !self.check_limb_slice(dy.err_limb_off, dy.err_limb_len)
            {
                return Err(FormatError::BadDyadic(i));
            }
        }

        // 4. NODES DAG + verified LBV + structural hash
        let nd_slice = self.section_slice(SEC_NODES);
        for i in 0..self.node_count() {
            let o = (i as usize) * 32;
            if read_u16_le(nd_slice, o + 2) != 0 || read_u32_le(nd_slice, o + 28) != 0 {
                return Err(FormatError::NonZeroReserved);
            }
            let n = self.node(i).ok_or(FormatError::BadNode(i))?;
            let exp_lbv = match n.tag {
                NODE_SORT => {
                    if n.a >= self.level_count() || n.b != 0 || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    0
                }
                NODE_BVAR => {
                    if n.b != 0 || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    n.a.checked_add(1).ok_or(FormatError::BadNode(i))?
                }
                NODE_CONST => {
                    if n.a >= self.dep_count() || !self.check_list_slice(n.b, n.c) {
                        return Err(FormatError::BadNode(i));
                    }
                    for k in 0..n.c {
                        let lv = self.list_elem(n.b + k).ok_or(FormatError::BadNode(i))?;
                        if lv >= self.level_count() {
                            return Err(FormatError::BadNode(i));
                        }
                    }
                    0
                }
                NODE_APP => {
                    if n.a >= i || n.b >= i || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    let la = self.node(n.a).ok_or(FormatError::BadNode(i))?.lbv;
                    let lb = self.node(n.b).ok_or(FormatError::BadNode(i))?.lbv;
                    la.max(lb)
                }
                NODE_LAM | NODE_PI => {
                    if n.a >= i || n.b >= i || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    let la = self.node(n.a).ok_or(FormatError::BadNode(i))?.lbv;
                    let lb = self.node(n.b).ok_or(FormatError::BadNode(i))?.lbv;
                    la.max(lb.saturating_sub(1))
                }
                NODE_LET => {
                    if n.a >= i || n.b >= i || n.c >= i {
                        return Err(FormatError::BadNode(i));
                    }
                    let la = self.node(n.a).ok_or(FormatError::BadNode(i))?.lbv;
                    let lb = self.node(n.b).ok_or(FormatError::BadNode(i))?.lbv;
                    let lc = self.node(n.c).ok_or(FormatError::BadNode(i))?.lbv;
                    la.max(lb).max(lc.saturating_sub(1))
                }
                NODE_PROJ => {
                    if n.a >= self.dep_count() || n.c >= i {
                        return Err(FormatError::BadNode(i));
                    }
                    self.node(n.c).ok_or(FormatError::BadNode(i))?.lbv
                }
                NODE_LIT_NAT => {
                    if n.c != 0 || !self.check_limb_slice(n.a, n.b) {
                        return Err(FormatError::BadNode(i));
                    }
                    0
                }
                NODE_LIT_BITSTRING => {
                    if n.a >= self.bitstring_count() || n.b != 0 || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    0
                }
                NODE_LIT_DYADIC => {
                    if n.a >= self.dyadic_count() || n.b != 0 || n.c != 0 {
                        return Err(FormatError::BadNode(i));
                    }
                    0
                }
                _ => return Err(FormatError::BadNode(i)),
            };
            if n.lbv != exp_lbv {
                return Err(FormatError::BadLbv(i));
            }
            let (hlo, hhi) = self.compute_node_hash64(&n);
            if n.hash_lo != hlo || n.hash_hi != hhi {
                return Err(FormatError::BadNode(i));
            }
        }

        // 5. DEPS validation + canonical statement digest
        for i in 0..self.dep_count() {
            let d = self.dep(i).ok_or(FormatError::BadDep(i))?;
            if d.kind > DEP_OPAQUE || (d.flags & !DEP_FLAGS_VALID_MASK) != 0 {
                return Err(FormatError::BadDep(i));
            }
            if d.ty_node >= self.node_count() {
                return Err(FormatError::BadDep(i));
            }
            if self.node(d.ty_node).ok_or(FormatError::BadDep(i))?.lbv != 0 {
                return Err(FormatError::BadDep(i));
            }
            if d.val_node != NONE {
                if d.val_node >= self.node_count() {
                    return Err(FormatError::BadDep(i));
                }
                if self.node(d.val_node).ok_or(FormatError::BadDep(i))?.lbv != 0 {
                    return Err(FormatError::BadDep(i));
                }
            }
            if !self.check_list_slice(d.spec_off, d.spec_len) {
                return Err(FormatError::BadDep(i));
            }
            self.check_dep_dag_and_uparams(i, &d, d.ty_node)?;
            if d.val_node != NONE {
                self.check_dep_dag_and_uparams(i, &d, d.val_node)?;
            }
            if self.compute_dep_digest(&d) != d.stmt_digest {
                return Err(FormatError::DepDigestMismatch(i));
            }
        }

        // 6. ENGINE_TABLE (structural ban on floating-point engines!)
        for i in 0..self.engine_count() {
            let e = self.engine(i).ok_or(FormatError::ForbiddenEngine(i))?;
            if e.engine_id == 0 || e.exact_integer != 1 || e.flags != 0 {
                return Err(FormatError::ForbiddenEngine(i));
            }
        }

        // 7. VM_CODE basic bounds
        for i in 0..self.vm_count() {
            let ins = self.vm_instr(i).ok_or(FormatError::BadVmInstr(i))?;
            if ins.flags != 0 {
                return Err(FormatError::BadVmInstr(i));
            }
        }

        // 8. CONTEXTS DAG
        for i in 0..self.ctx_count() {
            let c = self.ctx(i).ok_or(FormatError::BadContext(i))?;
            if c.ty_node >= self.node_count() {
                return Err(FormatError::BadContext(i));
            }
            if c.val_node != NONE && c.val_node >= self.node_count() {
                return Err(FormatError::BadContext(i));
            }
            let exp_depth = if c.parent == NONE {
                1
            } else {
                if c.parent >= i {
                    return Err(FormatError::BadContext(i));
                }
                self.ctx(c.parent).ok_or(FormatError::BadContext(i))?.depth + 1
            };
            if c.depth != exp_depth || exp_depth > self.header.max_ctx_depth {
                return Err(FormatError::BadContext(i));
            }
        }

        // 9. STEPS basic reserved-zero & context bounds
        let st_slice = self.section_slice(SEC_STEPS);
        for i in 0..self.step_count() {
            let o = (i as usize) * 48;
            if read_u32_le(st_slice, o + 44) != 0 {
                return Err(FormatError::NonZeroReserved);
            }
            let st = self.step(i).ok_or(FormatError::BadStepOrder(i))?;
            if st.ctx_id != NONE && st.ctx_id >= self.ctx_count() {
                return Err(FormatError::BadStepOrder(i));
            }
        }

        Ok(())
    }

    fn check_dep_dag_and_uparams(
        &self,
        dep_id: u32,
        d: &DepRec,
        root_node: u32,
    ) -> Result<(), FormatError> {
        let mut vis_nodes = [0u64; 64];
        let mut vis_levels = [0u64; 16];
        self.check_node_dag_and_uparams(
            dep_id,
            d,
            root_node,
            0,
            &mut vis_nodes,
            &mut vis_levels,
        )
    }

    fn check_node_dag_and_uparams(
        &self,
        dep_id: u32,
        d: &DepRec,
        node_id: u32,
        depth: u32,
        vis_nodes: &mut [u64; 64],
        vis_levels: &mut [u64; 16],
    ) -> Result<(), FormatError> {
        if depth > 512 {
            return Err(FormatError::BadDep(dep_id));
        }
        if (node_id as usize) < 4096 {
            let word = (node_id >> 6) as usize;
            let bit = 1u64 << (node_id & 63);
            if (vis_nodes[word] & bit) != 0 {
                return Ok(());
            }
            vis_nodes[word] |= bit;
        }
        let n = self.node(node_id).ok_or(FormatError::BadDep(dep_id))?;
        match n.tag {
            NODE_SORT => {
                self.check_level_uparams(dep_id, d.num_uparams, n.a, 0, vis_levels)?;
            }
            NODE_CONST => {
                let self_ind_ok =
                    (d.kind == DEP_CTOR || d.kind == DEP_REC) && n.a == d.aux0;
                if n.a >= dep_id && !self_ind_ok {
                    return Err(FormatError::BadDep(dep_id));
                }
                for k in 0..n.c {
                    let lv_id = self
                        .list_elem(n.b + k)
                        .ok_or(FormatError::BadDep(dep_id))?;
                    self.check_level_uparams(dep_id, d.num_uparams, lv_id, 0, vis_levels)?;
                }
            }
            NODE_APP | NODE_LAM | NODE_PI => {
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.a,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.b,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
            }
            NODE_LET => {
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.a,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.b,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.c,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
            }
            NODE_PROJ => {
                let self_ind_ok =
                    (d.kind == DEP_CTOR || d.kind == DEP_REC) && n.a == d.aux0;
                if n.a >= dep_id && !self_ind_ok {
                    return Err(FormatError::BadDep(dep_id));
                }
                self.check_node_dag_and_uparams(
                    dep_id,
                    d,
                    n.c,
                    depth + 1,
                    vis_nodes,
                    vis_levels,
                )?;
            }
            _ => {}
        }
        Ok(())
    }

    fn check_level_uparams(
        &self,
        dep_id: u32,
        num_uparams: u16,
        lv_id: u32,
        depth: u32,
        vis_levels: &mut [u64; 16],
    ) -> Result<(), FormatError> {
        if depth > 512 {
            return Err(FormatError::BadDep(dep_id));
        }
        if (lv_id as usize) < 1024 {
            let word = (lv_id >> 6) as usize;
            let bit = 1u64 << (lv_id & 63);
            if (vis_levels[word] & bit) != 0 {
                return Ok(());
            }
            vis_levels[word] |= bit;
        }
        let lv = self.level(lv_id).ok_or(FormatError::BadDep(dep_id))?;
        match lv.tag {
            LVL_ZERO => Ok(()),
            LVL_PARAM => {
                if lv.a >= num_uparams as u32 {
                    Err(FormatError::BadDep(dep_id))
                } else {
                    Ok(())
                }
            }
            LVL_SUCC => self.check_level_uparams(dep_id, num_uparams, lv.a, depth + 1, vis_levels),
            LVL_MAX | LVL_IMAX => {
                self.check_level_uparams(dep_id, num_uparams, lv.a, depth + 1, vis_levels)?;
                self.check_level_uparams(dep_id, num_uparams, lv.b, depth + 1, vis_levels)
            }
            _ => Err(FormatError::BadDep(dep_id)),
        }
    }
}
