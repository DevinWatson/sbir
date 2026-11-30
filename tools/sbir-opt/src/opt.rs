use std::collections::{HashMap, HashSet};

use sbir_format::{
    read_u32_le, DepRec, DyadicRec, NodeRec, SbirBuilder, SbirView, Sha256, StepRec,
    C_CONG_APP, C_CONG_LAM, C_CONG_PI, C_CONG_PROJ, C_EVAL, C_PROOF_IRREL, C_REFL, C_SORT_EQ,
    C_SYM, C_TRANS, C_WHNF, DEP_CTOR, DEP_FLAG_IS_LOCAL_DECL, DEP_INDUCTIVE, DEP_REC,
    FormatError, KIND_CONV, KIND_DECL, KIND_EVAL, KIND_SUBST, KIND_TYPING, KIND_WHNF, LVL_IMAX,
    LVL_MAX, LVL_PARAM, LVL_SUCC, LVL_ZERO, NODE_APP, NODE_BVAR, NODE_CONST, NODE_LAM, NODE_LET,
    NODE_LIT_BITSTRING, NODE_LIT_DYADIC, NODE_LIT_NAT, NODE_PI, NODE_PROJ, NODE_SORT, NONE,
    S_INST, S_LEVEL_INST, T_APP, T_BVAR, T_CONST, T_CONV, T_LAM, T_LET, T_LIT_BITSTRING,
    T_LIT_DYADIC, T_LIT_NAT, T_PI, T_PROJ_PROOF, T_PROJ_TYPE, T_SORT, VM_LOAD_BS, VM_LOAD_DYADIC,
    VM_LOAD_NAT, VM_LOAD_NEG_INT, W_BETA, W_DELTA, W_IOTA_IDX, W_IOTA_PLAIN, W_NAT_OP,
    W_PROJ_RED, W_QUOT_RED, W_ZETA,
};

#[derive(Debug, Clone)]
pub struct OptStats {
    pub in_bytes: usize,
    pub out_bytes: usize,
    pub saved_bytes: isize,
    pub in_nodes: u32,
    pub out_nodes: u32,
    pub in_steps: u32,
    pub out_steps: u32,
}

impl OptStats {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"in_bytes\":{},\"out_bytes\":{},\"saved_bytes\":{},\"in_nodes\":{},\"out_nodes\":{},\"in_steps\":{},\"out_steps\":{}}}",
            self.in_bytes,
            self.out_bytes,
            self.saved_bytes,
            self.in_nodes,
            self.out_nodes,
            self.in_steps,
            self.out_steps
        )
    }
}

#[derive(Debug)]
pub enum OptError {
    Format(FormatError),
    InvalidRef(&'static str, u32),
}

impl From<FormatError> for OptError {
    fn from(e: FormatError) -> Self {
        OptError::Format(e)
    }
}

impl std::fmt::Display for OptError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OptError::Format(e) => write!(f, "SBIR format error: {:?}", e),
            OptError::InvalidRef(what, idx) => write!(f, "invalid {} reference {}", what, idx),
        }
    }
}

impl std::error::Error for OptError {}

pub fn optimize_sbir(bytes: &[u8]) -> Result<(Vec<u8>, OptStats), OptError> {
    let view = SbirView::parse(bytes)?;
    let in_bytes = bytes.len();
    let in_nodes = view.node_count();
    let in_steps = view.step_count();

    let steps: Vec<StepRec> = (0..in_steps)
        .map(|i| view.step(i).ok_or(OptError::InvalidRef("step", i)))
        .collect::<Result<_, _>>()?;

    // Pass 1: Conversion-chain compaction (collapse duplicate C_REFL and identity C_SYM / C_TRANS)
    let mut step_alias: Vec<u32> = (0..in_steps).collect();
    let mut refl_seen: HashMap<(u32, u32), (u32, u32)> = HashMap::new(); // (ctx_id, node) -> (step_id, level)

    for i in 0..in_steps {
        let st = steps[i as usize];
        if st.kind == KIND_CONV {
            match st.rule {
                C_REFL if st.r[0] == st.r[1] => {
                    let key = (st.ctx_id, st.r[0]);
                    if let Some(&(prev_id, prev_lvl)) = refl_seen.get(&key) {
                        if prev_lvl <= st.level {
                            step_alias[i as usize] = prev_id;
                        } else {
                            refl_seen.insert(key, (i, st.level));
                        }
                    } else {
                        refl_seen.insert(key, (i, st.level));
                    }
                }
                C_SYM => {
                    let p = step_alias[st.r[2] as usize];
                    let ps = steps[p as usize];
                    if ps.kind == KIND_CONV
                        && ps.rule == C_REFL
                        && ps.ctx_id == st.ctx_id
                        && st.r[0] == st.r[1]
                    {
                        step_alias[i as usize] = p;
                    }
                }
                C_TRANS => {
                    let p1 = step_alias[st.r[2] as usize];
                    let p2 = step_alias[st.r[3] as usize];
                    let s1 = steps[p1 as usize];
                    let s2 = steps[p2 as usize];
                    if s1.kind == KIND_CONV
                        && s1.rule == C_REFL
                        && s2.ctx_id == st.ctx_id
                        && s2.r[0] == st.r[0]
                        && s2.r[1] == st.r[1]
                    {
                        step_alias[i as usize] = p2;
                    } else if s2.kind == KIND_CONV
                        && s2.rule == C_REFL
                        && s1.ctx_id == st.ctx_id
                        && s1.r[0] == st.r[0]
                        && s1.r[1] == st.r[1]
                    {
                        step_alias[i as usize] = p1;
                    }
                }
                _ => {}
            }
        }
    }

    // Pass 2: Exact transitive closure (DCE) from root steps
    let mut reach_step = vec![false; in_steps as usize];
    let mut reach_ctx = vec![false; view.ctx_count() as usize];
    let mut reach_dep = vec![false; view.dep_count() as usize];
    let mut reach_node = vec![false; in_nodes as usize];
    let mut reach_level = vec![false; view.level_count() as usize];
    let mut reach_bs = vec![false; view.bitstring_count() as usize];
    let mut reach_dy = vec![false; view.dyadic_count() as usize];
    let mut used_engines: HashSet<u32> = HashSet::new();

    let mut step_wl: Vec<u32> = Vec::new();
    let mut ctx_wl: Vec<u32> = Vec::new();
    let mut dep_wl: Vec<u32> = Vec::new();
    let mut node_wl: Vec<u32> = Vec::new();
    let mut level_wl: Vec<u32> = Vec::new();
    let mut bs_wl: Vec<u32> = Vec::new();
    let mut dy_wl: Vec<u32> = Vec::new();

    let mark_step = |id: u32,
                     alias: &[u32],
                     reach: &mut [bool],
                     wl: &mut Vec<u32>|
     -> Result<(), OptError> {
        let canon = *alias
            .get(id as usize)
            .ok_or(OptError::InvalidRef("step", id))?;
        if !reach[canon as usize] {
            reach[canon as usize] = true;
            wl.push(canon);
        }
        Ok(())
    };
    let mark_ctx = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        if id != NONE {
            let r = reach
                .get_mut(id as usize)
                .ok_or(OptError::InvalidRef("ctx", id))?;
            if !*r {
                *r = true;
                wl.push(id);
            }
        }
        Ok(())
    };
    let mark_dep = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        let r = reach
            .get_mut(id as usize)
            .ok_or(OptError::InvalidRef("dep", id))?;
        if !*r {
            *r = true;
            wl.push(id);
        }
        Ok(())
    };
    let mark_node = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        if id != NONE {
            let r = reach
                .get_mut(id as usize)
                .ok_or(OptError::InvalidRef("node", id))?;
            if !*r {
                *r = true;
                wl.push(id);
            }
        }
        Ok(())
    };
    let mark_level = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        let r = reach
            .get_mut(id as usize)
            .ok_or(OptError::InvalidRef("level", id))?;
        if !*r {
            *r = true;
            wl.push(id);
        }
        Ok(())
    };
    let mark_bs = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        let r = reach
            .get_mut(id as usize)
            .ok_or(OptError::InvalidRef("bitstring", id))?;
        if !*r {
            *r = true;
            wl.push(id);
        }
        Ok(())
    };
    let mark_dy = |id: u32, reach: &mut [bool], wl: &mut Vec<u32>| -> Result<(), OptError> {
        let r = reach
            .get_mut(id as usize)
            .ok_or(OptError::InvalidRef("dyadic", id))?;
        if !*r {
            *r = true;
            wl.push(id);
        }
        Ok(())
    };

    // Root steps: all KIND_DECL steps; if none exist, all KIND_EVAL steps + last step.
    let mut has_decl = false;
    for (i, st) in steps.iter().enumerate() {
        if st.kind == KIND_DECL {
            has_decl = true;
            mark_step(i as u32, &step_alias, &mut reach_step, &mut step_wl)?;
        }
    }
    if !has_decl && in_steps > 0 {
        for (i, st) in steps.iter().enumerate() {
            if st.kind == KIND_EVAL {
                mark_step(i as u32, &step_alias, &mut reach_step, &mut step_wl)?;
            }
        }
        mark_step(in_steps - 1, &step_alias, &mut reach_step, &mut step_wl)?;
    } else if in_steps == 0 {
        for d in 0..view.dep_count() {
            mark_dep(d, &mut reach_dep, &mut dep_wl)?;
        }
    }

    while !step_wl.is_empty()
        || !ctx_wl.is_empty()
        || !dep_wl.is_empty()
        || !node_wl.is_empty()
        || !level_wl.is_empty()
        || !bs_wl.is_empty()
        || !dy_wl.is_empty()
    {
        while let Some(sid) = step_wl.pop() {
            let st = steps[sid as usize];
            mark_ctx(st.ctx_id, &mut reach_ctx, &mut ctx_wl)?;
            match st.kind {
                KIND_TYPING => {
                    mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                    mark_node(st.r[1], &mut reach_node, &mut node_wl)?;
                    match st.rule {
                        T_SORT | T_BVAR | T_LIT_NAT | T_LIT_BITSTRING | T_LIT_DYADIC => {}
                        T_CONST => {
                            if st.r[2] != NONE {
                                mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        T_APP => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[3], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[4], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        T_LAM | T_PI => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[3], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        T_LET => {
                            for j in 2..=5 {
                                mark_step(st.r[j], &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        T_CONV => {
                            for j in 2..=4 {
                                mark_step(st.r[j], &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        T_PROJ_TYPE => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        T_PROJ_PROOF => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[3], &step_alias, &mut reach_step, &mut step_wl)?;
                            for k in 0..st.r[5] {
                                let ps = view
                                    .list_elem(st.r[4] + k)
                                    .ok_or(OptError::InvalidRef("list", st.r[4] + k))?;
                                mark_step(ps, &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        _ => {}
                    }
                }
                KIND_WHNF => {
                    mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                    mark_node(st.r[1], &mut reach_node, &mut node_wl)?;
                    match st.rule {
                        W_BETA | W_ZETA => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        W_DELTA => {
                            if st.r[2] != NONE && st.r[2] < in_steps {
                                mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        W_PROJ_RED | W_QUOT_RED | W_NAT_OP => {}
                        W_IOTA_PLAIN => {
                            mark_dep(st.r[3], &mut reach_dep, &mut dep_wl)?;
                        }
                        W_IOTA_IDX => {
                            mark_dep(st.r[3], &mut reach_dep, &mut dep_wl)?;
                            mark_node(st.r[4], &mut reach_node, &mut node_wl)?;
                            for k in 0..st.r[6] {
                                let ps = view
                                    .list_elem(st.r[5] + k)
                                    .ok_or(OptError::InvalidRef("list", st.r[5] + k))?;
                                mark_step(ps, &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                            if st.r[7] != NONE {
                                mark_step(st.r[7], &step_alias, &mut reach_step, &mut step_wl)?;
                            }
                        }
                        _ => {}
                    }
                }
                KIND_CONV => {
                    mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                    mark_node(st.r[1], &mut reach_node, &mut node_wl)?;
                    match st.rule {
                        C_REFL | C_SORT_EQ => {}
                        C_SYM | C_WHNF | C_CONG_PROJ | C_EVAL => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        C_TRANS | C_CONG_APP | C_CONG_LAM | C_CONG_PI => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[3], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        C_PROOF_IRREL => {
                            mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[3], &step_alias, &mut reach_step, &mut step_wl)?;
                            mark_step(st.r[4], &step_alias, &mut reach_step, &mut step_wl)?;
                        }
                        _ => {}
                    }
                }
                KIND_SUBST => match st.rule {
                    S_INST => {
                        mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                        mark_node(st.r[1], &mut reach_node, &mut node_wl)?;
                        mark_node(st.r[2], &mut reach_node, &mut node_wl)?;
                    }
                    S_LEVEL_INST => {
                        mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                        for k in 0..st.r[2] {
                            let lv = view
                                .list_elem(st.r[1] + k)
                                .ok_or(OptError::InvalidRef("list", st.r[1] + k))?;
                            mark_level(lv, &mut reach_level, &mut level_wl)?;
                        }
                        mark_node(st.r[3], &mut reach_node, &mut node_wl)?;
                    }
                    _ => {}
                },
                KIND_EVAL => {
                    mark_node(st.r[0], &mut reach_node, &mut node_wl)?;
                    mark_node(st.r[1], &mut reach_node, &mut node_wl)?;
                    used_engines.insert(st.r[2]);
                    let pc_start = st.r[3];
                    let pc_len = st.r[4];
                    for pc in pc_start..pc_start + pc_len {
                        let ins = view
                            .vm_instr(pc)
                            .ok_or(OptError::InvalidRef("vm_instr", pc))?;
                        match ins.opcode {
                            VM_LOAD_BS => mark_bs(ins.src0, &mut reach_bs, &mut bs_wl)?,
                            VM_LOAD_DYADIC => mark_dy(ins.src0, &mut reach_dy, &mut dy_wl)?,
                            _ => {}
                        }
                    }
                }
                KIND_DECL => {
                    mark_dep(st.r[0], &mut reach_dep, &mut dep_wl)?;
                    mark_step(st.r[1], &step_alias, &mut reach_step, &mut step_wl)?;
                    let dep = view
                        .dep(st.r[0])
                        .ok_or(OptError::InvalidRef("dep", st.r[0]))?;
                    if dep.val_node != NONE {
                        mark_step(st.r[2], &step_alias, &mut reach_step, &mut step_wl)?;
                    }
                }
                _ => {}
            }
        }

        while let Some(cid) = ctx_wl.pop() {
            let c = view.ctx(cid).ok_or(OptError::InvalidRef("ctx", cid))?;
            mark_ctx(c.parent, &mut reach_ctx, &mut ctx_wl)?;
            mark_node(c.ty_node, &mut reach_node, &mut node_wl)?;
            mark_node(c.val_node, &mut reach_node, &mut node_wl)?;
        }

        while let Some(did) = dep_wl.pop() {
            let d = view.dep(did).ok_or(OptError::InvalidRef("dep", did))?;
            mark_node(d.ty_node, &mut reach_node, &mut node_wl)?;
            mark_node(d.val_node, &mut reach_node, &mut node_wl)?;
            match d.kind {
                DEP_INDUCTIVE => {
                    for k in 0..d.spec_len {
                        let ctor_id = view
                            .list_elem(d.spec_off + k)
                            .ok_or(OptError::InvalidRef("list", d.spec_off + k))?;
                        mark_dep(ctor_id, &mut reach_dep, &mut dep_wl)?;
                    }
                }
                DEP_CTOR | DEP_REC => {
                    mark_dep(d.aux0, &mut reach_dep, &mut dep_wl)?;
                }
                _ => {}
            }
        }

        while let Some(nid) = node_wl.pop() {
            let n = view.node(nid).ok_or(OptError::InvalidRef("node", nid))?;
            match n.tag {
                NODE_SORT => mark_level(n.a, &mut reach_level, &mut level_wl)?,
                NODE_BVAR | NODE_LIT_NAT => {}
                NODE_CONST => {
                    mark_dep(n.a, &mut reach_dep, &mut dep_wl)?;
                    for k in 0..n.c {
                        let lv = view
                            .list_elem(n.b + k)
                            .ok_or(OptError::InvalidRef("list", n.b + k))?;
                        mark_level(lv, &mut reach_level, &mut level_wl)?;
                    }
                }
                NODE_APP | NODE_LAM | NODE_PI => {
                    mark_node(n.a, &mut reach_node, &mut node_wl)?;
                    mark_node(n.b, &mut reach_node, &mut node_wl)?;
                }
                NODE_LET => {
                    mark_node(n.a, &mut reach_node, &mut node_wl)?;
                    mark_node(n.b, &mut reach_node, &mut node_wl)?;
                    mark_node(n.c, &mut reach_node, &mut node_wl)?;
                }
                NODE_PROJ => {
                    mark_dep(n.a, &mut reach_dep, &mut dep_wl)?;
                    mark_node(n.c, &mut reach_node, &mut node_wl)?;
                }
                NODE_LIT_BITSTRING => mark_bs(n.a, &mut reach_bs, &mut bs_wl)?,
                NODE_LIT_DYADIC => mark_dy(n.a, &mut reach_dy, &mut dy_wl)?,
                _ => {}
            }
        }

        while let Some(lid) = level_wl.pop() {
            let lv = view.level(lid).ok_or(OptError::InvalidRef("level", lid))?;
            match lv.tag {
                LVL_SUCC => mark_level(lv.a, &mut reach_level, &mut level_wl)?,
                LVL_MAX | LVL_IMAX => {
                    mark_level(lv.a, &mut reach_level, &mut level_wl)?;
                    mark_level(lv.b, &mut reach_level, &mut level_wl)?;
                }
                _ => {}
            }
        }

        bs_wl.clear();
        dy_wl.clear();
    }

    // Pass 3: Canonical hash-consed emission
    let mut b = SbirBuilder::new();
    b.flags = view.header.flags;
    b.step_budget = view.header.step_budget;
    b.max_limbs = view.header.max_limbs;
    b.level_budget = view.header.level_budget;
    b.max_ctx_depth = view.header.max_ctx_depth;
    b.decl_digest = view.header.decl_digest;

    let mut limb_intern: HashMap<Vec<u32>, u32> = HashMap::new();
    let mut list_intern: HashMap<Vec<u32>, u32> = HashMap::new();

    // 3.1 LEVELS
    let mut level_map = vec![NONE; view.level_count() as usize];
    let mut level_dedup: HashMap<(u8, u32, u32), u32> = HashMap::new();
    for i in 0..view.level_count() {
        if !reach_level[i as usize] {
            continue;
        }
        let lv = view.level(i).unwrap();
        let (na, nb) = match lv.tag {
            LVL_ZERO | LVL_PARAM => (lv.a, lv.b),
            LVL_SUCC => (level_map[lv.a as usize], 0),
            LVL_MAX | LVL_IMAX => (level_map[lv.a as usize], level_map[lv.b as usize]),
            _ => (lv.a, lv.b),
        };
        let key = (lv.tag, na, nb);
        let new_id = if let Some(&id) = level_dedup.get(&key) {
            id
        } else {
            let id = match lv.tag {
                LVL_ZERO => b.add_level_zero(),
                LVL_PARAM => b.add_level_param(na),
                LVL_SUCC => b.add_level_succ(na),
                LVL_MAX => b.add_level_max(na, nb),
                LVL_IMAX => b.add_level_imax(na, nb),
                _ => unreachable!(),
            };
            level_dedup.insert(key, id);
            id
        };
        level_map[i as usize] = new_id;
    }

    // 3.2 BITSTRINGS
    let mut bs_map = vec![NONE; view.bitstring_count() as usize];
    let mut bs_dedup: HashMap<(u32, Vec<u32>, u32), u32> = HashMap::new();
    for i in 0..view.bitstring_count() {
        if !reach_bs[i as usize] {
            continue;
        }
        let bs = view.bitstring(i).unwrap();
        let words_len = bs.bit_len.div_ceil(32);
        let words: Vec<u32> = (0..words_len)
            .map(|k| view.limb(bs.word_off + k).unwrap())
            .collect();
        let key = (bs.bit_len, words.clone(), bs.flags);
        let new_id = if let Some(&id) = bs_dedup.get(&key) {
            id
        } else {
            let (off, _) = intern_slice(&mut b.limbs, &mut limb_intern, &words);
            let id = b.bitstrings.len() as u32;
            b.bitstrings.push(sbir_format::BitStringRec {
                bit_len: bs.bit_len,
                word_off: off,
                flags: bs.flags,
            });
            bs_dedup.insert(key, id);
            id
        };
        bs_map[i as usize] = new_id;
    }

    // 3.3 DYADICS
    let mut dy_map = vec![NONE; view.dyadic_count() as usize];
    let mut dy_dedup: HashMap<(u8, Vec<u32>, i32, Vec<u32>, i32), u32> = HashMap::new();
    for i in 0..view.dyadic_count() {
        if !reach_dy[i as usize] {
            continue;
        }
        let dy = view.dyadic(i).unwrap();
        let m_words: Vec<u32> = (0..dy.m_limb_len)
            .map(|k| view.limb(dy.m_limb_off + k).unwrap())
            .collect();
        let err_words: Vec<u32> = (0..dy.err_limb_len)
            .map(|k| view.limb(dy.err_limb_off + k).unwrap())
            .collect();
        let key = (dy.m_sign, m_words.clone(), dy.m_exp, err_words.clone(), dy.err_exp);
        let new_id = if let Some(&id) = dy_dedup.get(&key) {
            id
        } else {
            let (m_off, m_len) = intern_slice(&mut b.limbs, &mut limb_intern, &m_words);
            let (e_off, e_len) = intern_slice(&mut b.limbs, &mut limb_intern, &err_words);
            let id = b.dyadics.len() as u32;
            b.dyadics.push(DyadicRec {
                m_sign: dy.m_sign,
                m_limb_off: m_off,
                m_limb_len: m_len,
                m_exp: dy.m_exp,
                err_limb_off: e_off,
                err_limb_len: e_len,
                err_exp: dy.err_exp,
            });
            dy_dedup.insert(key, id);
            id
        };
        dy_map[i as usize] = new_id;
    }

    // 3.4 Assign dep_map in relative order before emitting NODES
    let mut dep_map = vec![NONE; view.dep_count() as usize];
    let mut next_dep = 0u32;
    for i in 0..view.dep_count() {
        if reach_dep[i as usize] {
            dep_map[i as usize] = next_dep;
            next_dep += 1;
        }
    }

    // 3.5 NODES (hash-consed & deduplicated)
    let mut node_map = vec![NONE; in_nodes as usize];
    let mut node_dedup: HashMap<(u8, u8, u32, u32, u32), u32> = HashMap::new();
    for i in 0..in_nodes {
        if !reach_node[i as usize] {
            continue;
        }
        let n = view.node(i).unwrap();
        let (na, nb, nc, lbv) = match n.tag {
            NODE_SORT => (level_map[n.a as usize], 0, 0, 0),
            NODE_BVAR => (n.a, 0, 0, n.a + 1),
            NODE_CONST => {
                let lvs: Vec<u32> = (0..n.c)
                    .map(|k| level_map[view.list_elem(n.b + k).unwrap() as usize])
                    .collect();
                let (off, len) = intern_slice(&mut b.lists, &mut list_intern, &lvs);
                (dep_map[n.a as usize], off, len, 0)
            }
            NODE_APP => {
                let a = node_map[n.a as usize];
                let bb = node_map[n.b as usize];
                let lbv = b.nodes[a as usize].lbv.max(b.nodes[bb as usize].lbv);
                (a, bb, 0, lbv)
            }
            NODE_LAM | NODE_PI => {
                let a = node_map[n.a as usize];
                let bb = node_map[n.b as usize];
                let lbv = b.nodes[a as usize]
                    .lbv
                    .max(b.nodes[bb as usize].lbv.saturating_sub(1));
                (a, bb, 0, lbv)
            }
            NODE_LET => {
                let a = node_map[n.a as usize];
                let bb = node_map[n.b as usize];
                let c = node_map[n.c as usize];
                let lbv = b.nodes[a as usize]
                    .lbv
                    .max(b.nodes[bb as usize].lbv)
                    .max(b.nodes[c as usize].lbv.saturating_sub(1));
                (a, bb, c, lbv)
            }
            NODE_PROJ => {
                let c = node_map[n.c as usize];
                let lbv = b.nodes[c as usize].lbv;
                (dep_map[n.a as usize], n.b, c, lbv)
            }
            NODE_LIT_NAT => {
                let words: Vec<u32> = (0..n.b)
                    .map(|k| view.limb(n.a + k).unwrap())
                    .collect();
                let (off, len) = intern_slice(&mut b.limbs, &mut limb_intern, &words);
                (off, len, 0, 0)
            }
            NODE_LIT_BITSTRING => (bs_map[n.a as usize], 0, 0, 0),
            NODE_LIT_DYADIC => (dy_map[n.a as usize], 0, 0, 0),
            _ => (n.a, n.b, n.c, n.lbv),
        };
        let key = (n.tag, n.flags, na, nb, nc);
        let new_id = if let Some(&id) = node_dedup.get(&key) {
            id
        } else {
            let (hlo, hhi) = compute_node_hash(&b, n.tag, na, nb, nc);
            let id = b.nodes.len() as u32;
            b.nodes.push(NodeRec {
                tag: n.tag,
                flags: n.flags,
                a: na,
                b: nb,
                c: nc,
                lbv,
                hash_lo: hlo,
                hash_hi: hhi,
            });
            node_dedup.insert(key, id);
            id
        };
        node_map[i as usize] = new_id;
    }

    // 3.6 DEPS
    for i in 0..view.dep_count() {
        if !reach_dep[i as usize] {
            continue;
        }
        let d = view.dep(i).unwrap();
        let ty_node = node_map[d.ty_node as usize];
        let val_node = if d.val_node == NONE {
            NONE
        } else {
            node_map[d.val_node as usize]
        };
        let spec: Vec<u32> = (0..d.spec_len)
            .map(|k| {
                let raw = view.list_elem(d.spec_off + k).unwrap();
                if d.kind == DEP_INDUCTIVE {
                    dep_map[raw as usize]
                } else {
                    raw
                }
            })
            .collect();
        let (spec_off, spec_len) = intern_slice(&mut b.lists, &mut list_intern, &spec);
        let aux0 = match d.kind {
            DEP_CTOR | DEP_REC => dep_map[d.aux0 as usize],
            _ => d.aux0,
        };
        let stmt_digest = compute_dep_digest(
            &b,
            d.kind,
            d.flags,
            d.num_uparams,
            ty_node,
            val_node,
            &spec,
            aux0,
            d.aux1,
            d.aux2,
        );
        b.deps.push(DepRec {
            kind: d.kind,
            flags: d.flags,
            num_uparams: d.num_uparams,
            ty_node,
            val_node,
            spec_off,
            spec_len,
            aux0,
            aux1: d.aux1,
            aux2: d.aux2,
            stmt_digest,
        });
    }

    // 3.7 ENGINE_TABLE
    for i in 0..view.engine_count() {
        let e = view.engine(i).unwrap();
        if used_engines.contains(&e.engine_id) {
            b.engines.push(e);
        }
    }

    // 3.8 CONTEXTS (deduplicated)
    let mut ctx_map = vec![NONE; view.ctx_count() as usize];
    let mut ctx_dedup: HashMap<(u32, u32, u32), u32> = HashMap::new();
    for i in 0..view.ctx_count() {
        if !reach_ctx[i as usize] {
            continue;
        }
        let c = view.ctx(i).unwrap();
        let parent = if c.parent == NONE {
            NONE
        } else {
            ctx_map[c.parent as usize]
        };
        let ty_node = node_map[c.ty_node as usize];
        let val_node = if c.val_node == NONE {
            NONE
        } else {
            node_map[c.val_node as usize]
        };
        let key = (parent, ty_node, val_node);
        let new_id = if let Some(&id) = ctx_dedup.get(&key) {
            id
        } else {
            let id = b.add_ctx(parent, ty_node, val_node);
            ctx_dedup.insert(key, id);
            id
        };
        ctx_map[i as usize] = new_id;
    }

    // 3.9 STEPS & VM_CODE
    let mut step_map = vec![NONE; in_steps as usize];
    let mut vm_dedup: HashMap<Vec<(u16, u16, u32, u32, u32)>, u32> = HashMap::new();
    for i in 0..in_steps {
        if !reach_step[i as usize] {
            continue;
        }
        let st = steps[i as usize];
        let ctx_id = if st.ctx_id == NONE {
            NONE
        } else {
            ctx_map[st.ctx_id as usize]
        };
        let map_step = |old: u32| -> u32 {
            let canon = step_alias[old as usize];
            step_map[canon as usize]
        };
        let mut r = st.r;
        match st.kind {
            KIND_TYPING => {
                r[0] = node_map[r[0] as usize];
                r[1] = node_map[r[1] as usize];
                match st.rule {
                    T_CONST => {
                        if r[2] != NONE {
                            r[2] = map_step(r[2]);
                        }
                    }
                    T_APP => {
                        r[2] = map_step(r[2]);
                        r[3] = map_step(r[3]);
                        r[4] = map_step(r[4]);
                    }
                    T_LAM | T_PI => {
                        r[2] = map_step(r[2]);
                        r[3] = map_step(r[3]);
                    }
                    T_LET => {
                        for j in 2..=5 {
                            r[j] = map_step(r[j]);
                        }
                    }
                    T_CONV => {
                        for j in 2..=4 {
                            r[j] = map_step(r[j]);
                        }
                    }
                    T_PROJ_TYPE => {
                        r[2] = map_step(r[2]);
                    }
                    T_PROJ_PROOF => {
                        r[2] = map_step(r[2]);
                        r[3] = map_step(r[3]);
                        let prems: Vec<u32> = (0..r[5])
                            .map(|k| map_step(view.list_elem(r[4] + k).unwrap()))
                            .collect();
                        let (off, len) = intern_slice(&mut b.lists, &mut list_intern, &prems);
                        r[4] = off;
                        r[5] = len;
                    }
                    _ => {}
                }
            }
            KIND_WHNF => {
                r[0] = node_map[r[0] as usize];
                r[1] = node_map[r[1] as usize];
                match st.rule {
                    W_BETA | W_ZETA => {
                        r[2] = map_step(r[2]);
                    }
                    W_DELTA => {
                        if r[2] != NONE && r[2] < in_steps {
                            r[2] = map_step(r[2]);
                        }
                    }
                    W_IOTA_PLAIN => {
                        r[3] = dep_map[r[3] as usize];
                    }
                    W_IOTA_IDX => {
                        r[3] = dep_map[r[3] as usize];
                        r[4] = node_map[r[4] as usize];
                        let chain: Vec<u32> = (0..r[6])
                            .map(|k| map_step(view.list_elem(r[5] + k).unwrap()))
                            .collect();
                        let (off, len) = intern_slice(&mut b.lists, &mut list_intern, &chain);
                        r[5] = off;
                        r[6] = len;
                        if r[7] != NONE {
                            r[7] = map_step(r[7]);
                        }
                    }
                    _ => {}
                }
            }
            KIND_CONV => {
                r[0] = node_map[r[0] as usize];
                r[1] = node_map[r[1] as usize];
                match st.rule {
                    C_SYM | C_WHNF | C_CONG_PROJ | C_EVAL => {
                        r[2] = map_step(r[2]);
                    }
                    C_TRANS | C_CONG_APP | C_CONG_LAM | C_CONG_PI => {
                        r[2] = map_step(r[2]);
                        r[3] = map_step(r[3]);
                    }
                    C_PROOF_IRREL => {
                        r[2] = map_step(r[2]);
                        r[3] = map_step(r[3]);
                        r[4] = map_step(r[4]);
                    }
                    _ => {}
                }
            }
            KIND_SUBST => match st.rule {
                S_INST => {
                    r[0] = node_map[r[0] as usize];
                    r[1] = node_map[r[1] as usize];
                    r[2] = node_map[r[2] as usize];
                }
                S_LEVEL_INST => {
                    r[0] = node_map[r[0] as usize];
                    let lvs: Vec<u32> = (0..r[2])
                        .map(|k| level_map[view.list_elem(r[1] + k).unwrap() as usize])
                        .collect();
                    let (off, len) = intern_slice(&mut b.lists, &mut list_intern, &lvs);
                    r[1] = off;
                    r[2] = len;
                    r[3] = node_map[r[3] as usize];
                }
                _ => {}
            },
            KIND_EVAL => {
                r[0] = node_map[r[0] as usize];
                r[1] = node_map[r[1] as usize];
                let pc_start = r[3];
                let pc_len = r[4];
                let mut remapped_prog = Vec::with_capacity(pc_len as usize);
                let mut key = Vec::with_capacity(pc_len as usize);
                for pc in pc_start..pc_start + pc_len {
                    let mut ins = view.vm_instr(pc).unwrap();
                    match ins.opcode {
                        VM_LOAD_NAT | VM_LOAD_NEG_INT => {
                            let words: Vec<u32> = (0..ins.src1)
                                .map(|k| view.limb(ins.src0 + k).unwrap())
                                .collect();
                            let (off, len) = intern_slice(&mut b.limbs, &mut limb_intern, &words);
                            ins.src0 = off;
                            ins.src1 = len;
                        }
                        VM_LOAD_BS => {
                            ins.src0 = bs_map[ins.src0 as usize];
                        }
                        VM_LOAD_DYADIC => {
                            ins.src0 = dy_map[ins.src0 as usize];
                        }
                        _ => {}
                    }
                    key.push((ins.opcode, ins.flags, ins.dst, ins.src0, ins.src1));
                    remapped_prog.push(ins);
                }
                let new_pc_start = if let Some(&off) = vm_dedup.get(&key) {
                    off
                } else {
                    let off = b.vm_code.len() as u32;
                    b.vm_code.extend(remapped_prog);
                    vm_dedup.insert(key, off);
                    off
                };
                r[3] = new_pc_start;
            }
            KIND_DECL => {
                let orig_dep = r[0];
                r[0] = dep_map[orig_dep as usize];
                r[1] = map_step(r[1]);
                let dep = view.dep(orig_dep).unwrap();
                if dep.val_node != NONE {
                    r[2] = map_step(r[2]);
                }
            }
            _ => {}
        }

        let new_sid = b.steps.len() as u32;
        b.steps.push(StepRec {
            kind: st.kind,
            rule: st.rule,
            flags: st.flags,
            level: st.level,
            ctx_id,
            r,
        });
        step_map[i as usize] = new_sid;
    }

    let out_nodes = b.nodes.len() as u32;
    let out_steps = b.steps.len() as u32;
    let out_bytes_vec = b.build();
    let out_bytes = out_bytes_vec.len();

    // Sanity self-check: ensure emitted buffer is valid SBIR v1
    SbirView::parse(&out_bytes_vec)?;

    let stats = OptStats {
        in_bytes,
        out_bytes,
        saved_bytes: in_bytes as isize - out_bytes as isize,
        in_nodes,
        out_nodes,
        in_steps,
        out_steps,
    };
    Ok((out_bytes_vec, stats))
}

fn intern_slice(pool: &mut Vec<u32>, cache: &mut HashMap<Vec<u32>, u32>, items: &[u32]) -> (u32, u32) {
    if items.is_empty() {
        return (0, 0);
    }
    if let Some(&off) = cache.get(items) {
        return (off, items.len() as u32);
    }
    let off = pool.len() as u32;
    pool.extend_from_slice(items);
    cache.insert(items.to_vec(), off);
    (off, items.len() as u32)
}

fn compute_node_hash(b: &SbirBuilder, tag: u8, a: u32, b_field: u32, c: u32) -> (u32, u32) {
    let mut h = Sha256::new();
    h.update_u8(0x03);
    h.update_u8(tag);
    match tag {
        NODE_SORT => {
            let lv = b.levels[a as usize];
            h.update_u8(lv.tag);
            h.update_u32_le(lv.a);
            h.update_u32_le(lv.b);
        }
        NODE_BVAR => h.update_u32_le(a),
        NODE_CONST => {
            h.update_u32_le(a);
            h.update_u32_le(c);
            for k in 0..c {
                let lv = b.levels[b.lists[(b_field + k) as usize] as usize];
                h.update_u8(lv.tag);
                h.update_u32_le(lv.a);
                h.update_u32_le(lv.b);
            }
        }
        NODE_APP | NODE_LAM | NODE_PI => {
            let na = b.nodes[a as usize];
            let nb = b.nodes[b_field as usize];
            h.update_u8(na.tag);
            h.update_u32_le(na.hash_lo);
            h.update_u32_le(na.hash_hi);
            h.update_u8(nb.tag);
            h.update_u32_le(nb.hash_lo);
            h.update_u32_le(nb.hash_hi);
        }
        NODE_LET => {
            for id in [a, b_field, c] {
                let nn = b.nodes[id as usize];
                h.update_u8(nn.tag);
                h.update_u32_le(nn.hash_lo);
                h.update_u32_le(nn.hash_hi);
            }
        }
        NODE_PROJ => {
            h.update_u32_le(a);
            h.update_u32_le(b_field);
            let nc = b.nodes[c as usize];
            h.update_u8(nc.tag);
            h.update_u32_le(nc.hash_lo);
            h.update_u32_le(nc.hash_hi);
        }
        NODE_LIT_NAT => {
            h.update_u32_le(b_field);
            for k in 0..b_field {
                h.update_u32_le(b.limbs[(a + k) as usize]);
            }
        }
        NODE_LIT_BITSTRING => {
            let bs = b.bitstrings[a as usize];
            h.update_u32_le(bs.bit_len);
            let words = bs.bit_len.div_ceil(32);
            for k in 0..words {
                h.update_u32_le(b.limbs[(bs.word_off + k) as usize]);
            }
        }
        NODE_LIT_DYADIC => {
            let dy = b.dyadics[a as usize];
            h.update_u8(dy.m_sign);
            h.update_u32_le(dy.m_limb_len);
            for k in 0..dy.m_limb_len {
                h.update_u32_le(b.limbs[(dy.m_limb_off + k) as usize]);
            }
            h.update_u32_le(dy.m_exp as u32);
            h.update_u32_le(dy.err_limb_len);
            for k in 0..dy.err_limb_len {
                h.update_u32_le(b.limbs[(dy.err_limb_off + k) as usize]);
            }
            h.update_u32_le(dy.err_exp as u32);
        }
        _ => {}
    }
    let d = h.finalize();
    (read_u32_le(&d, 0), read_u32_le(&d, 4))
}

#[allow(clippy::too_many_arguments)]
fn compute_dep_digest(
    b: &SbirBuilder,
    kind: u8,
    flags: u8,
    num_uparams: u16,
    ty_node: u32,
    val_node: u32,
    spec: &[u32],
    aux0: u32,
    aux1: u32,
    aux2: u32,
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update_u8(0x02);
    h.update_u8(kind);
    h.update_u8(flags & !DEP_FLAG_IS_LOCAL_DECL);
    h.update_u16_le(num_uparams);
    let ty = b.nodes[ty_node as usize];
    h.update_u8(ty.tag);
    h.update_u32_le(ty.hash_lo);
    h.update_u32_le(ty.hash_hi);
    if val_node != NONE {
        h.update_u8(1);
        let vn = b.nodes[val_node as usize];
        h.update_u8(vn.tag);
        h.update_u32_le(vn.hash_lo);
        h.update_u32_le(vn.hash_hi);
    } else {
        h.update_u8(0);
    }
    h.update_u32_le(aux0);
    h.update_u32_le(aux1);
    h.update_u32_le(aux2);
    h.update_u32_le(spec.len() as u32);
    for &w in spec {
        h.update_u32_le(w);
    }
    h.finalize()
}
