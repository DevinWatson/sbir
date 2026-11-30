use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, VecDeque};

use crate::ir::*;

/// (canon decl, dup orig doms, perm_dup, perm_canon) for permutation adapters.
pub type PermRedirect = (DeclId, Vec<ExprId>, Vec<usize>, Vec<usize>);

#[derive(Clone, Debug, Default)]
pub struct InlineSchedule {
    pub inline_decls: HashSet<String>,
    pub max_uses: Option<u32>,
    pub max_nodes: Option<u32>,
}

impl InlineSchedule {
    pub fn from_json_str(src: &str) -> Result<Self, String> {
        let j = parse_json(src)?;
        let mut sched = Self::default();
        if let Some(arr) = j.get("inline_decls").and_then(|v| v.as_arr()) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    sched.inline_decls.insert(s.to_string());
                }
            }
        }
        if let Some(mu) = j.get("max_uses").and_then(|v| v.as_u64()) {
            sched.max_uses = Some(mu as u32);
        }
        if let Some(mn) = j.get("max_nodes").and_then(|v| v.as_u64()) {
            sched.max_nodes = Some(mn as u32);
        }
        Ok(sched)
    }
}

#[derive(Clone, Debug, Default)]
pub struct CollapseReport {
    pub initial_decls: usize,
    pub initial_exprs: usize,
    pub pass1_dead_decls: usize,
    pub pass2_stripped_uparams: usize,
    pub pass2_merged_thms: usize,
    pub pass3_rewrites: usize,
    pub pass4_inlined_thms: usize,
    pub pass5_cse_bindings: usize,
    pub final_decls: usize,
    pub final_exprs: usize,
    pub final_levels: usize,
    pub final_proof_nodes: u64,
}

pub fn resolve_roots(g: &SpineGraph, root_names: &[String]) -> Result<Vec<DeclId>, String> {
    if root_names.is_empty() {
        return Ok(g.decls.iter().filter(|d| d.alive).map(|d| d.id).collect());
    }
    let mut roots = Vec::with_capacity(root_names.len());
    for nm in root_names {
        let &id = g
            .name_to_decl
            .get(nm)
            .ok_or_else(|| format!("root declaration '{}' not found", nm))?;
        roots.push(id);
    }
    Ok(roots)
}

pub fn collect_expr_decl_refs(g: &SpineGraph, root: ExprId, out: &mut HashSet<DeclId>) {
    let mut visited = HashSet::new();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !visited.insert(e) {
            continue;
        }
        match &g.exprs[e as usize] {
            ExprNode::Const(d, _) => {
                out.insert(*d);
            }
            ExprNode::App(f, a) | ExprNode::Lam(f, a) | ExprNode::ForallE(f, a) => {
                stack.push(*f);
                stack.push(*a);
            }
            ExprNode::LetE(t, v, b) => {
                stack.push(*t);
                stack.push(*v);
                stack.push(*b);
            }
            ExprNode::Proj(ind, _, s) => {
                out.insert(*ind);
                stack.push(*s);
            }
            _ => {}
        }
    }
}

/// Pass 1: Exact Root-Cone Tree-Shake.
pub fn pass1_tree_shake(g: &mut SpineGraph, roots: &[DeclId]) -> usize {
    let n = g.decls.len();
    let mut reachable = vec![false; n];
    let mut q = VecDeque::new();

    for &r in roots {
        let idx = r as usize;
        if idx < n && g.decls[idx].alive && !reachable[idx] {
            reachable[idx] = true;
            q.push_back(r);
        }
    }

    while let Some(did) = q.pop_front() {
        let d = &g.decls[did as usize];
        let mut refs = HashSet::new();
        collect_expr_decl_refs(g, d.ty, &mut refs);
        if let Some(v) = d.val {
            collect_expr_decl_refs(g, v, &mut refs);
        }
        if d.kind == DeclKind::Inductive {
            for &cid in &d.spec {
                refs.insert(cid);
            }
        }
        if d.kind == DeclKind::Ctor {
            refs.insert(d.aux[0]);
        }
        for target in refs {
            let tidx = target as usize;
            if tidx < n && g.decls[tidx].alive && !reachable[tidx] {
                reachable[tidx] = true;
                q.push_back(target);
            }
        }
    }

    let mut killed = 0usize;
    for (i, d) in g.decls.iter_mut().enumerate() {
        if d.alive && !reachable[i] {
            d.alive = false;
            killed += 1;
        }
    }
    killed
}

fn collect_expr_level_params(g: &SpineGraph, root: ExprId, used: &mut [bool]) {
    let mut visited = HashSet::new();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !visited.insert(e) {
            continue;
        }
        match &g.exprs[e as usize] {
            ExprNode::Sort(lv) => g.collect_level_params(*lv, used),
            ExprNode::Const(_, us) => {
                for &u in us {
                    g.collect_level_params(u, used);
                }
            }
            ExprNode::App(f, a) | ExprNode::Lam(f, a) | ExprNode::ForallE(f, a) => {
                stack.push(*f);
                stack.push(*a);
            }
            ExprNode::LetE(t, v, b) => {
                stack.push(*t);
                stack.push(*v);
                stack.push(*b);
            }
            ExprNode::Proj(_, _, s) => stack.push(*s),
            _ => {}
        }
    }
}

fn remap_expr_level_params(
    g: &mut SpineGraph,
    e: ExprId,
    map: &[Option<u32>],
    cache: &mut HashMap<ExprId, ExprId>,
) -> ExprId {
    if let Some(&res) = cache.get(&e) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::Sort(lv) => {
            let nlv = g.remap_level_params(lv, map);
            g.intern_expr(ExprNode::Sort(nlv))
        }
        ExprNode::Const(d, us) => {
            let nus: Vec<LevelId> = us.iter().map(|&u| g.remap_level_params(u, map)).collect();
            g.intern_expr(ExprNode::Const(d, nus))
        }
        ExprNode::App(f, a) => {
            let nf = remap_expr_level_params(g, f, map, cache);
            let na = remap_expr_level_params(g, a, map, cache);
            g.intern_expr(ExprNode::App(nf, na))
        }
        ExprNode::Lam(d, b) => {
            let nd = remap_expr_level_params(g, d, map, cache);
            let nb = remap_expr_level_params(g, b, map, cache);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = remap_expr_level_params(g, d, map, cache);
            let nb = remap_expr_level_params(g, b, map, cache);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::LetE(t, v, b) => {
            let nt = remap_expr_level_params(g, t, map, cache);
            let nv = remap_expr_level_params(g, v, map, cache);
            let nb = remap_expr_level_params(g, b, map, cache);
            g.intern_expr(ExprNode::LetE(nt, nv, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = remap_expr_level_params(g, s, map, cache);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert(e, res);
    res
}

fn rewrite_const_levels(
    g: &mut SpineGraph,
    e: ExprId,
    kept_map: &HashMap<DeclId, Vec<usize>>,
    cache: &mut HashMap<ExprId, ExprId>,
) -> ExprId {
    if let Some(&res) = cache.get(&e) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::Const(d, us) => {
            if let Some(kept) = kept_map.get(&d) {
                let nus: Vec<LevelId> = kept
                    .iter()
                    .filter_map(|&idx| us.get(idx).copied())
                    .collect();
                g.intern_expr(ExprNode::Const(d, nus))
            } else {
                e
            }
        }
        ExprNode::App(f, a) => {
            let nf = rewrite_const_levels(g, f, kept_map, cache);
            let na = rewrite_const_levels(g, a, kept_map, cache);
            g.intern_expr(ExprNode::App(nf, na))
        }
        ExprNode::Lam(d, b) => {
            let nd = rewrite_const_levels(g, d, kept_map, cache);
            let nb = rewrite_const_levels(g, b, kept_map, cache);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = rewrite_const_levels(g, d, kept_map, cache);
            let nb = rewrite_const_levels(g, b, kept_map, cache);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::LetE(t, v, b) => {
            let nt = rewrite_const_levels(g, t, kept_map, cache);
            let nv = rewrite_const_levels(g, v, kept_map, cache);
            let nb = rewrite_const_levels(g, b, kept_map, cache);
            g.intern_expr(ExprNode::LetE(nt, nv, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = rewrite_const_levels(g, s, kept_map, cache);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert(e, res);
    res
}

pub fn cmp_expr(g: &SpineGraph, a: ExprId, b: ExprId) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let ha = g.expr_hash64(a);
    let hb = g.expr_hash64(b);
    if ha != hb {
        return ha.cmp(&hb);
    }
    match (&g.exprs[a as usize], &g.exprs[b as usize]) {
        (ExprNode::BVar(x), ExprNode::BVar(y)) => x.cmp(y),
        (ExprNode::Sort(x), ExprNode::Sort(y)) => g.level_hash64(*x).cmp(&g.level_hash64(*y)).then_with(|| x.cmp(y)),
        (ExprNode::Const(dx, ux), ExprNode::Const(dy, uy)) => {
            dx.cmp(dy).then_with(|| ux.len().cmp(&uy.len())).then_with(|| ux.cmp(uy))
        }
        (ExprNode::App(fa, aa), ExprNode::App(fb, ab))
        | (ExprNode::Lam(fa, aa), ExprNode::Lam(fb, ab))
        | (ExprNode::ForallE(fa, aa), ExprNode::ForallE(fb, ab)) => {
            cmp_expr(g, *fa, *fb).then_with(|| cmp_expr(g, *aa, *ab))
        }
        (ExprNode::LetE(ta, va, ba), ExprNode::LetE(tb, vb, bb)) => cmp_expr(g, *ta, *tb)
            .then_with(|| cmp_expr(g, *va, *vb))
            .then_with(|| cmp_expr(g, *ba, *bb)),
        (ExprNode::Proj(ia, xa, sa), ExprNode::Proj(ib, xb, sb)) => {
            ia.cmp(ib).then_with(|| xa.cmp(xb)).then_with(|| cmp_expr(g, *sa, *sb))
        }
        _ => a.cmp(&b),
    }
}

/// Canonicalize a theorem type modulo independent ForallE hypothesis permutations.
/// Returns `(canon_ty, orig_doms, perm)` where `perm[new_pos] = orig_pos`.
pub fn canonicalize_thm_type(g: &mut SpineGraph, ty: ExprId) -> (ExprId, Vec<ExprId>, Vec<usize>) {
    let mut doms = Vec::new();
    let mut cur = ty;
    while let ExprNode::ForallE(d, b) = g.exprs[cur as usize] {
        doms.push(d);
        cur = b;
    }
    let orig_doms = doms.clone();
    let k = doms.len();
    let mut perm: Vec<usize> = (0..k).collect();
    let mut ret = cur;

    if k >= 2 {
        loop {
            let mut swapped = false;
            for i in 0..(k - 1) {
                let a = doms[i];
                let b = doms[i + 1];
                if !g.has_free_bvar(b, 0) {
                    let b_lifted = g.lift_bvars(b, -1, 0);
                    if cmp_expr(g, b_lifted, a) == Ordering::Less {
                        let a_lifted = g.lift_bvars(a, 1, 0);
                        doms[i] = b_lifted;
                        doms[i + 1] = a_lifted;
                        perm.swap(i, i + 1);
                        for (off, dom) in doms.iter_mut().enumerate().skip(i + 2) {
                            let depth = (off - i - 2) as u32;
                            *dom = g.swap_adjacent_bvars(*dom, depth);
                        }
                        let ret_depth = (k - i - 2) as u32;
                        ret = g.swap_adjacent_bvars(ret, ret_depth);
                        swapped = true;
                    }
                }
            }
            if !swapped {
                break;
            }
        }
    }

    let mut canon_ty = ret;
    for &d in doms.iter().rev() {
        canon_ty = g.intern_expr(ExprNode::ForallE(d, canon_ty));
    }
    (canon_ty, orig_doms, perm)
}

fn build_perm_adapter(
    g: &mut SpineGraph,
    canon_id: DeclId,
    us: &[LevelId],
    dup_orig_doms: &[ExprId],
    perm_dup: &[usize],
    perm_canon: &[usize],
) -> ExprId {
    let k = dup_orig_doms.len();
    let is_identity = (0..k).all(|p| perm_dup[p] == perm_canon[p]);
    let head = g.intern_expr(ExprNode::Const(canon_id, us.to_vec()));
    if is_identity {
        return head;
    }
    // Map canon_orig_idx -> dup_orig_idx
    let mut canon_to_dup = vec![0usize; k];
    for p in 0..k {
        canon_to_dup[perm_canon[p]] = perm_dup[p];
    }
    let mut body = head;
    for &dup_idx in canon_to_dup.iter().take(k) {
        let bvar_idx = (k - 1 - dup_idx) as u32;
        let arg = g.intern_expr(ExprNode::BVar(bvar_idx));
        body = g.intern_expr(ExprNode::App(body, arg));
    }
    let mut lvl_cache = HashMap::new();
    for &dom in dup_orig_doms.iter().rev() {
        let inst_dom = g.inst_expr_levels(dom, us, &mut lvl_cache);
        body = g.intern_expr(ExprNode::Lam(inst_dom, body));
    }
    body
}

fn replace_consts_with_adapters(
    g: &mut SpineGraph,
    e: ExprId,
    redirects: &HashMap<DeclId, PermRedirect>,
    cache: &mut HashMap<ExprId, ExprId>,
) -> ExprId {
    if let Some(&res) = cache.get(&e) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::Const(d, us) => {
            if let Some((canon_id, dup_doms, perm_dup, perm_canon)) = redirects.get(&d).cloned() {
                let resolved_doms: Vec<ExprId> = dup_doms
                    .iter()
                    .map(|&dom| replace_consts_with_adapters(g, dom, redirects, cache))
                    .collect();
                build_perm_adapter(g, canon_id, &us, &resolved_doms, &perm_dup, &perm_canon)
            } else {
                e
            }
        }
        ExprNode::App(f, a) => {
            let nf = replace_consts_with_adapters(g, f, redirects, cache);
            let na = replace_consts_with_adapters(g, a, redirects, cache);
            g.intern_expr(ExprNode::App(nf, na))
        }
        ExprNode::Lam(d, b) => {
            let nd = replace_consts_with_adapters(g, d, redirects, cache);
            let nb = replace_consts_with_adapters(g, b, redirects, cache);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = replace_consts_with_adapters(g, d, redirects, cache);
            let nb = replace_consts_with_adapters(g, b, redirects, cache);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::LetE(t, v, b) => {
            let nt = replace_consts_with_adapters(g, t, redirects, cache);
            let nv = replace_consts_with_adapters(g, v, redirects, cache);
            let nb = replace_consts_with_adapters(g, b, redirects, cache);
            g.intern_expr(ExprNode::LetE(nt, nv, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = replace_consts_with_adapters(g, s, redirects, cache);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert(e, res);
    res
}

/// Pass 2: Dead-level-param stripping + alpha & hypothesis-permutation theorem dedup.
pub fn pass2_canonical_dedup(
    g: &mut SpineGraph,
    roots: &HashSet<DeclId>,
) -> (usize, usize) {
    let mut stripped_uparams = 0usize;
    let mut kept_map: HashMap<DeclId, Vec<usize>> = HashMap::new();

    for i in 0..g.decls.len() {
        let d = &g.decls[i];
        if !d.alive || d.kind != DeclKind::Thm || roots.contains(&d.id) || d.level_params.is_empty() {
            continue;
        }
        let n_up = d.level_params.len();
        let mut used = vec![false; n_up];
        collect_expr_level_params(g, d.ty, &mut used);
        if let Some(v) = d.val {
            collect_expr_level_params(g, v, &mut used);
        }
        if used.iter().any(|&u| !u) {
            let mut remap = vec![None; n_up];
            let mut kept = Vec::new();
            let mut new_params = Vec::new();
            for (idx, &u) in used.iter().enumerate() {
                if u {
                    remap[idx] = Some(kept.len() as u32);
                    kept.push(idx);
                    new_params.push(g.decls[i].level_params[idx].clone());
                } else {
                    stripped_uparams += 1;
                }
            }
            let ty = g.decls[i].ty;
            let val = g.decls[i].val;
            let mut cache = HashMap::new();
            let new_ty = remap_expr_level_params(g, ty, &remap, &mut cache);
            let new_val = val.map(|v| remap_expr_level_params(g, v, &remap, &mut cache));
            g.decls[i].ty = new_ty;
            g.decls[i].val = new_val;
            g.decls[i].level_params = new_params;
            kept_map.insert(g.decls[i].id, kept);
        }
    }

    if !kept_map.is_empty() {
        let mut cache = HashMap::new();
        for i in 0..g.decls.len() {
            if !g.decls[i].alive {
                continue;
            }
            let ty = g.decls[i].ty;
            let val = g.decls[i].val;
            g.decls[i].ty = rewrite_const_levels(g, ty, &kept_map, &mut cache);
            g.decls[i].val = val.map(|v| rewrite_const_levels(g, v, &kept_map, &mut cache));
        }
    }

    // Group theorems by (num_uparams, canon_ty)
    struct ThmEntry {
        id: DeclId,
        orig_doms: Vec<ExprId>,
        perm: Vec<usize>,
    }
    let mut groups: HashMap<(usize, ExprId), Vec<ThmEntry>> = HashMap::new();
    for i in 0..g.decls.len() {
        if !g.decls[i].alive || g.decls[i].kind != DeclKind::Thm {
            continue;
        }
        if g.decls[i].val.is_none() {
            continue;
        }
        let ty = g.decls[i].ty;
        let num_up = g.decls[i].level_params.len();
        let (canon_ty, orig_doms, perm) = canonicalize_thm_type(g, ty);
        groups
            .entry((num_up, canon_ty))
            .or_default()
            .push(ThmEntry {
                id: g.decls[i].id,
                orig_doms,
                perm,
            });
    }

    let mut non_root_redirects: HashMap<DeclId, PermRedirect> =
        HashMap::new();
    let mut root_rewrites: Vec<(DeclId, ExprId)> = Vec::new();
    let mut merged_thms = 0usize;

    for (_, mut entries) in groups {
        if entries.len() < 2 {
            continue;
        }
        let group_ids: HashSet<DeclId> = entries.iter().map(|e| e.id).collect();
        let mut refs_group: HashMap<DeclId, bool> = HashMap::new();
        for e in &entries {
            let mut refs = HashSet::new();
            if let Some(v) = g.decls[e.id as usize].val {
                collect_expr_decl_refs(g, v, &mut refs);
            }
            let has_peer_ref = refs.iter().any(|r| *r != e.id && group_ids.contains(r));
            refs_group.insert(e.id, has_peer_ref);
        }
        entries.sort_by_key(|e| e.id);
        let canon = &entries[0];
        if refs_group[&canon.id] {
            continue;
        }
        for dup in &entries[1..] {
            merged_thms += 1;
            if roots.contains(&dup.id) {
                let us: Vec<LevelId> = (0..g.decls[canon.id as usize].level_params.len() as u32)
                    .map(|idx| g.level_param(idx))
                    .collect();
                let adapter = build_perm_adapter(
                    g,
                    canon.id,
                    &us,
                    &dup.orig_doms,
                    &dup.perm,
                    &canon.perm,
                );
                root_rewrites.push((dup.id, adapter));
            } else {
                non_root_redirects.insert(
                    dup.id,
                    (
                        canon.id,
                        dup.orig_doms.clone(),
                        dup.perm.clone(),
                        canon.perm.clone(),
                    ),
                );
                g.decls[dup.id as usize].alive = false;
            }
        }
    }

    for (rid, new_val) in root_rewrites {
        g.decls[rid as usize].val = Some(new_val);
    }

    if !non_root_redirects.is_empty() {
        let mut cache = HashMap::new();
        for i in 0..g.decls.len() {
            if !g.decls[i].alive {
                continue;
            }
            let ty = g.decls[i].ty;
            let val = g.decls[i].val;
            g.decls[i].ty = replace_consts_with_adapters(g, ty, &non_root_redirects, &mut cache);
            g.decls[i].val =
                val.map(|v| replace_consts_with_adapters(g, v, &non_root_redirects, &mut cache));
        }
    }

    (stripped_uparams, merged_thms)
}

fn unfold_app_spine(g: &SpineGraph, mut e: ExprId) -> (ExprId, Vec<ExprId>) {
    let mut args = Vec::new();
    while let ExprNode::App(f, a) = g.exprs[e as usize] {
        args.push(a);
        e = f;
    }
    args.reverse();
    (e, args)
}

fn rebuild_apps(g: &mut SpineGraph, mut head: ExprId, args: &[ExprId]) -> ExprId {
    for &a in args {
        head = g.intern_expr(ExprNode::App(head, a));
    }
    head
}

fn is_eq_refl(g: &SpineGraph, e: ExprId) -> bool {
    let (head, args) = unfold_app_spine(g, e);
    if let ExprNode::Const(d, _) = g.exprs[head as usize] {
        let nm = g.decls[d as usize].name.as_str();
        return (nm == "Eq.refl" || nm == "rfl") && args.len() == 2;
    }
    false
}

const MAX_NORMALIZE_FUEL: usize = 50_000;
const MAX_NORMALIZE_EXPR_SIZE: u32 = 100_000;

fn normalize_expr(
    g: &mut SpineGraph,
    e: ExprId,
    cache: &mut HashMap<ExprId, ExprId>,
    rewrites: &mut usize,
    fuel: &mut usize,
) -> ExprId {
    if *fuel == 0 {
        return e;
    }
    if let Some(&res) = cache.get(&e) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::LetE(t, v, b) => {
            let nv = normalize_expr(g, v, cache, rewrites, fuel);
            if g.expr_lbv(nv) == 0 && *fuel > 0 && g.expr_size(b) <= MAX_NORMALIZE_EXPR_SIZE {
                *fuel -= 1;
                *rewrites += 1;
                let inst = g.instantiate(b, nv);
                normalize_expr(g, inst, cache, rewrites, fuel)
            } else {
                let nt = normalize_expr(g, t, cache, rewrites, fuel);
                let nb = normalize_expr(g, b, cache, rewrites, fuel);
                g.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
        }
        ExprNode::App(f, a) => {
            let nf = normalize_expr(g, f, cache, rewrites, fuel);
            let na = normalize_expr(g, a, cache, rewrites, fuel);
            if let ExprNode::Lam(_, body) = g.exprs[nf as usize] {
                if *fuel > 0 && g.expr_size(body) <= MAX_NORMALIZE_EXPR_SIZE {
                    *fuel -= 1;
                    *rewrites += 1;
                    let inst = g.instantiate(body, na);
                    normalize_expr(g, inst, cache, rewrites, fuel)
                } else {
                    g.intern_expr(ExprNode::App(nf, na))
                }
            } else {
                let app = g.intern_expr(ExprNode::App(nf, na));
                let (head, args) = unfold_app_spine(g, app);
                if let ExprNode::Const(d, _) = g.exprs[head as usize] {
                    let nm = g.decls[d as usize].name.as_str();
                    if nm == "id" && args.len() >= 2 {
                        *rewrites += 1;
                        return rebuild_apps(g, args[1], &args[2..]);
                    }
                    if nm == "Eq.symm" && args.len() == 4 {
                        let (ih, iargs) = unfold_app_spine(g, args[3]);
                        if let ExprNode::Const(id_inner, _) = g.exprs[ih as usize] {
                            if g.decls[id_inner as usize].name == "Eq.symm" && iargs.len() == 4 {
                                *rewrites += 1;
                                return iargs[3];
                            }
                        }
                    }
                    if nm == "Eq.trans" && args.len() == 6 {
                        if is_eq_refl(g, args[4]) {
                            *rewrites += 1;
                            return args[5];
                        }
                        if is_eq_refl(g, args[5]) {
                            *rewrites += 1;
                            return args[4];
                        }
                    }
                    if (nm == "Eq.mp" || nm == "Eq.mpr") && args.len() == 4 && is_eq_refl(g, args[2]) {
                        *rewrites += 1;
                        return args[3];
                    }
                }
                app
            }
        }
        ExprNode::Lam(d, b) => {
            let nd = normalize_expr(g, d, cache, rewrites, fuel);
            let nb = normalize_expr(g, b, cache, rewrites, fuel);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = normalize_expr(g, d, cache, rewrites, fuel);
            let nb = normalize_expr(g, b, cache, rewrites, fuel);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = normalize_expr(g, s, cache, rewrites, fuel);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert(e, res);
    res
}

/// Pass 3: Sound Kernel Term Normalization (STRICTLY NO unsound --eta!).
pub fn pass3_normalize(g: &mut SpineGraph) -> usize {
    let mut total = 0usize;
    let mut fuel = MAX_NORMALIZE_FUEL;
    loop {
        let mut round_rewrites = 0usize;
        let mut cache = HashMap::new();
        for i in 0..g.decls.len() {
            if !g.decls[i].alive {
                continue;
            }
            if !matches!(g.decls[i].kind, DeclKind::Inductive | DeclKind::Ctor) {
                let ty = g.decls[i].ty;
                let nty = normalize_expr(g, ty, &mut cache, &mut round_rewrites, &mut fuel);
                g.decls[i].ty = nty;
            }
            if let Some(v) = g.decls[i].val {
                let nv = normalize_expr(g, v, &mut cache, &mut round_rewrites, &mut fuel);
                g.decls[i].val = Some(nv);
            }
        }
        total += round_rewrites;
        if round_rewrites == 0 || fuel == 0 {
            break;
        }
    }
    total
}

pub fn count_decl_uses(g: &SpineGraph) -> Vec<u32> {
    let mut uses = vec![0u32; g.decls.len()];
    for d in &g.decls {
        if !d.alive {
            continue;
        }
        let mut stack = vec![d.ty];
        if let Some(v) = d.val {
            stack.push(v);
        }
        let mut visited = HashSet::new();
        while let Some(e) = stack.pop() {
            if !visited.insert(e) {
                continue;
            }
            match &g.exprs[e as usize] {
                ExprNode::Const(target, _) => {
                    if (*target as usize) < uses.len() {
                        uses[*target as usize] = uses[*target as usize].saturating_add(1);
                    }
                }
                ExprNode::App(f, a) | ExprNode::Lam(f, a) | ExprNode::ForallE(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                ExprNode::LetE(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                ExprNode::Proj(ind, _, s) => {
                    if (*ind as usize) < uses.len() {
                        uses[*ind as usize] = uses[*ind as usize].saturating_add(1);
                    }
                    stack.push(*s);
                }
                _ => {}
            }
        }
    }
    uses
}

fn inline_into_expr(
    g: &mut SpineGraph,
    e: ExprId,
    inline_bodies: &HashMap<DeclId, ExprId>,
    cache: &mut HashMap<ExprId, ExprId>,
) -> ExprId {
    if let Some(&res) = cache.get(&e) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::Const(d, us) => {
            if let Some(&body) = inline_bodies.get(&d) {
                let mut lcache = HashMap::new();
                g.inst_expr_levels(body, &us, &mut lcache)
            } else {
                e
            }
        }
        ExprNode::App(f, a) => {
            let nf = inline_into_expr(g, f, inline_bodies, cache);
            let na = inline_into_expr(g, a, inline_bodies, cache);
            g.intern_expr(ExprNode::App(nf, na))
        }
        ExprNode::Lam(d, b) => {
            let nd = inline_into_expr(g, d, inline_bodies, cache);
            let nb = inline_into_expr(g, b, inline_bodies, cache);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = inline_into_expr(g, d, inline_bodies, cache);
            let nb = inline_into_expr(g, b, inline_bodies, cache);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::LetE(t, v, b) => {
            let nt = inline_into_expr(g, t, inline_bodies, cache);
            let nv = inline_into_expr(g, v, inline_bodies, cache);
            let nb = inline_into_expr(g, b, inline_bodies, cache);
            g.intern_expr(ExprNode::LetE(nt, nv, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = inline_into_expr(g, s, inline_bodies, cache);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert(e, res);
    res
}

/// Pass 4: Fixed-Point DAG Inlining + shake + normalize.
pub fn pass4_inline(
    g: &mut SpineGraph,
    roots: &HashSet<DeclId>,
    root_vec: &[DeclId],
    schedule: Option<&InlineSchedule>,
) -> (usize, usize) {
    let max_uses = schedule.and_then(|s| s.max_uses).unwrap_or(4);
    let max_nodes = schedule.and_then(|s| s.max_nodes).unwrap_or(32);
    let mut total_inlined = 0usize;

    loop {
        let uses = count_decl_uses(g);
        let mut ty_refs = HashSet::new();
        for d in &g.decls {
            if d.alive {
                collect_expr_decl_refs(g, d.ty, &mut ty_refs);
            }
        }
        let mut to_inline: HashMap<DeclId, ExprId> = HashMap::new();
        for d in &g.decls {
            if !d.alive || d.kind != DeclKind::Thm || roots.contains(&d.id) || ty_refs.contains(&d.id) {
                continue;
            }
            let val = match d.val {
                Some(v) => v,
                None => continue,
            };
            let mut refs = HashSet::new();
            collect_expr_decl_refs(g, val, &mut refs);
            if refs.contains(&d.id) {
                continue;
            }
            let u = uses[d.id as usize];
            let sz = g.expr_size(val);
            let explicit = schedule
                .map(|s| s.inline_decls.contains(&d.name))
                .unwrap_or(false);
            if u == 1 || (u > 0 && u <= max_uses && sz <= max_nodes) || explicit {
                to_inline.insert(d.id, val);
            }
        }
        if to_inline.is_empty() {
            break;
        }
        // Avoid inlining a theorem that is itself referenced by another theorem being inlined in the same wave
        let mut wave: HashMap<DeclId, ExprId> = HashMap::new();
        let mut referenced_by_wave = HashSet::new();
        for (&id, &val) in &to_inline {
            let mut refs = HashSet::new();
            collect_expr_decl_refs(g, val, &mut refs);
            for r in refs {
                if r != id && to_inline.contains_key(&r) {
                    referenced_by_wave.insert(r);
                }
            }
        }
        for (id, val) in to_inline {
            if !referenced_by_wave.contains(&id) {
                wave.insert(id, val);
            }
        }
        if wave.is_empty() {
            break;
        }

        let mut cache = HashMap::new();
        for i in 0..g.decls.len() {
            if !g.decls[i].alive || wave.contains_key(&g.decls[i].id) {
                continue;
            }
            if let Some(v) = g.decls[i].val {
                let nv = inline_into_expr(g, v, &wave, &mut cache);
                g.decls[i].val = Some(nv);
            }
        }
        let mut still_used = HashSet::new();
        for d in &g.decls {
            if !d.alive || wave.contains_key(&d.id) {
                continue;
            }
            collect_expr_decl_refs(g, d.ty, &mut still_used);
            if let Some(v) = d.val {
                collect_expr_decl_refs(g, v, &mut still_used);
            }
        }
        for id in wave.keys() {
            if !still_used.contains(id) {
                g.decls[*id as usize].alive = false;
                total_inlined += 1;
            }
        }
    }

    pass1_tree_shake(g, root_vec);
    let rewrites = pass3_normalize(g);
    (total_inlined, rewrites)
}

fn count_subtree_uses(g: &SpineGraph, root: ExprId) -> HashMap<ExprId, u32> {
    let mut counts: HashMap<ExprId, u32> = HashMap::new();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if g.expr_lbv(e) == 0 && g.expr_depth(e) >= 2 && g.expr_size(e) >= 4 {
            *counts.entry(e).or_insert(0) += 1;
        }
        match &g.exprs[e as usize] {
            ExprNode::App(f, a) | ExprNode::Lam(f, a) | ExprNode::ForallE(f, a) => {
                stack.push(*f);
                stack.push(*a);
            }
            ExprNode::LetE(t, v, b) => {
                stack.push(*t);
                stack.push(*v);
                stack.push(*b);
            }
            ExprNode::Proj(_, _, s) => stack.push(*s),
            _ => {}
        }
    }
    counts
}

fn replace_closed_subtree_with_bvar(
    g: &mut SpineGraph,
    e: ExprId,
    target: ExprId,
    depth: u32,
    cache: &mut HashMap<(ExprId, u32), ExprId>,
) -> ExprId {
    if e == target {
        return g.intern_expr(ExprNode::BVar(depth));
    }
    if let Some(&res) = cache.get(&(e, depth)) {
        return res;
    }
    let res = match g.exprs[e as usize].clone() {
        ExprNode::BVar(k) => {
            if k >= depth {
                g.intern_expr(ExprNode::BVar(k + 1))
            } else {
                e
            }
        }
        ExprNode::App(f, a) => {
            let nf = replace_closed_subtree_with_bvar(g, f, target, depth, cache);
            let na = replace_closed_subtree_with_bvar(g, a, target, depth, cache);
            g.intern_expr(ExprNode::App(nf, na))
        }
        ExprNode::Lam(d, b) => {
            let nd = replace_closed_subtree_with_bvar(g, d, target, depth, cache);
            let nb = replace_closed_subtree_with_bvar(g, b, target, depth + 1, cache);
            g.intern_expr(ExprNode::Lam(nd, nb))
        }
        ExprNode::ForallE(d, b) => {
            let nd = replace_closed_subtree_with_bvar(g, d, target, depth, cache);
            let nb = replace_closed_subtree_with_bvar(g, b, target, depth + 1, cache);
            g.intern_expr(ExprNode::ForallE(nd, nb))
        }
        ExprNode::LetE(t, v, b) => {
            let nt = replace_closed_subtree_with_bvar(g, t, target, depth, cache);
            let nv = replace_closed_subtree_with_bvar(g, v, target, depth, cache);
            let nb = replace_closed_subtree_with_bvar(g, b, target, depth + 1, cache);
            g.intern_expr(ExprNode::LetE(nt, nv, nb))
        }
        ExprNode::Proj(ind, idx, s) => {
            let ns = replace_closed_subtree_with_bvar(g, s, target, depth, cache);
            g.intern_expr(ExprNode::Proj(ind, idx, ns))
        }
        _ => e,
    };
    cache.insert((e, depth), res);
    res
}

fn infer_approx_type(g: &mut SpineGraph, e: ExprId) -> Option<ExprId> {
    match g.exprs[e as usize].clone() {
        ExprNode::Sort(lv) => {
            let slv = g.level_succ(lv);
            Some(g.intern_expr(ExprNode::Sort(slv)))
        }
        ExprNode::Const(d, us) => {
            let ty = g.decls[d as usize].ty;
            let mut cache = HashMap::new();
            Some(g.inst_expr_levels(ty, &us, &mut cache))
        }
        ExprNode::App(f, a) => {
            let fty = infer_approx_type(g, f)?;
            if let ExprNode::ForallE(_, body) = g.exprs[fty as usize] {
                Some(g.instantiate(body, a))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Pass 5: Bottom-Up Subtree Clone Mining & Optimal `let`-CSE Sharing + Global Hash-Consing.
pub fn pass5_cse_and_hashcons(g: &mut SpineGraph) -> usize {
    let mut total_cse = 0usize;

    for i in 0..g.decls.len() {
        if !g.decls[i].alive || g.decls[i].kind != DeclKind::Thm {
            continue;
        }
        let mut body = match g.decls[i].val {
            Some(v) => v,
            None => continue,
        };

        loop {
            let counts = count_subtree_uses(g, body);
            let mut best: Option<(ExprId, ExprId, u32)> = None;
            for (sub, uses) in counts {
                if uses < 2 {
                    continue;
                }
                let sz = g.expr_size(sub);
                let cost_inlined = uses.saturating_mul(sz);
                let cost_shared = sz.saturating_add(uses).saturating_add(2);
                if cost_shared < cost_inlined {
                    let saving = cost_inlined - cost_shared;
                    if best.is_none_or(|(_, _, bs)| saving > bs) {
                        if let Some(ty) = infer_approx_type(g, sub) {
                            best = Some((sub, ty, saving));
                        }
                    }
                }
            }
            let Some((target, ty, _)) = best else {
                break;
            };
            let mut cache = HashMap::new();
            let new_body = replace_closed_subtree_with_bvar(g, body, target, 0, &mut cache);
            body = g.intern_expr(ExprNode::LetE(ty, target, new_body));
            total_cse += 1;
        }
        g.decls[i].val = Some(body);
    }

    compact_arenas(g);
    total_cse
}

/// Rebuild level & expr arenas containing only nodes reachable from alive declarations.
pub fn compact_arenas(g: &mut SpineGraph) {
    let mut new_g = SpineGraph::new();
    new_g.from_sbir = g.from_sbir;
    new_g.sbir_header_flags = g.sbir_header_flags;
    new_g.sbir_step_budget = g.sbir_step_budget;
    new_g.sbir_max_limbs = g.sbir_max_limbs;
    new_g.sbir_level_budget = g.sbir_level_budget;
    new_g.sbir_max_ctx_depth = g.sbir_max_ctx_depth;

    fn copy_level(old: &SpineGraph, new_g: &mut SpineGraph, lv: LevelId, cache: &mut HashMap<LevelId, LevelId>) -> LevelId {
        if let Some(&id) = cache.get(&lv) {
            return id;
        }
        let id = match old.levels[lv as usize] {
            LevelNode::Zero => new_g.level_zero(),
            LevelNode::Succ(a) => {
                let na = copy_level(old, new_g, a, cache);
                new_g.level_succ(na)
            }
            LevelNode::Max(a, b) => {
                let na = copy_level(old, new_g, a, cache);
                let nb = copy_level(old, new_g, b, cache);
                new_g.level_max(na, nb)
            }
            LevelNode::IMax(a, b) => {
                let na = copy_level(old, new_g, a, cache);
                let nb = copy_level(old, new_g, b, cache);
                new_g.level_imax(na, nb)
            }
            LevelNode::Param(p) => new_g.level_param(p),
        };
        cache.insert(lv, id);
        id
    }

    fn copy_expr(
        old: &SpineGraph,
        new_g: &mut SpineGraph,
        e: ExprId,
        lv_cache: &mut HashMap<LevelId, LevelId>,
        ex_cache: &mut HashMap<ExprId, ExprId>,
    ) -> ExprId {
        if let Some(&id) = ex_cache.get(&e) {
            return id;
        }
        let id = match &old.exprs[e as usize] {
            ExprNode::BVar(k) => new_g.intern_expr(ExprNode::BVar(*k)),
            ExprNode::Sort(lv) => {
                let nlv = copy_level(old, new_g, *lv, lv_cache);
                new_g.intern_expr(ExprNode::Sort(nlv))
            }
            ExprNode::Const(d, us) => {
                let nus = us.iter().map(|&u| copy_level(old, new_g, u, lv_cache)).collect();
                new_g.intern_expr(ExprNode::Const(*d, nus))
            }
            ExprNode::App(f, a) => {
                let nf = copy_expr(old, new_g, *f, lv_cache, ex_cache);
                let na = copy_expr(old, new_g, *a, lv_cache, ex_cache);
                new_g.intern_expr(ExprNode::App(nf, na))
            }
            ExprNode::Lam(d, b) => {
                let nd = copy_expr(old, new_g, *d, lv_cache, ex_cache);
                let nb = copy_expr(old, new_g, *b, lv_cache, ex_cache);
                new_g.intern_expr(ExprNode::Lam(nd, nb))
            }
            ExprNode::ForallE(d, b) => {
                let nd = copy_expr(old, new_g, *d, lv_cache, ex_cache);
                let nb = copy_expr(old, new_g, *b, lv_cache, ex_cache);
                new_g.intern_expr(ExprNode::ForallE(nd, nb))
            }
            ExprNode::LetE(t, v, b) => {
                let nt = copy_expr(old, new_g, *t, lv_cache, ex_cache);
                let nv = copy_expr(old, new_g, *v, lv_cache, ex_cache);
                let nb = copy_expr(old, new_g, *b, lv_cache, ex_cache);
                new_g.intern_expr(ExprNode::LetE(nt, nv, nb))
            }
            ExprNode::Proj(ind, idx, s) => {
                let ns = copy_expr(old, new_g, *s, lv_cache, ex_cache);
                new_g.intern_expr(ExprNode::Proj(*ind, *idx, ns))
            }
            ExprNode::LitNat(limbs) => new_g.intern_expr(ExprNode::LitNat(limbs.clone())),
            ExprNode::LitBitString { bit_len, words } => new_g.intern_expr(ExprNode::LitBitString {
                bit_len: *bit_len,
                words: words.clone(),
            }),
            ExprNode::LitDyadic {
                m_sign,
                m_words,
                m_exp,
                err_words,
                err_exp,
            } => new_g.intern_expr(ExprNode::LitDyadic {
                m_sign: *m_sign,
                m_words: m_words.clone(),
                m_exp: *m_exp,
                err_words: err_words.clone(),
                err_exp: *err_exp,
            }),
            ExprNode::LitStr(s) => new_g.intern_expr(ExprNode::LitStr(s.clone())),
        };
        ex_cache.insert(e, id);
        id
    }

    let mut lv_cache = HashMap::new();
    let mut ex_cache = HashMap::new();
    for d in &g.decls {
        let mut nd = d.clone();
        if d.alive {
            nd.ty = copy_expr(g, &mut new_g, d.ty, &mut lv_cache, &mut ex_cache);
            nd.val = d.val.map(|v| copy_expr(g, &mut new_g, v, &mut lv_cache, &mut ex_cache));
        }
        new_g.decls.push(nd);
    }
    new_g.name_to_decl = g.name_to_decl.clone();
    *g = new_g;
}

pub fn run_all_passes(
    g: &mut SpineGraph,
    root_vec: &[DeclId],
    schedule: Option<&InlineSchedule>,
) -> CollapseReport {
    let mut rep = CollapseReport {
        initial_decls: g.decls.iter().filter(|d| d.alive).count(),
        initial_exprs: g.exprs.len(),
        ..Default::default()
    };
    let roots: HashSet<DeclId> = root_vec.iter().copied().collect();

    rep.pass1_dead_decls = pass1_tree_shake(g, root_vec);
    let (stripped, merged) = pass2_canonical_dedup(g, &roots);
    rep.pass2_stripped_uparams = stripped;
    rep.pass2_merged_thms = merged;
    rep.pass3_rewrites = pass3_normalize(g);
    let (inlined, post_rewrites) = pass4_inline(g, &roots, root_vec, schedule);
    rep.pass4_inlined_thms = inlined;
    rep.pass3_rewrites += post_rewrites;
    rep.pass5_cse_bindings = pass5_cse_and_hashcons(g);

    rep.final_decls = g.decls.iter().filter(|d| d.alive).count();
    rep.final_exprs = g.exprs.len();
    rep.final_levels = g.levels.len();
    rep.final_proof_nodes = g
        .decls
        .iter()
        .filter(|d| d.alive && d.kind == DeclKind::Thm)
        .filter_map(|d| d.val.map(|v| g.expr_size(v) as u64))
        .sum();
    rep
}
