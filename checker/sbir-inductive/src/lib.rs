//! First-class inductive, constructor, recursor, and quotient admissibility verifier.
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation.

#![no_std]
#![forbid(unsafe_code)]

use sbir_format::{
    DepRec, SbirView, DEP_CTOR, DEP_DEF, DEP_FLAG_ALLOWS_LARGE_ELIM, DEP_FLAG_IS_PROP_IND,
    DEP_INDUCTIVE, DEP_QUOT, DEP_REC, LVL_IMAX, LVL_MAX, LVL_PARAM, LVL_ZERO, NODE_APP,
    NODE_BVAR, NODE_CONST, NODE_LAM, NODE_LET, NODE_PI, NODE_PROJ, NODE_SORT, NONE,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndError {
    BadInductiveTelescope(u32),
    PropInductiveNonZeroSort(u32),
    InvalidLargeElimOnProp(u32),
    BadCtorList(u32),
    CtorInductiveMismatch(u32),
    CtorBadTelescope(u32),
    CtorBadReturnHead(u32),
    CtorBadReturnParam(u32),
    NonStrictlyPositiveField(u32),
    NestedPhantomParamViolation(u32),
    MutualPositiveCycle(u32),
    NonCanonicalIndex(u32),
    RecInductiveMismatch(u32),
    RecBadUniverseCount(u32),
    RecBadSpec(u32),
    RecBadTelescope(u32),
    BadQuotDecl(u32),
    DepthLimitExceeded(u32),
}

const MAX_AST_DEPTH: u32 = 512;
const MAX_ARGS: usize = 64;
const MAX_MUTUAL_DEPTH: usize = 16;

/// Verify every `Inductive`, `Ctor`, `Rec`, and `Quot` declaration in `DEPS`.
pub fn check_all_inductives(view: &SbirView<'_>) -> Result<u32, IndError> {
    let mut checked = 0u32;
    for dep_id in 0..view.dep_count() {
        let Some(dep) = view.dep(dep_id) else {
            return Err(IndError::BadInductiveTelescope(dep_id));
        };
        match dep.kind {
            DEP_INDUCTIVE => {
                check_inductive(view, dep_id, &dep)?;
                checked += 1;
            }
            DEP_CTOR => {
                check_ctor(view, dep_id, &dep)?;
                checked += 1;
            }
            DEP_REC => {
                check_rec(view, dep_id, &dep, false)?;
                checked += 1;
            }
            DEP_QUOT => {
                check_quot(view, dep_id, &dep)?;
                checked += 1;
            }
            _ => {}
        }
    }
    Ok(checked)
}

/// Strict declaration-level check invoked by `D_DECL` for inductive/ctor/rec/quot records.
pub fn check_decl_inductive(view: &SbirView<'_>, dep_id: u32, dep: &DepRec) -> Result<(), IndError> {
    match dep.kind {
        DEP_INDUCTIVE => check_inductive(view, dep_id, dep),
        DEP_CTOR => check_ctor(view, dep_id, dep),
        DEP_REC => check_rec(view, dep_id, dep, true),
        DEP_QUOT => check_quot(view, dep_id, dep),
        _ => Ok(()),
    }
}

fn check_inductive(view: &SbirView<'_>, dep_id: u32, dep: &DepRec) -> Result<(), IndError> {
    let np = dep.aux0;
    let ni = dep.aux1;
    let num_ctors = dep.aux2;
    if dep.val_node != NONE {
        return Err(IndError::BadInductiveTelescope(dep_id));
    }
    if dep.spec_len != num_ctors {
        return Err(IndError::BadCtorList(dep_id));
    }

    // Peel np + ni Pi binders; body must be Sort(u).
    let mut cur = dep.ty_node;
    let total_binders = np
        .checked_add(ni)
        .ok_or(IndError::BadInductiveTelescope(dep_id))?;
    if total_binders as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(dep_id));
    }
    for _ in 0..total_binders {
        let n = view
            .node(cur)
            .ok_or(IndError::BadInductiveTelescope(dep_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::BadInductiveTelescope(dep_id));
        }
        cur = n.b;
    }
    let ret = view
        .node(cur)
        .ok_or(IndError::BadInductiveTelescope(dep_id))?;
    if ret.tag != NODE_SORT {
        return Err(IndError::BadInductiveTelescope(dep_id));
    }

    let is_prop = (dep.flags & DEP_FLAG_IS_PROP_IND) != 0;
    let allows_large = (dep.flags & DEP_FLAG_ALLOWS_LARGE_ELIM) != 0;
    let sort_is_zero = level_is_zero_ind(view, ret.a, 0)?;
    if sort_is_zero && !is_prop {
        return Err(IndError::PropInductiveNonZeroSort(dep_id));
    }
    if is_prop {
        if !sort_is_zero {
            return Err(IndError::PropInductiveNonZeroSort(dep_id));
        }
        // Large elimination from Prop is only allowed if <= 1 constructor (e.g. False, True, Eq, And).
        // Multi-constructor Prop inductives (Or, etc.) cannot eliminate into Type.
        if allows_large && num_ctors > 1 {
            return Err(IndError::InvalidLargeElimOnProp(dep_id));
        }
    }

    // Verify constructor list entries are unique and point to valid DEP_CTORs belonging to this inductive.
    for idx in 0..num_ctors {
        let ctor_id = view
            .list_elem(dep.spec_off + idx)
            .ok_or(IndError::BadCtorList(dep_id))?;
        for prev in 0..idx {
            if view.list_elem(dep.spec_off + prev) == Some(ctor_id) {
                return Err(IndError::BadCtorList(dep_id));
            }
        }
        let ctor = view.dep(ctor_id).ok_or(IndError::BadCtorList(dep_id))?;
        if ctor.kind != DEP_CTOR || ctor.aux0 != dep_id || ctor.aux1 != idx {
            return Err(IndError::BadCtorList(dep_id));
        }
        // If Prop inductive with 1 ctor claims large elim, forbid non-Prop fields
        // (allows Eq.refl / True.intro / False / And, rejects Exists).
        if is_prop && allows_large && ctor.aux2 > 0 {
            if (ctor.flags & DEP_FLAG_IS_PROP_IND) == 0 {
                return Err(IndError::InvalidLargeElimOnProp(dep_id));
            }
            check_subsingleton_ctor_fields(view, dep_id, np, ctor.aux2, ctor.ty_node)?;
        }
    }
    Ok(())
}

/// Verify that every field of a 1-constructor Prop inductive claiming large elimination
/// is non-data (lives in Prop, not Type/Sort). Rejects `Exists`-like inductives even if
/// `DEP_FLAG_IS_PROP_IND` is forged on the constructor.
fn check_subsingleton_ctor_fields(
    view: &SbirView<'_>,
    ind_id: u32,
    np: u32,
    nf: u32,
    ctor_ty: u32,
) -> Result<(), IndError> {
    if np as usize > MAX_ARGS || nf as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(ind_id));
    }
    let ind = view
        .dep(ind_id)
        .ok_or(IndError::InvalidLargeElimOnProp(ind_id))?;
    let ni = ind.aux1;
    let mut param_doms = [0u32; MAX_ARGS];
    let mut cur = ctor_ty;
    for p in 0..np {
        let n = view
            .node(cur)
            .ok_or(IndError::InvalidLargeElimOnProp(ind_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::InvalidLargeElimOnProp(ind_id));
        }
        param_doms[p as usize] = n.a;
        cur = n.b;
    }
    let mut field_is_prop = [false; MAX_ARGS];
    let mut all_prop = true;
    for f in 0..nf {
        let n = view
            .node(cur)
            .ok_or(IndError::InvalidLargeElimOnProp(ind_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::InvalidLargeElimOnProp(ind_id));
        }
        let is_p = is_prop_type_in_ctor(view, n.a, &param_doms, np, f, 0);
        field_is_prop[f as usize] = is_p;
        if !is_p {
            all_prop = false;
        }
        cur = n.b;
    }
    if all_prop {
        return Ok(());
    }
    // Any non-Prop field must appear directly as an index argument in the constructor's
    // return type `I params... indices...` (e.g., `x : alpha` in `Acc.intro x h : Acc r x`).
    if ni == 0 || ni as usize > MAX_ARGS {
        return Err(IndError::InvalidLargeElimOnProp(ind_id));
    }
    let mut ret_indices = [0u32; MAX_ARGS];
    let mut total_args = 0u32;
    let mut head = cur;
    let mut steps = 0u32;
    loop {
        if steps > MAX_AST_DEPTH {
            return Err(IndError::DepthLimitExceeded(ind_id));
        }
        let hn = view
            .node(head)
            .ok_or(IndError::InvalidLargeElimOnProp(ind_id))?;
        if hn.tag == NODE_APP {
            if total_args < ni {
                ret_indices[total_args as usize] = hn.b;
            }
            total_args += 1;
            head = hn.a;
            steps += 1;
        } else if hn.tag == NODE_CONST && hn.a == ind_id {
            break;
        } else {
            return Err(IndError::InvalidLargeElimOnProp(ind_id));
        }
    }
    if total_args != np + ni {
        return Err(IndError::InvalidLargeElimOnProp(ind_id));
    }
    for f in 0..nf {
        if !field_is_prop[f as usize] {
            let target_bvar = nf - 1 - f;
            let in_index = (0..ni).any(|i| {
                matches!(
                    view.node(ret_indices[i as usize]),
                    Some(n) if n.tag == NODE_BVAR && n.a == target_bvar
                )
            });
            if !in_index {
                return Err(IndError::InvalidLargeElimOnProp(ind_id));
            }
        }
    }
    Ok(())
}

fn level_is_zero_ind(view: &SbirView<'_>, lv_id: u32, depth: u32) -> Result<bool, IndError> {
    if depth > MAX_AST_DEPTH {
        return Err(IndError::DepthLimitExceeded(lv_id));
    }
    let lv = view
        .level(lv_id)
        .ok_or(IndError::PropInductiveNonZeroSort(lv_id))?;
    match lv.tag {
        LVL_ZERO => Ok(true),
        LVL_MAX => Ok(level_is_zero_ind(view, lv.a, depth + 1)?
            && level_is_zero_ind(view, lv.b, depth + 1)?),
        LVL_IMAX => level_is_zero_ind(view, lv.b, depth + 1),
        _ => Ok(false),
    }
}

/// If `node_id` is `f x` where `f` is `λ _. #0` (`outParam`) or `f x _` where `f`
/// is `λ _ _. #1` (`autoParam` / `optParam`), return `Some(x)`.
fn unwrap_transparent_param_wrapper(view: &SbirView<'_>, node_id: u32) -> Option<u32> {
    let n1 = view.node(node_id)?;
    if n1.tag != NODE_APP {
        return None;
    }
    let h1 = view.node(n1.a)?;
    if h1.tag == NODE_CONST {
        let dep = view.dep(h1.a)?;
        if dep.kind == DEP_DEF && dep.val_node != NONE {
            let lam = view.node(dep.val_node)?;
            if lam.tag == NODE_LAM {
                let body = view.node(lam.b)?;
                if body.tag == NODE_BVAR && body.a == 0 {
                    return Some(n1.b);
                }
            }
        }
        return None;
    }
    if h1.tag == NODE_APP {
        let h2 = view.node(h1.a)?;
        if h2.tag == NODE_CONST {
            let dep = view.dep(h2.a)?;
            if dep.kind == DEP_DEF && dep.val_node != NONE {
                let l1 = view.node(dep.val_node)?;
                if l1.tag == NODE_LAM {
                    let l2 = view.node(l1.b)?;
                    if l2.tag == NODE_LAM {
                        let body = view.node(l2.b)?;
                        if body.tag == NODE_BVAR && body.a == 1 {
                            return Some(h1.b);
                        }
                    }
                }
            }
        }
    }
    None
}

fn pi_telescope_ends_in_prop(view: &SbirView<'_>, mut cur: u32, expected_arrows: u32) -> bool {
    let mut arrows = 0u32;
    let mut steps = 0u32;
    loop {
        if steps > MAX_AST_DEPTH {
            return false;
        }
        steps += 1;
        if let Some(inner) = unwrap_transparent_param_wrapper(view, cur) {
            cur = inner;
            continue;
        }
        let Some(n) = view.node(cur) else {
            return false;
        };
        if n.tag == NODE_PI {
            arrows += 1;
            cur = n.b;
        } else if n.tag == NODE_SORT {
            return arrows == expected_arrows
                && matches!(level_is_zero_ind(view, n.a, 0), Ok(true));
        } else {
            return false;
        }
    }
}

fn const_app_is_prop(view: &SbirView<'_>, dep_id: u32, steps: u32) -> bool {
    let Some(dep) = view.dep(dep_id) else {
        return false;
    };
    if dep.kind == DEP_INDUCTIVE && (dep.flags & DEP_FLAG_IS_PROP_IND) != 0 {
        return true;
    }
    pi_telescope_ends_in_prop(view, dep.ty_node, steps)
}

fn is_prop_type_in_ctor(
    view: &SbirView<'_>,
    node_id: u32,
    param_doms: &[u32; MAX_ARGS],
    np: u32,
    f: u32,
    depth: u32,
) -> bool {
    if depth > MAX_AST_DEPTH {
        return false;
    }
    if let Some(inner) = unwrap_transparent_param_wrapper(view, node_id) {
        return is_prop_type_in_ctor(view, inner, param_doms, np, f, depth + 1);
    }
    let Some(dom) = view.node(node_id) else {
        return false;
    };
    match dom.tag {
        NODE_BVAR => {
            if dom.a >= f {
                let offset_in_params = dom.a - f;
                if offset_in_params < np {
                    let p = np - 1 - offset_in_params;
                    let Some(p_dom) = view.node(param_doms[p as usize]) else {
                        return false;
                    };
                    if p_dom.tag != NODE_SORT {
                        return false;
                    }
                    return matches!(level_is_zero_ind(view, p_dom.a, 0), Ok(true));
                }
            }
            false
        }
        NODE_PI => is_prop_type_in_ctor(view, dom.b, param_doms, np, f + 1, depth + 1),
        NODE_CONST => const_app_is_prop(view, dom.a, 0),
        NODE_APP => {
            let mut head = node_id;
            let mut steps = 0u32;
            loop {
                if steps > MAX_AST_DEPTH {
                    return false;
                }
                let Some(hn) = view.node(head) else {
                    return false;
                };
                if hn.tag == NODE_APP {
                    head = hn.a;
                    steps += 1;
                } else if hn.tag == NODE_BVAR {
                    // `r a1 .. ak` where `r` is an inductive parameter whose
                    // type is `A1 -> .. -> Ak -> Prop` (exactly `k` arrows):
                    // the application is a proposition (e.g. `Equivalence r`).
                    if hn.a < f {
                        return false;
                    }
                    let offset_in_params = hn.a - f;
                    if offset_in_params >= np {
                        return false;
                    }
                    let p = np - 1 - offset_in_params;
                    return pi_telescope_ends_in_prop(view, param_doms[p as usize], steps);
                } else if hn.tag == NODE_CONST {
                    return const_app_is_prop(view, hn.a, steps);
                } else {
                    return false;
                }
            }
        }
        _ => false,
    }
}

fn check_ctor(view: &SbirView<'_>, ctor_id: u32, ctor: &DepRec) -> Result<(), IndError> {
    let ind_id = ctor.aux0;
    let ctor_idx = ctor.aux1;
    let nf = ctor.aux2;
    if ctor.val_node != NONE {
        return Err(IndError::CtorBadTelescope(ctor_id));
    }

    let ind = view
        .dep(ind_id)
        .ok_or(IndError::CtorInductiveMismatch(ctor_id))?;
    if ind.kind != DEP_INDUCTIVE
        || ctor.num_uparams != ind.num_uparams
        || ctor_idx >= ind.aux2
        || view.list_elem(ind.spec_off + ctor_idx) != Some(ctor_id)
    {
        return Err(IndError::CtorInductiveMismatch(ctor_id));
    }

    let np = ind.aux0;
    let ni = ind.aux1;

    // Peel np parameter binders.
    let mut visited_param = [0u32; MAX_MUTUAL_DEPTH];
    visited_param[0] = ind_id;
    let mut cur = ctor.ty_node;
    for _ in 0..np {
        let n = view.node(cur).ok_or(IndError::CtorBadTelescope(ctor_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::CtorBadTelescope(ctor_id));
        }
        // Parameters themselves may not mention the inductive type.
        if mentions_dep(view, n.a, ind_id, 0, &mut visited_param, 1)? {
            return Err(IndError::NonStrictlyPositiveField(ctor_id));
        }
        cur = n.b;
    }

    // Peel nf field binders and enforce strict positivity + mutual cycle guard on each field domain.
    let mut visited = [0u32; MAX_MUTUAL_DEPTH];
    visited[0] = ind_id;
    for field_idx in 0..nf {
        let n = view.node(cur).ok_or(IndError::CtorBadTelescope(ctor_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::CtorBadTelescope(ctor_id));
        }
        check_strictly_positive_field(
            view,
            n.a,
            ind_id,
            ind.num_uparams,
            np,
            ni,
            field_idx,
            0,
            ctor_id,
            0,
            &mut visited,
            1,
        )?;
        cur = n.b;
    }

    // Verify return type is `Const(ind_id, [Param(0)..Param(k-1)])` applied to `np + ni` args,
    // with the first `np` args being the exact parameter BVars (`nf + np - 1 - p`).
    let total_args = np
        .checked_add(ni)
        .ok_or(IndError::CtorBadReturnHead(ctor_id))?;
    let mut args = [0u32; MAX_ARGS];
    if total_args as usize > args.len() {
        return Err(IndError::DepthLimitExceeded(ctor_id));
    }
    let mut head = cur;
    for rev in 0..total_args {
        let n = view.node(head).ok_or(IndError::CtorBadReturnHead(ctor_id))?;
        if n.tag != NODE_APP {
            return Err(IndError::CtorBadReturnHead(ctor_id));
        }
        args[(total_args - 1 - rev) as usize] = n.b;
        head = n.a;
    }
    let hn = view.node(head).ok_or(IndError::CtorBadReturnHead(ctor_id))?;
    if hn.tag != NODE_CONST || hn.a != ind_id || hn.c != ind.num_uparams as u32 {
        return Err(IndError::CtorBadReturnHead(ctor_id));
    }
    check_param_levels(view, hn.b, hn.c, ctor_id)?;
    for p in 0..np {
        let arg_node = view
            .node(args[p as usize])
            .ok_or(IndError::CtorBadReturnParam(ctor_id))?;
        let expected_bvar = nf + (np - 1 - p);
        if arg_node.tag != NODE_BVAR || arg_node.a != expected_bvar {
            return Err(IndError::CtorBadReturnParam(ctor_id));
        }
    }
    // Index expressions in return type must not mention `ind_id` and must not have dangling BVars.
    let max_lbv = np.saturating_add(nf);
    for idx_pos in np..total_args {
        let idx_node = args[idx_pos as usize];
        let n = view
            .node(idx_node)
            .ok_or(IndError::NonCanonicalIndex(ctor_id))?;
        if n.lbv > max_lbv {
            return Err(IndError::NonCanonicalIndex(ctor_id));
        }
        if mentions_dep(view, idx_node, ind_id, 0, &mut visited, 1)? {
            return Err(IndError::NonStrictlyPositiveField(ctor_id));
        }
    }

    Ok(())
}

fn check_param_levels(
    view: &SbirView<'_>,
    list_off: u32,
    count: u32,
    err_dep: u32,
) -> Result<(), IndError> {
    for u in 0..count {
        let lv_id = view
            .list_elem(list_off + u)
            .ok_or(IndError::CtorBadReturnHead(err_dep))?;
        let lv = view
            .level(lv_id)
            .ok_or(IndError::CtorBadReturnHead(err_dep))?;
        if lv.tag != LVL_PARAM || lv.a != u {
            return Err(IndError::CtorBadReturnHead(err_dep));
        }
    }
    Ok(())
}

/// Strict positivity check on a constructor field type:
/// - `ind_id` may never appear in any Pi domain (negative position).
/// - `ind_id` may never appear inside arguments to another constant/inductive (blocks
///   nested phantom-parameter soundness bugs like Lean #14576).
/// - `ind_id` may only appear as the head of the final return type (after 0+ non-`ind` Pi domains).
/// - Mutual inductive references are checked for negative cycles.
#[allow(clippy::too_many_arguments)]
fn check_strictly_positive_field(
    view: &SbirView<'_>,
    node_id: u32,
    ind_id: u32,
    ind_uparams: u16,
    np: u32,
    ni: u32,
    field_idx: u32,
    pi_depth: u32,
    ctor_id: u32,
    depth: u32,
    visited: &mut [u32; MAX_MUTUAL_DEPTH],
    visited_len: usize,
) -> Result<(), IndError> {
    if depth > MAX_AST_DEPTH {
        return Err(IndError::DepthLimitExceeded(ctor_id));
    }
    let n = view
        .node(node_id)
        .ok_or(IndError::NonStrictlyPositiveField(ctor_id))?;
    match n.tag {
        NODE_PI => {
            if mentions_dep(view, n.a, ind_id, 0, visited, visited_len)? {
                return Err(IndError::NonStrictlyPositiveField(ctor_id));
            }
            check_strictly_positive_field(
                view,
                n.b,
                ind_id,
                ind_uparams,
                np,
                ni,
                field_idx,
                pi_depth + 1,
                ctor_id,
                depth + 1,
                visited,
                visited_len,
            )
        }
        NODE_APP => {
            // Unwind application spine. If head is `Const(ind_id, us)`, verify universe args,
            // uniform parameter BVars, and that no argument mentions `ind_id`.
            // If head is a previously-declared `DEP_INDUCTIVE` container, allow `ind_id` only in
            // strictly-positive parameter positions (never in indices).
            // Otherwise, NEITHER head NOR any argument may mention `ind_id` (guards against #14576).
            let mut args = [0u32; MAX_ARGS];
            let mut arg_count = 0usize;
            let mut head = node_id;
            let mut steps = 0u32;
            loop {
                if steps > MAX_AST_DEPTH {
                    return Err(IndError::DepthLimitExceeded(ctor_id));
                }
                let hn = view
                    .node(head)
                    .ok_or(IndError::NonStrictlyPositiveField(ctor_id))?;
                if hn.tag == NODE_APP {
                    if arg_count >= MAX_ARGS {
                        return Err(IndError::DepthLimitExceeded(ctor_id));
                    }
                    args[arg_count] = hn.b;
                    arg_count += 1;
                    head = hn.a;
                    steps += 1;
                } else {
                    if hn.tag == NODE_CONST && hn.a == ind_id {
                        for &arg_id in &args[..arg_count] {
                            if mentions_dep(view, arg_id, ind_id, 0, visited, visited_len)? {
                                return Err(IndError::NestedPhantomParamViolation(ctor_id));
                            }
                        }
                        if hn.c != ind_uparams as u32 {
                            return Err(IndError::CtorBadReturnHead(ctor_id));
                        }
                        check_param_levels(view, hn.b, hn.c, ctor_id)?;
                        let total_args = np
                            .checked_add(ni)
                            .ok_or(IndError::CtorBadReturnParam(ctor_id))?;
                        if arg_count != total_args as usize {
                            return Err(IndError::CtorBadReturnParam(ctor_id));
                        }
                        for p in 0..np {
                            let arg_node_id = args[arg_count - 1 - p as usize];
                            let arg_node = view
                                .node(arg_node_id)
                                .ok_or(IndError::CtorBadReturnParam(ctor_id))?;
                            let expected_bvar = pi_depth + field_idx + (np - 1 - p);
                            if arg_node.tag != NODE_BVAR || arg_node.a != expected_bvar {
                                return Err(IndError::CtorBadReturnParam(ctor_id));
                            }
                        }
                        return Ok(());
                    }
                    if hn.tag == NODE_CONST {
                        if let Some(c_dep) = view.dep(hn.a) {
                            if c_dep.kind == DEP_INDUCTIVE
                                && arg_count == (c_dep.aux0 + c_dep.aux1) as usize
                            {
                                // Index arguments (first `c_dep.aux1` in `args`) must not mention `ind_id`.
                                for &idx_arg in &args[..c_dep.aux1 as usize] {
                                    if mentions_dep(view, idx_arg, ind_id, 0, visited, visited_len)? {
                                        return Err(IndError::NestedPhantomParamViolation(ctor_id));
                                    }
                                }
                                // Parameter arguments mentioning `ind_id` must themselves be strictly positive.
                                for p in 0..c_dep.aux0 as usize {
                                    let p_arg = args[arg_count - 1 - p];
                                    if mentions_dep(view, p_arg, ind_id, 0, visited, visited_len)? {
                                        check_strictly_positive_field(
                                            view,
                                            p_arg,
                                            ind_id,
                                            ind_uparams,
                                            np,
                                            ni,
                                            field_idx,
                                            pi_depth,
                                            ctor_id,
                                            depth + 1,
                                            visited,
                                            visited_len,
                                        )?;
                                    }
                                }
                                check_other_dep_ref(view, hn.a, ind_id, ctor_id, visited, visited_len)?;
                                return Ok(());
                            }
                        }
                    }
                    for &arg_id in &args[..arg_count] {
                        if mentions_dep(view, arg_id, ind_id, 0, visited, visited_len)? {
                            return Err(IndError::NestedPhantomParamViolation(ctor_id));
                        }
                    }
                    if mentions_dep(view, head, ind_id, 0, visited, visited_len)? {
                        return Err(IndError::NonStrictlyPositiveField(ctor_id));
                    }
                    if hn.tag == NODE_CONST {
                        check_other_dep_ref(view, hn.a, ind_id, ctor_id, visited, visited_len)?;
                    }
                    return Ok(());
                }
            }
        }
        NODE_CONST => {
            if n.a == ind_id {
                if np != 0 || ni != 0 || n.c != ind_uparams as u32 {
                    return Err(IndError::CtorBadReturnParam(ctor_id));
                }
                check_param_levels(view, n.b, n.c, ctor_id)?;
            } else {
                check_other_dep_ref(view, n.a, ind_id, ctor_id, visited, visited_len)?;
            }
            Ok(())
        }
        _ => {
            if mentions_dep(view, node_id, ind_id, 0, visited, visited_len)? {
                return Err(IndError::NonStrictlyPositiveField(ctor_id));
            }
            Ok(())
        }
    }
}

/// Check a `NODE_CONST(other_dep)` reference in a constructor field:
/// - If `other_dep` is `DEP_INDUCTIVE`, check mutual positivity.
/// - If `other_dep` is `DEP_DEF` with `val_node != NONE`, unfold it (peeling outer lambdas)
///   and check positivity / `mentions_dep` so `def F := Bad -> False` is rejected.
fn check_other_dep_ref(
    view: &SbirView<'_>,
    other_dep: u32,
    target_ind: u32,
    ctor_id: u32,
    visited: &mut [u32; MAX_MUTUAL_DEPTH],
    visited_len: usize,
) -> Result<(), IndError> {
    let Some(dep) = view.dep(other_dep) else {
        return Ok(());
    };
    if dep.kind == DEP_DEF && dep.val_node != NONE {
        if visited[..visited_len].contains(&other_dep) {
            return Ok(());
        }
        if visited_len >= MAX_MUTUAL_DEPTH {
            return Err(IndError::MutualPositiveCycle(ctor_id));
        }
        visited[visited_len] = other_dep;
        let mut body = dep.val_node;
        let mut lam_steps = 0u32;
        while let Some(bn) = view.node(body) {
            if bn.tag == NODE_LAM && lam_steps < MAX_AST_DEPTH {
                body = bn.b;
                lam_steps += 1;
            } else {
                break;
            }
        }
        return check_strictly_positive_field(
            view,
            body,
            target_ind,
            0,
            0,
            0,
            0,
            0,
            ctor_id,
            0,
            visited,
            visited_len + 1,
        );
    }
    if dep.kind != DEP_INDUCTIVE {
        return Ok(());
    }
    if visited[..visited_len].contains(&other_dep) {
        return Ok(());
    }
    if visited_len >= MAX_MUTUAL_DEPTH {
        return Err(IndError::MutualPositiveCycle(ctor_id));
    }
    visited[visited_len] = other_dep;
    let np = dep.aux0;
    let num_ctors = dep.aux2;
    let (target_uparams, target_np, target_ni) = match view.dep(target_ind) {
        Some(t) if t.kind == DEP_INDUCTIVE => (t.num_uparams, t.aux0, t.aux1),
        _ => (dep.num_uparams, dep.aux0, dep.aux1),
    };
    for idx in 0..num_ctors {
        let Some(c_id) = view.list_elem(dep.spec_off + idx) else {
            continue;
        };
        let Some(c) = view.dep(c_id) else {
            continue;
        };
        if c.kind != DEP_CTOR {
            continue;
        }
        let mut cur = c.ty_node;
        for _ in 0..np {
            let Some(pn) = view.node(cur) else {
                break;
            };
            if pn.tag != NODE_PI {
                break;
            }
            if mentions_dep(view, pn.a, target_ind, 0, visited, visited_len + 1)? {
                return Err(IndError::MutualPositiveCycle(ctor_id));
            }
            cur = pn.b;
        }
        for f_idx in 0..c.aux2 {
            let Some(fn_node) = view.node(cur) else {
                break;
            };
            if fn_node.tag != NODE_PI {
                break;
            }
            check_strictly_positive_field(
                view,
                fn_node.a,
                target_ind,
                target_uparams,
                target_np,
                target_ni,
                f_idx,
                0,
                ctor_id,
                0,
                visited,
                visited_len + 1,
            )?;
            cur = fn_node.b;
        }
    }
    Ok(())
}

fn mentions_dep(
    view: &SbirView<'_>,
    node_id: u32,
    target_dep: u32,
    depth: u32,
    visited: &mut [u32; MAX_MUTUAL_DEPTH],
    visited_len: usize,
) -> Result<bool, IndError> {
    if depth > MAX_AST_DEPTH {
        return Err(IndError::DepthLimitExceeded(target_dep));
    }
    let n = view
        .node(node_id)
        .ok_or(IndError::NonStrictlyPositiveField(target_dep))?;
    match n.tag {
        NODE_CONST => {
            if n.a == target_dep {
                return Ok(true);
            }
            if let Some(dep) = view.dep(n.a) {
                if dep.kind == DEP_DEF
                    && dep.val_node != NONE
                    && !visited[..visited_len].contains(&n.a)
                    && visited_len < MAX_MUTUAL_DEPTH
                {
                    visited[visited_len] = n.a;
                    return mentions_dep(
                        view,
                        dep.val_node,
                        target_dep,
                        depth + 1,
                        visited,
                        visited_len + 1,
                    );
                }
            }
            Ok(false)
        }
        NODE_APP | NODE_LAM | NODE_PI => {
            if mentions_dep(view, n.a, target_dep, depth + 1, visited, visited_len)? {
                return Ok(true);
            }
            mentions_dep(view, n.b, target_dep, depth + 1, visited, visited_len)
        }
        NODE_LET => {
            if mentions_dep(view, n.a, target_dep, depth + 1, visited, visited_len)?
                || mentions_dep(view, n.b, target_dep, depth + 1, visited, visited_len)?
            {
                return Ok(true);
            }
            mentions_dep(view, n.c, target_dep, depth + 1, visited, visited_len)
        }
        NODE_PROJ => {
            if n.a == target_dep {
                return Ok(true);
            }
            mentions_dep(view, n.c, target_dep, depth + 1, visited, visited_len)
        }
        _ => Ok(false),
    }
}

fn check_rec(
    view: &SbirView<'_>,
    rec_id: u32,
    rec: &DepRec,
    _require_full_ty: bool,
) -> Result<(), IndError> {
    let ind_id = rec.aux0;
    let np = rec.aux1;
    let ni = rec.aux2;
    if rec.val_node != NONE {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let ind = view
        .dep(ind_id)
        .ok_or(IndError::RecInductiveMismatch(rec_id))?;
    if ind.kind != DEP_INDUCTIVE || ind.aux0 != np || ind.aux1 != ni {
        return Err(IndError::RecInductiveMismatch(rec_id));
    }
    let large_elim = (ind.flags & DEP_FLAG_ALLOWS_LARGE_ELIM) != 0
        || (ind.flags & DEP_FLAG_IS_PROP_IND) == 0;
    let expected_uparams = if large_elim {
        ind.num_uparams
            .checked_add(1)
            .ok_or(IndError::RecBadUniverseCount(rec_id))?
    } else {
        ind.num_uparams
    };
    if rec.num_uparams != expected_uparams {
        return Err(IndError::RecBadUniverseCount(rec_id));
    }
    // spec[0] = num_minors == ind.aux2, spec[1] = num_motives >= 1
    if rec.spec_len < 2 {
        return Err(IndError::RecBadSpec(rec_id));
    }
    let num_minors = view
        .list_elem(rec.spec_off)
        .ok_or(IndError::RecBadSpec(rec_id))?;
    let num_motives = view
        .list_elem(rec.spec_off + 1)
        .ok_or(IndError::RecBadSpec(rec_id))?;
    if num_minors != ind.aux2 || num_motives == 0 {
        return Err(IndError::RecBadSpec(rec_id));
    }

    let ty_head = view
        .node(rec.ty_node)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if ty_head.tag != NODE_PI {
        return Err(IndError::RecBadTelescope(rec_id));
    }

    check_rec_telescope(view, rec_id, &ind, rec, num_minors, num_motives, large_elim)
}

fn check_rec_telescope(
    view: &SbirView<'_>,
    rec_id: u32,
    ind: &DepRec,
    rec: &DepRec,
    num_minors: u32,
    num_motives: u32,
    large_elim: bool,
) -> Result<(), IndError> {
    let ind_id = rec.aux0;
    let np = rec.aux1;
    let ni = rec.aux2;
    let mut cur = rec.ty_node;

    // 1. Peel `np` parameter binders.
    for _ in 0..np {
        let n = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        cur = n.b;
    }

    // 2. Peel `num_motives` motive binders and validate the primary motive.
    for m_idx in 0..num_motives {
        let n = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        if m_idx == 0 {
            check_motive_type(view, rec_id, ind_id, ind.num_uparams, np, ni, n.a, large_elim)?;
        }
        cur = n.b;
    }

    // 3. Peel `num_minors` minor premise binders and validate each against its ctor.
    for c_idx in 0..num_minors {
        let n = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        check_minor_type(
            view,
            rec_id,
            ind,
            ind_id,
            np,
            ni,
            num_motives,
            c_idx,
            n.a,
            large_elim,
        )?;
        cur = n.b;
    }

    // 4. Peel `ni` index binders.
    for _ in 0..ni {
        let n = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        cur = n.b;
    }

    // 5. Peel major premise binder: `major_dom -> ret`.
    let major_pi = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
    if major_pi.tag != NODE_PI {
        return Err(IndError::RecBadTelescope(rec_id));
    }

    // Validate major premise domain is `Const(ind_id, ...)` applied to `np + ni` args,
    // with the first `np` args being the parameter BVars.
    let total_args = np
        .checked_add(ni)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if total_args as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(rec_id));
    }
    let mut maj_args = [0u32; MAX_ARGS];
    let mut head = major_pi.a;
    for rev in 0..total_args {
        let n = view.node(head).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_APP {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        maj_args[(total_args - 1 - rev) as usize] = n.b;
        head = n.a;
    }
    let hn = view.node(head).ok_or(IndError::RecBadTelescope(rec_id))?;
    if hn.tag != NODE_CONST || hn.a != ind_id || hn.c != ind.num_uparams as u32 {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let param_shift = num_motives
        .checked_add(num_minors)
        .and_then(|v| v.checked_add(ni))
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    for p in 0..np {
        let arg = view
            .node(maj_args[p as usize])
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        let expected_bvar = param_shift + (np - 1 - p);
        if arg.tag != NODE_BVAR || arg.a != expected_bvar {
            return Err(IndError::RecBadTelescope(rec_id));
        }
    }
    for j in 0..ni {
        let arg = view
            .node(maj_args[(np + j) as usize])
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        let expected_bvar = ni - 1 - j;
        if arg.tag != NODE_BVAR || arg.a != expected_bvar {
            return Err(IndError::RecBadTelescope(rec_id));
        }
    }

    // 6. Validate return type is `motive` applied to `ni` indices and `major` (`BVar(0)`).
    let mut ret_head = major_pi.b;
    let ret_arg_count = ni
        .checked_add(1)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if ret_arg_count as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(rec_id));
    }
    let mut ret_args = [0u32; MAX_ARGS];
    for rev in 0..ret_arg_count {
        let n = view
            .node(ret_head)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_APP {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        ret_args[(ret_arg_count - 1 - rev) as usize] = n.b;
        ret_head = n.a;
    }
    let motive_var = view
        .node(ret_head)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    let expected_motive_bvar = num_minors + ni + 1;
    if motive_var.tag != NODE_BVAR || motive_var.a != expected_motive_bvar {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let major_var = view
        .node(ret_args[ni as usize])
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if major_var.tag != NODE_BVAR || major_var.a != 0 {
        return Err(IndError::RecBadTelescope(rec_id));
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_motive_type(
    view: &SbirView<'_>,
    rec_id: u32,
    ind_id: u32,
    ind_uparams: u16,
    np: u32,
    ni: u32,
    motive_ty: u32,
    large_elim: bool,
) -> Result<(), IndError> {
    let mut cur = motive_ty;
    for _ in 0..ni {
        let n = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        cur = n.b;
    }
    let maj_pi = view.node(cur).ok_or(IndError::RecBadTelescope(rec_id))?;
    if maj_pi.tag != NODE_PI {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let total_args = np
        .checked_add(ni)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    let mut head = maj_pi.a;
    for _ in 0..total_args {
        let n = view.node(head).ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_APP {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        head = n.a;
    }
    let hn = view.node(head).ok_or(IndError::RecBadTelescope(rec_id))?;
    if hn.tag != NODE_CONST || hn.a != ind_id || hn.c != ind_uparams as u32 {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let sort_node = view
        .node(maj_pi.b)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if sort_node.tag != NODE_SORT {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    let lv = view
        .level(sort_node.a)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if large_elim {
        if lv.tag != LVL_PARAM || lv.a != 0 {
            return Err(IndError::RecBadUniverseCount(rec_id));
        }
    } else if lv.tag != LVL_ZERO {
        return Err(IndError::InvalidLargeElimOnProp(rec_id));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_minor_type(
    view: &SbirView<'_>,
    rec_id: u32,
    ind: &DepRec,
    ind_id: u32,
    np: u32,
    ni: u32,
    num_motives: u32,
    c_idx: u32,
    minor_ty: u32,
    large_elim: bool,
) -> Result<(), IndError> {
    let ctor_id = view
        .list_elem(ind.spec_off + c_idx)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    let ctor = view
        .dep(ctor_id)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    let nf = ctor.aux2;
    let shift_m = c_idx + num_motives;
    let lvl_offset = if large_elim { 1u32 } else { 0u32 };

    let mut ctor_cur = ctor.ty_node;
    for _ in 0..np {
        let n = view
            .node(ctor_cur)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        ctor_cur = n.b;
    }

    let mut minor_cur = minor_ty;
    let mut rec_fields = [(0u32, 0u32); MAX_ARGS];
    let mut n_rec = 0usize;
    for f in 0..nf {
        let c_pi = view
            .node(ctor_cur)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        let m_pi = view
            .node(minor_cur)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if c_pi.tag != NODE_PI || m_pi.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        if !nodes_shifted_match(view, c_pi.a, f, shift_m, lvl_offset, m_pi.a, 0) {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        let mut f_dom = c_pi.a;
        let mut k_pi = 0u32;
        while let Some(dn) = view.node(f_dom) {
            if dn.tag == NODE_PI {
                k_pi += 1;
                f_dom = dn.b;
            } else {
                break;
            }
        }
        let mut f_head = f_dom;
        let mut f_steps = 0u32;
        while let Some(an) = view.node(f_head) {
            if an.tag == NODE_APP && f_steps < MAX_AST_DEPTH {
                f_head = an.a;
                f_steps += 1;
            } else {
                break;
            }
        }
        if let Some(hn) = view.node(f_head) {
            if hn.tag == NODE_CONST && hn.a == ind_id {
                if n_rec >= MAX_ARGS {
                    return Err(IndError::DepthLimitExceeded(rec_id));
                }
                rec_fields[n_rec] = (f, k_pi);
                n_rec += 1;
            }
        }
        ctor_cur = c_pi.b;
        minor_cur = m_pi.b;
    }

    // Peel `n_rec` IH binders and verify each targets `C ... (field_f ...)`.
    for (r_idx, &(f, k_pi)) in rec_fields.iter().enumerate().take(n_rec) {
        let m_pi = view
            .node(minor_cur)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if m_pi.tag != NODE_PI {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        let mut ih_cur = m_pi.a;
        for _ in 0..k_pi {
            let dn = view
                .node(ih_cur)
                .ok_or(IndError::RecBadTelescope(rec_id))?;
            if dn.tag != NODE_PI {
                return Err(IndError::RecBadTelescope(rec_id));
            }
            ih_cur = dn.b;
        }
        let ret_arg_count = ni
            .checked_add(1)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if ret_arg_count as usize > MAX_ARGS {
            return Err(IndError::DepthLimitExceeded(rec_id));
        }
        let mut ih_args = [0u32; MAX_ARGS];
        let mut ih_head = ih_cur;
        for rev in 0..ret_arg_count {
            let an = view
                .node(ih_head)
                .ok_or(IndError::RecBadTelescope(rec_id))?;
            if an.tag != NODE_APP {
                return Err(IndError::RecBadTelescope(rec_id));
            }
            ih_args[(ret_arg_count - 1 - rev) as usize] = an.b;
            ih_head = an.a;
        }
        let expected_motive = k_pi + nf + (r_idx as u32) + c_idx + num_motives - 1;
        if !is_bvar(view, ih_head, expected_motive) {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        let mut field_app = ih_args[ni as usize];
        for rev in 0..k_pi {
            let an = view
                .node(field_app)
                .ok_or(IndError::RecBadTelescope(rec_id))?;
            if an.tag != NODE_APP || !is_bvar(view, an.b, rev) {
                return Err(IndError::RecBadTelescope(rec_id));
            }
            field_app = an.a;
        }
        let expected_field_bv = k_pi + (r_idx as u32) + (nf - 1 - f);
        if !is_bvar(view, field_app, expected_field_bv) {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        minor_cur = m_pi.b;
    }

    // Verify minor return type is `C idx_0..idx_{ni-1} (Ctor(us) params[0..np] fields[0..nf])`.
    let ret_arg_count = ni
        .checked_add(1)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if ret_arg_count as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(rec_id));
    }
    let mut ret_args = [0u32; MAX_ARGS];
    let mut ret_head = minor_cur;
    for rev in 0..ret_arg_count {
        let an = view
            .node(ret_head)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if an.tag != NODE_APP {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        ret_args[(ret_arg_count - 1 - rev) as usize] = an.b;
        ret_head = an.a;
    }
    let expected_motive = nf + (n_rec as u32) + c_idx + num_motives - 1;
    if !is_bvar(view, ret_head, expected_motive) {
        return Err(IndError::RecBadTelescope(rec_id));
    }

    let ctor_arg_count = np
        .checked_add(nf)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if ctor_arg_count as usize > MAX_ARGS {
        return Err(IndError::DepthLimitExceeded(rec_id));
    }
    let mut ctor_args = [0u32; MAX_ARGS];
    let mut ctor_head = ret_args[ni as usize];
    for rev in 0..ctor_arg_count {
        let an = view
            .node(ctor_head)
            .ok_or(IndError::RecBadTelescope(rec_id))?;
        if an.tag != NODE_APP {
            return Err(IndError::RecBadTelescope(rec_id));
        }
        ctor_args[(ctor_arg_count - 1 - rev) as usize] = an.b;
        ctor_head = an.a;
    }
    let chn = view
        .node(ctor_head)
        .ok_or(IndError::RecBadTelescope(rec_id))?;
    if chn.tag != NODE_CONST || chn.a != ctor_id || chn.c != ctor.num_uparams as u32 {
        return Err(IndError::RecBadTelescope(rec_id));
    }
    for p in 0..np {
        let expected_p = nf + (n_rec as u32) + shift_m + (np - 1 - p);
        if !is_bvar(view, ctor_args[p as usize], expected_p) {
            return Err(IndError::RecBadTelescope(rec_id));
        }
    }
    for f in 0..nf {
        let expected_f = (n_rec as u32) + (nf - 1 - f);
        if !is_bvar(view, ctor_args[(np + f) as usize], expected_f) {
            return Err(IndError::RecBadTelescope(rec_id));
        }
    }

    Ok(())
}

fn nodes_shifted_match(
    view: &SbirView<'_>,
    src: u32,
    cutoff: u32,
    delta: u32,
    lvl_offset: u32,
    dst: u32,
    depth: u32,
) -> bool {
    if depth > MAX_AST_DEPTH {
        return false;
    }
    let (Some(ns), Some(nd)) = (view.node(src), view.node(dst)) else {
        return false;
    };
    if ns.tag != nd.tag {
        return false;
    }
    match ns.tag {
        NODE_BVAR => {
            let expected = if ns.a >= cutoff {
                ns.a + delta
            } else {
                ns.a
            };
            nd.a == expected
        }
        NODE_SORT => levels_shifted_match(view, ns.a, lvl_offset, nd.a, depth + 1),
        NODE_CONST => {
            if ns.a != nd.a || ns.c != nd.c {
                return false;
            }
            for k in 0..ns.c {
                let (Some(la), Some(lb)) = (view.list_elem(ns.b + k), view.list_elem(nd.b + k))
                else {
                    return false;
                };
                if !levels_shifted_match(view, la, lvl_offset, lb, depth + 1) {
                    return false;
                }
            }
            true
        }
        NODE_APP => {
            nodes_shifted_match(view, ns.a, cutoff, delta, lvl_offset, nd.a, depth + 1)
                && nodes_shifted_match(view, ns.b, cutoff, delta, lvl_offset, nd.b, depth + 1)
        }
        NODE_LAM | NODE_PI => {
            nodes_shifted_match(view, ns.a, cutoff, delta, lvl_offset, nd.a, depth + 1)
                && nodes_shifted_match(
                    view,
                    ns.b,
                    cutoff + 1,
                    delta,
                    lvl_offset,
                    nd.b,
                    depth + 1,
                )
        }
        NODE_LET => {
            nodes_shifted_match(view, ns.a, cutoff, delta, lvl_offset, nd.a, depth + 1)
                && nodes_shifted_match(view, ns.b, cutoff, delta, lvl_offset, nd.b, depth + 1)
                && nodes_shifted_match(
                    view,
                    ns.c,
                    cutoff + 1,
                    delta,
                    lvl_offset,
                    nd.c,
                    depth + 1,
                )
        }
        NODE_PROJ => {
            ns.a == nd.a
                && ns.b == nd.b
                && nodes_shifted_match(view, ns.c, cutoff, delta, lvl_offset, nd.c, depth + 1)
        }
        _ => true,
    }
}

fn levels_shifted_match(
    view: &SbirView<'_>,
    src: u32,
    lvl_offset: u32,
    dst: u32,
    depth: u32,
) -> bool {
    if depth > MAX_AST_DEPTH {
        return false;
    }
    let (Some(ls), Some(ld)) = (view.level(src), view.level(dst)) else {
        return false;
    };
    if ls.tag != ld.tag {
        return false;
    }
    match ls.tag {
        LVL_ZERO => true,
        LVL_PARAM => ld.a == ls.a + lvl_offset,
        LVL_MAX | LVL_IMAX => {
            levels_shifted_match(view, ls.a, lvl_offset, ld.a, depth + 1)
                && levels_shifted_match(view, ls.b, lvl_offset, ld.b, depth + 1)
        }
        _ => levels_shifted_match(view, ls.a, lvl_offset, ld.a, depth + 1),
    }
}

fn check_quot(view: &SbirView<'_>, dep_id: u32, dep: &DepRec) -> Result<(), IndError> {
    // aux0: 0 = Quot (1 uparam), 1 = Quot.mk (1 uparam), 2 = Quot.lift (2 uparams), 3 = Quot.ind (1 uparam)
    if dep.val_node != NONE {
        return Err(IndError::BadQuotDecl(dep_id));
    }
    let (expected_u, min_pis) = match dep.aux0 {
        0 => (1u16, 2u32), // {α : Sort u} -> (α -> α -> Prop) -> Sort u
        1 => (1u16, 3u32), // {α : Sort u} -> (r : α -> α -> Prop) -> α -> Quot r
        2 => (2u16, 6u32), // {α : Sort u} -> {r} -> {β : Sort v} -> (f : α -> β) -> (h) -> Quot r -> β
        3 => (1u16, 5u32), // {α : Sort u} -> {r} -> {β : Quot r -> Prop} -> (h) -> (q : Quot r) -> β q
        _ => return Err(IndError::BadQuotDecl(dep_id)),
    };
    if dep.num_uparams != expected_u {
        return Err(IndError::BadQuotDecl(dep_id));
    }
    let mut pis = [(0u32, 0u32); 6];
    let mut cur = dep.ty_node;
    for slot in pis.iter_mut().take(min_pis as usize) {
        let n = view.node(cur).ok_or(IndError::BadQuotDecl(dep_id))?;
        if n.tag != NODE_PI {
            return Err(IndError::BadQuotDecl(dep_id));
        }
        *slot = (n.a, n.b);
        cur = n.b;
    }

    // All 4 quotient declarations start with `{α : Sort(Param 0)} -> (r : α -> α -> Prop) -> ...`
    if !is_sort_param(view, pis[0].0, 0) || !is_rel_on_bvar0(view, pis[1].0) {
        return Err(IndError::BadQuotDecl(dep_id));
    }

    match dep.aux0 {
        0 => {
            // Quot: return must be Sort(Param 0)
            if !is_sort_param(view, pis[1].1, 0) {
                return Err(IndError::BadQuotDecl(dep_id));
            }
        }
        1 => {
            // Quot.mk: arg2 is α (BVar 1), return is App(App(Quot, α=BVar 2), r=BVar 1)
            if !is_bvar(view, pis[2].0, 1) || !is_quot_app(view, pis[2].1, 2, 1) {
                return Err(IndError::BadQuotDecl(dep_id));
            }
        }
        2 => {
            // Quot.lift: arg2 is β : Sort(Param 1), arg3 is f : α -> β,
            // arg4 is respectfulness: ∀ (a b : α), r a b -> Eq (f a) (f b),
            // arg5 is Quot α r, return is β (BVar 3)
            if !is_sort_param(view, pis[2].0, 1)
                || !is_arrow_bvars(view, pis[3].0, 2, 1)
                || !is_quot_lift_respectful(view, pis[4].0)
                || !is_quot_app(view, pis[5].0, 4, 3)
                || !is_bvar(view, pis[5].1, 3)
            {
                return Err(IndError::BadQuotDecl(dep_id));
            }
        }
        3 => {
            // Quot.ind: arg2 is β : Quot α r -> Prop,
            // arg3 is proof: ∀ (a : α), β (Quot.mk r a),
            // arg4 is q : Quot α r, return is App(BVar 2, BVar 0)
            let Some(m_pi) = view.node(pis[2].0) else {
                return Err(IndError::BadQuotDecl(dep_id));
            };
            if m_pi.tag != NODE_PI
                || !is_quot_app(view, m_pi.a, 1, 0)
                || !is_sort_zero(view, m_pi.b)
                || !is_quot_ind_premise(view, pis[3].0)
                || !is_quot_app(view, pis[4].0, 3, 2)
                || !is_app_bvars(view, pis[4].1, 2, 0)
            {
                return Err(IndError::BadQuotDecl(dep_id));
            }
        }
        _ => return Err(IndError::BadQuotDecl(dep_id)),
    }
    Ok(())
}

fn is_sort_zero(view: &SbirView<'_>, node_id: u32) -> bool {
    let Some(n) = view.node(node_id) else {
        return false;
    };
    if n.tag != NODE_SORT {
        return false;
    }
    matches!(view.level(n.a), Some(lv) if lv.tag == LVL_ZERO)
}

fn is_sort_param(view: &SbirView<'_>, node_id: u32, param_idx: u32) -> bool {
    let Some(n) = view.node(node_id) else {
        return false;
    };
    if n.tag != NODE_SORT {
        return false;
    }
    matches!(view.level(n.a), Some(lv) if lv.tag == LVL_PARAM && lv.a == param_idx)
}

fn is_quot_lift_respectful(view: &SbirView<'_>, node_id: u32) -> bool {
    // ∀ (a : α=BVar 3) (b : α=BVar 4), r(=BVar 4) a(=BVar 1) b(=BVar 0) -> Eq ... (f a) (f b)
    let Some(pa) = view.node(node_id) else {
        return false;
    };
    if pa.tag != NODE_PI || !is_bvar(view, pa.a, 3) {
        return false;
    }
    let Some(pb) = view.node(pa.b) else {
        return false;
    };
    if pb.tag != NODE_PI || !is_bvar(view, pb.a, 4) {
        return false;
    }
    let Some(pr) = view.node(pb.b) else {
        return false;
    };
    if pr.tag != NODE_PI {
        return false;
    }
    // pr.a = App(App(BVar 4, BVar 1), BVar 0)
    let Some(r_ab) = view.node(pr.a) else {
        return false;
    };
    if r_ab.tag != NODE_APP || !is_bvar(view, r_ab.b, 0) {
        return false;
    }
    if !is_app_bvars(view, r_ab.a, 4, 1) {
        return false;
    }
    // pr.b = App(App(..., App(f=BVar 3, a=BVar 2)), App(f=BVar 3, b=BVar 1))
    let Some(eq2) = view.node(pr.b) else {
        return false;
    };
    if eq2.tag != NODE_APP || !is_app_bvars(view, eq2.b, 3, 1) {
        return false;
    }
    let Some(eq1) = view.node(eq2.a) else {
        return false;
    };
    if eq1.tag != NODE_APP || !is_app_bvars(view, eq1.b, 3, 2) {
        return false;
    }
    // Head of equality is a Prop inductive (e.g. Eq)
    let mut head = eq1.a;
    let mut steps = 0u32;
    while let Some(hn) = view.node(head) {
        if hn.tag == NODE_APP && steps < MAX_AST_DEPTH {
            head = hn.a;
            steps += 1;
        } else {
            return hn.tag == NODE_CONST
                && matches!(
                    view.dep(hn.a),
                    Some(d) if d.kind == DEP_INDUCTIVE && (d.flags & DEP_FLAG_IS_PROP_IND) != 0
                );
        }
    }
    false
}

fn is_quot_ind_premise(view: &SbirView<'_>, node_id: u32) -> bool {
    // ∀ (a : α=BVar 2), β(=BVar 1) (Quot.mk (α=BVar 3) (r=BVar 2) (a=BVar 0))
    let Some(pa) = view.node(node_id) else {
        return false;
    };
    if pa.tag != NODE_PI || !is_bvar(view, pa.a, 2) {
        return false;
    }
    let Some(body) = view.node(pa.b) else {
        return false;
    };
    if body.tag != NODE_APP || !is_bvar(view, body.a, 1) {
        return false;
    }
    // body.b = App(App(App(Quot.mk(Param 0), BVar 3), BVar 2), BVar 0)
    let Some(mk3) = view.node(body.b) else {
        return false;
    };
    if mk3.tag != NODE_APP || !is_bvar(view, mk3.b, 0) {
        return false;
    }
    let Some(mk2) = view.node(mk3.a) else {
        return false;
    };
    if mk2.tag != NODE_APP || !is_bvar(view, mk2.b, 2) {
        return false;
    }
    let Some(mk1) = view.node(mk2.a) else {
        return false;
    };
    if mk1.tag != NODE_APP || !is_bvar(view, mk1.b, 3) {
        return false;
    }
    let Some(head) = view.node(mk1.a) else {
        return false;
    };
    if head.tag != NODE_CONST || head.c != 1 {
        return false;
    }
    let Some(dep) = view.dep(head.a) else {
        return false;
    };
    if dep.kind != DEP_QUOT || dep.aux0 != 1 {
        return false;
    }
    let Some(lv_id) = view.list_elem(head.b) else {
        return false;
    };
    matches!(view.level(lv_id), Some(lv) if lv.tag == LVL_PARAM && lv.a == 0)
}

fn is_bvar(view: &SbirView<'_>, node_id: u32, idx: u32) -> bool {
    matches!(view.node(node_id), Some(n) if n.tag == NODE_BVAR && n.a == idx)
}

fn is_arrow_bvars(view: &SbirView<'_>, node_id: u32, dom_bv: u32, cod_bv: u32) -> bool {
    let Some(n) = view.node(node_id) else {
        return false;
    };
    n.tag == NODE_PI && is_bvar(view, n.a, dom_bv) && is_bvar(view, n.b, cod_bv)
}

fn is_app_bvars(view: &SbirView<'_>, node_id: u32, fn_bv: u32, arg_bv: u32) -> bool {
    let Some(n) = view.node(node_id) else {
        return false;
    };
    n.tag == NODE_APP && is_bvar(view, n.a, fn_bv) && is_bvar(view, n.b, arg_bv)
}

fn is_rel_on_bvar0(view: &SbirView<'_>, node_id: u32) -> bool {
    let Some(p1) = view.node(node_id) else {
        return false;
    };
    if p1.tag != NODE_PI || !is_bvar(view, p1.a, 0) {
        return false;
    }
    let Some(p2) = view.node(p1.b) else {
        return false;
    };
    p2.tag == NODE_PI && is_bvar(view, p2.a, 1) && is_sort_zero(view, p2.b)
}

fn is_quot_app(view: &SbirView<'_>, node_id: u32, alpha_bv: u32, rel_bv: u32) -> bool {
    let Some(app2) = view.node(node_id) else {
        return false;
    };
    if app2.tag != NODE_APP || !is_bvar(view, app2.b, rel_bv) {
        return false;
    }
    let Some(app1) = view.node(app2.a) else {
        return false;
    };
    if app1.tag != NODE_APP || !is_bvar(view, app1.b, alpha_bv) {
        return false;
    }
    let Some(head) = view.node(app1.a) else {
        return false;
    };
    if head.tag != NODE_CONST || head.c != 1 {
        return false;
    }
    let Some(dep) = view.dep(head.a) else {
        return false;
    };
    if dep.kind != DEP_QUOT || dep.aux0 != 0 {
        return false;
    }
    let Some(lv_id) = view.list_elem(head.b) else {
        return false;
    };
    matches!(view.level(lv_id), Some(lv) if lv.tag == LVL_PARAM && lv.a == 0)
}
