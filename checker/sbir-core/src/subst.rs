//! Zero-allocation structural verification of de Bruijn shifting, `S_INST` substitution,
//! and `S_LEVEL_INST` universe-parameter instantiation directly over `SbirView`.

use sbir_format::*;

use crate::verdict::InconclusiveReason;

const MAX_STRUCT_DEPTH: u32 = 512;

/// Check structural equality of two nodes in `NODES` (fast-path by index, fallback structural).
pub fn nodes_struct_eq(
    view: &SbirView<'_>,
    a: u32,
    b: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if a == b {
        return Ok(true);
    }
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(na), Some(nb)) = (view.node(a), view.node(b)) else {
        return Ok(false);
    };
    if na.tag != nb.tag || na.hash_lo != nb.hash_lo || na.hash_hi != nb.hash_hi {
        return Ok(false);
    }
    match na.tag {
        NODE_SORT => levels_struct_eq(view, na.a, nb.a, depth + 1),
        NODE_BVAR => Ok(na.a == nb.a),
        NODE_CONST => {
            if na.a != nb.a || na.c != nb.c {
                return Ok(false);
            }
            for k in 0..na.c {
                let (Some(la), Some(lb)) = (view.list_elem(na.b + k), view.list_elem(nb.b + k))
                else {
                    return Ok(false);
                };
                if !levels_struct_eq(view, la, lb, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NODE_APP | NODE_LAM | NODE_PI => {
            Ok(nodes_struct_eq(view, na.a, nb.a, depth + 1)?
                && nodes_struct_eq(view, na.b, nb.b, depth + 1)?)
        }
        NODE_LET => Ok(nodes_struct_eq(view, na.a, nb.a, depth + 1)?
            && nodes_struct_eq(view, na.b, nb.b, depth + 1)?
            && nodes_struct_eq(view, na.c, nb.c, depth + 1)?),
        NODE_PROJ => {
            Ok(na.a == nb.a && na.b == nb.b && nodes_struct_eq(view, na.c, nb.c, depth + 1)?)
        }
        NODE_LIT_NAT => {
            if na.b != nb.b {
                return Ok(false);
            }
            for k in 0..na.b {
                if view.limb(na.a + k) != view.limb(nb.a + k) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NODE_LIT_BITSTRING => {
            let (Some(ba), Some(bb)) = (view.bitstring(na.a), view.bitstring(nb.a)) else {
                return Ok(false);
            };
            if ba.bit_len != bb.bit_len {
                return Ok(false);
            }
            let words = ba.bit_len.div_ceil(32);
            for k in 0..words {
                if view.limb(ba.word_off + k) != view.limb(bb.word_off + k) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NODE_LIT_DYADIC => {
            let (Some(da), Some(db)) = (view.dyadic(na.a), view.dyadic(nb.a)) else {
                return Ok(false);
            };
            if da.m_sign != db.m_sign
                || da.m_limb_len != db.m_limb_len
                || da.m_exp != db.m_exp
                || da.err_limb_len != db.err_limb_len
                || da.err_exp != db.err_exp
            {
                return Ok(false);
            }
            for k in 0..da.m_limb_len {
                if view.limb(da.m_limb_off + k) != view.limb(db.m_limb_off + k) {
                    return Ok(false);
                }
            }
            for k in 0..da.err_limb_len {
                if view.limb(da.err_limb_off + k) != view.limb(db.err_limb_off + k) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

pub fn levels_struct_eq(
    view: &SbirView<'_>,
    a: u32,
    b: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if a == b {
        return Ok(true);
    }
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(la), Some(lb)) = (view.level(a), view.level(b)) else {
        return Ok(false);
    };
    if la.tag != lb.tag {
        return Ok(false);
    }
    match la.tag {
        LVL_ZERO => Ok(true),
        LVL_PARAM => Ok(la.a == lb.a),
        LVL_SUCC => levels_struct_eq(view, la.a, lb.a, depth + 1),
        LVL_MAX | LVL_IMAX => Ok(levels_struct_eq(view, la.a, lb.a, depth + 1)?
            && levels_struct_eq(view, la.b, lb.b, depth + 1)?),
        _ => Ok(false),
    }
}

/// Verify `shift(src, delta, cutoff) == dst`.
pub fn check_shift(
    view: &SbirView<'_>,
    src: u32,
    delta: u32,
    cutoff: u32,
    dst: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(ns), Some(nd)) = (view.node(src), view.node(dst)) else {
        return Ok(false);
    };
    if delta == 0 || ns.lbv <= cutoff {
        return nodes_struct_eq(view, src, dst, depth + 1);
    }
    if ns.tag != nd.tag {
        return Ok(false);
    }
    match ns.tag {
        NODE_BVAR => {
            let expected = if ns.a >= cutoff {
                match ns.a.checked_add(delta) {
                    Some(v) => v,
                    None => return Ok(false),
                }
            } else {
                ns.a
            };
            Ok(nd.a == expected)
        }
        NODE_APP => Ok(check_shift(view, ns.a, delta, cutoff, nd.a, depth + 1)?
            && check_shift(view, ns.b, delta, cutoff, nd.b, depth + 1)?),
        NODE_LAM | NODE_PI => Ok(check_shift(view, ns.a, delta, cutoff, nd.a, depth + 1)?
            && check_shift(view, ns.b, delta, cutoff + 1, nd.b, depth + 1)?),
        NODE_LET => Ok(check_shift(view, ns.a, delta, cutoff, nd.a, depth + 1)?
            && check_shift(view, ns.b, delta, cutoff, nd.b, depth + 1)?
            && check_shift(view, ns.c, delta, cutoff + 1, nd.c, depth + 1)?),
        NODE_PROJ => Ok(ns.a == nd.a
            && ns.b == nd.b
            && check_shift(view, ns.c, delta, cutoff, nd.c, depth + 1)?),
        _ => nodes_struct_eq(view, src, dst, depth + 1),
    }
}

/// Verify `subst(body, target_bvar = arg) == dst` under `under_binders` enclosing binders:
/// - `BVar(k)` with `k == under_binders` becomes `shift(arg, under_binders, 0)`
/// - `BVar(k)` with `k > under_binders` becomes `BVar(k - 1)`
/// - `BVar(k)` with `k < under_binders` stays `BVar(k)`
// The three-way de Bruijn index case split is kept as an if-chain in the
// trusted core (clippy, MSRV 1.85).
#[allow(clippy::comparison_chain)]
pub fn check_subst(
    view: &SbirView<'_>,
    body: u32,
    arg: u32,
    dst: u32,
    under_binders: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(nb), Some(nd)) = (view.node(body), view.node(dst)) else {
        return Ok(false);
    };
    if nb.lbv <= under_binders {
        return nodes_struct_eq(view, body, dst, depth + 1);
    }
    match nb.tag {
        NODE_BVAR => {
            if nb.a == under_binders {
                check_shift(view, arg, under_binders, 0, dst, depth + 1)
            } else if nb.a > under_binders {
                Ok(nd.tag == NODE_BVAR && nd.a == nb.a - 1)
            } else {
                Ok(nd.tag == NODE_BVAR && nd.a == nb.a)
            }
        }
        NODE_APP => {
            if nd.tag != NODE_APP {
                return Ok(false);
            }
            Ok(check_subst(view, nb.a, arg, nd.a, under_binders, depth + 1)?
                && check_subst(view, nb.b, arg, nd.b, under_binders, depth + 1)?)
        }
        NODE_LAM | NODE_PI => {
            if nd.tag != nb.tag {
                return Ok(false);
            }
            Ok(check_subst(view, nb.a, arg, nd.a, under_binders, depth + 1)?
                && check_subst(view, nb.b, arg, nd.b, under_binders + 1, depth + 1)?)
        }
        NODE_LET => {
            if nd.tag != NODE_LET {
                return Ok(false);
            }
            Ok(check_subst(view, nb.a, arg, nd.a, under_binders, depth + 1)?
                && check_subst(view, nb.b, arg, nd.b, under_binders, depth + 1)?
                && check_subst(view, nb.c, arg, nd.c, under_binders + 1, depth + 1)?)
        }
        NODE_PROJ => {
            if nd.tag != NODE_PROJ || nb.a != nd.a || nb.b != nd.b {
                return Ok(false);
            }
            check_subst(view, nb.c, arg, nd.c, under_binders, depth + 1)
        }
        _ => nodes_struct_eq(view, body, dst, depth + 1),
    }
}

/// Verify replacing `Param(p)` with `levels[p]` in level `src` yields `dst`.
pub fn check_level_inst_level(
    view: &SbirView<'_>,
    src: u32,
    list_off: u32,
    list_len: u32,
    dst: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let Some(ls) = view.level(src) else {
        return Ok(false);
    };
    match ls.tag {
        LVL_ZERO => {
            let Some(ld) = view.level(dst) else {
                return Ok(false);
            };
            Ok(ld.tag == LVL_ZERO)
        }
        LVL_PARAM => {
            if ls.a < list_len {
                let Some(elem_idx) = list_off.checked_add(ls.a) else {
                    return Ok(false);
                };
                let Some(repl) = view.list_elem(elem_idx) else {
                    return Ok(false);
                };
                levels_struct_eq(view, repl, dst, depth + 1)
            } else {
                let Some(ld) = view.level(dst) else {
                    return Ok(false);
                };
                Ok(ld.tag == LVL_PARAM && ld.a == ls.a)
            }
        }
        LVL_SUCC => {
            let Some(ld) = view.level(dst) else {
                return Ok(false);
            };
            if ld.tag != LVL_SUCC {
                return Ok(false);
            }
            check_level_inst_level(view, ls.a, list_off, list_len, ld.a, depth + 1)
        }
        LVL_MAX | LVL_IMAX => {
            let Some(ld) = view.level(dst) else {
                return Ok(false);
            };
            if ld.tag != ls.tag {
                return Ok(false);
            }
            Ok(
                check_level_inst_level(view, ls.a, list_off, list_len, ld.a, depth + 1)?
                    && check_level_inst_level(view, ls.b, list_off, list_len, ld.b, depth + 1)?,
            )
        }
        _ => Ok(false),
    }
}

/// Substitution value for telescope instantiation (e.g. `T_PROJ_TYPE` / `T_PROJ_PROOF`).
#[derive(Clone, Copy)]
pub enum ProjSubstVal {
    Node(u32),
    Proj(u32, u32, u32),
}

/// Verify that instantiating `tpl` with `vals` (ordered outermost-to-innermost) and
/// universe levels `list_off..list_off+list_len` yields `dst` under `under_binders`
/// enclosing binders.
#[allow(clippy::too_many_arguments)]
pub fn check_instantiated_node(
    view: &SbirView<'_>,
    tpl: u32,
    vals: &[ProjSubstVal],
    list_off: u32,
    list_len: u32,
    dst: u32,
    under_binders: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(nt), Some(nd)) = (view.node(tpl), view.node(dst)) else {
        return Ok(false);
    };
    match nt.tag {
        NODE_BVAR => {
            if nt.a < under_binders {
                Ok(nd.tag == NODE_BVAR && nd.a == nt.a)
            } else {
                let idx = nt.a - under_binders;
                if (idx as usize) < vals.len() {
                    let val = vals[vals.len() - 1 - idx as usize];
                    match val {
                        ProjSubstVal::Node(n) => {
                            check_shift(view, n, under_binders, 0, dst, depth + 1)
                        }
                        ProjSubstVal::Proj(ind_id, field_idx, s_node) => Ok(nd.tag == NODE_PROJ
                            && nd.a == ind_id
                            && nd.b == field_idx
                            && check_shift(view, s_node, under_binders, 0, nd.c, depth + 1)?),
                    }
                } else {
                    Ok(false)
                }
            }
        }
        NODE_SORT => {
            if nd.tag != NODE_SORT {
                return Ok(false);
            }
            check_level_inst_level(view, nt.a, list_off, list_len, nd.a, depth + 1)
        }
        NODE_CONST => {
            if nd.tag != NODE_CONST || nt.a != nd.a || nt.c != nd.c {
                return Ok(false);
            }
            for k in 0..nt.c {
                let (Some(la), Some(lb)) = (view.list_elem(nt.b + k), view.list_elem(nd.b + k))
                else {
                    return Ok(false);
                };
                if !check_level_inst_level(view, la, list_off, list_len, lb, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NODE_APP => {
            if nd.tag != NODE_APP {
                return Ok(false);
            }
            Ok(check_instantiated_node(
                view,
                nt.a,
                vals,
                list_off,
                list_len,
                nd.a,
                under_binders,
                depth + 1,
            )? && check_instantiated_node(
                view,
                nt.b,
                vals,
                list_off,
                list_len,
                nd.b,
                under_binders,
                depth + 1,
            )?)
        }
        NODE_LAM | NODE_PI => {
            if nd.tag != nt.tag {
                return Ok(false);
            }
            Ok(check_instantiated_node(
                view,
                nt.a,
                vals,
                list_off,
                list_len,
                nd.a,
                under_binders,
                depth + 1,
            )? && check_instantiated_node(
                view,
                nt.b,
                vals,
                list_off,
                list_len,
                nd.b,
                under_binders + 1,
                depth + 1,
            )?)
        }
        NODE_LET => {
            if nd.tag != NODE_LET {
                return Ok(false);
            }
            Ok(check_instantiated_node(
                view,
                nt.a,
                vals,
                list_off,
                list_len,
                nd.a,
                under_binders,
                depth + 1,
            )? && check_instantiated_node(
                view,
                nt.b,
                vals,
                list_off,
                list_len,
                nd.b,
                under_binders,
                depth + 1,
            )? && check_instantiated_node(
                view,
                nt.c,
                vals,
                list_off,
                list_len,
                nd.c,
                under_binders + 1,
                depth + 1,
            )?)
        }
        NODE_PROJ => {
            if nd.tag != NODE_PROJ || nt.a != nd.a || nt.b != nd.b {
                return Ok(false);
            }
            check_instantiated_node(
                view,
                nt.c,
                vals,
                list_off,
                list_len,
                nd.c,
                under_binders,
                depth + 1,
            )
        }
        _ => nodes_struct_eq(view, tpl, dst, depth + 1),
    }
}

/// Verify replacing `Param(p)` with `levels[p]` throughout node `src` yields `dst`.
pub fn check_level_inst_node(
    view: &SbirView<'_>,
    src: u32,
    list_off: u32,
    list_len: u32,
    dst: u32,
    depth: u32,
) -> Result<bool, InconclusiveReason> {
    if depth > MAX_STRUCT_DEPTH {
        return Err(InconclusiveReason::AstDepthLimit);
    }
    let (Some(ns), Some(nd)) = (view.node(src), view.node(dst)) else {
        return Ok(false);
    };
    if ns.tag != nd.tag {
        return Ok(false);
    }
    match ns.tag {
        NODE_SORT => check_level_inst_level(view, ns.a, list_off, list_len, nd.a, depth + 1),
        NODE_CONST => {
            if ns.a != nd.a || ns.c != nd.c {
                return Ok(false);
            }
            for k in 0..ns.c {
                let (Some(la), Some(lb)) = (view.list_elem(ns.b + k), view.list_elem(nd.b + k))
                else {
                    return Ok(false);
                };
                if !check_level_inst_level(view, la, list_off, list_len, lb, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NODE_APP | NODE_LAM | NODE_PI => {
            Ok(
                check_level_inst_node(view, ns.a, list_off, list_len, nd.a, depth + 1)?
                    && check_level_inst_node(view, ns.b, list_off, list_len, nd.b, depth + 1)?,
            )
        }
        NODE_LET => Ok(
            check_level_inst_node(view, ns.a, list_off, list_len, nd.a, depth + 1)?
                && check_level_inst_node(view, ns.b, list_off, list_len, nd.b, depth + 1)?
                && check_level_inst_node(view, ns.c, list_off, list_len, nd.c, depth + 1)?,
        ),
        NODE_PROJ => Ok(ns.a == nd.a
            && ns.b == nd.b
            && check_level_inst_node(view, ns.c, list_off, list_len, nd.c, depth + 1)?),
        _ => nodes_struct_eq(view, src, dst, depth + 1),
    }
}
