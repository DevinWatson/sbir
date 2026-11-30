//! Full deterministic SBIR v1 proof checker (`#![no_std]`, `#![forbid(unsafe_code)]`).

use alloc::vec::Vec;
use sbir_format::*;
use sbir_inductive::{check_all_inductives, check_decl_inductive};

use crate::bignat::BigNat;
use crate::level::{level_eq, level_eq_imax, level_is_zero};
use crate::subst::{
    check_instantiated_node, check_level_inst_node, check_shift, check_subst, levels_struct_eq,
    nodes_struct_eq, ProjSubstVal,
};
use crate::verdict::{InconclusiveReason, Receipt, RejectReason, Verdict};
use crate::vm::{eval_vm_slice, vm_val_matches_node, VmErr};

/// Check a raw `.sbir` v1 byte slice from scratch, returning a deterministic `Verdict`.
pub fn check_bytes(bytes: &[u8]) -> Verdict {
    let view = match SbirView::parse(bytes) {
        Ok(v) => v,
        Err(e) => {
            return Verdict::Reject {
                reason: RejectReason::Format(e),
                loc: 0,
            }
        }
    };
    check_view(&view)
}

/// Check an already-parsed `SbirView`.
pub fn check_view(view: &SbirView<'_>) -> Verdict {
    // 1. Refuse forbidden axioms (e.g. Lean.ofReduceBool / sorry / unsafe)
    //    and collect axiom/opaque assumption flags.
    let mut uses_axioms = false;
    let mut uses_opaque = false;
    for dep_id in 0..view.dep_count() {
        if let Some(d) = view.dep(dep_id) {
            if (d.flags & DEP_FLAG_FORBIDDEN_AXIOM) != 0 {
                return Verdict::Reject {
                    reason: RejectReason::ForbiddenAxiom,
                    loc: dep_id,
                };
            }
            if d.kind == DEP_AXIOM {
                uses_axioms = true;
            } else if d.kind == DEP_OPAQUE {
                uses_opaque = true;
            }
        }
    }

    // 1a. Full O(V) validation of LVL_PARAM bounds in DEPS.
    if let Err(dep_id) = validate_dep_level_params(view) {
        return Verdict::Reject {
            reason: RejectReason::BadDecl,
            loc: dep_id,
        };
    }

    // 1b. Builtin designations (errata 1, spec §2a)
    let builtins_declared = match validate_builtins(view) {
        Ok(n) => n,
        Err(dep_id) => {
            return Verdict::Reject {
                reason: RejectReason::BadDecl,
                loc: dep_id,
            }
        }
    };

    // 2. First-class inductive / constructor / recursor / quotient admissibility pass
    let inductives_checked = match check_all_inductives(view) {
        Ok(n) => n,
        Err(e) => {
            return Verdict::Reject {
                reason: RejectReason::Inductive(e),
                loc: 0,
            }
        }
    };

    // 3. Check every step in `STEPS`
    let mut declared_deps = alloc::vec![false; view.dep_count() as usize];
    let mut eval_steps_checked = 0u32;
    let step_count = view.step_count();
    for idx in 0..step_count {
        let Some(st) = view.step(idx) else {
            return Verdict::Reject {
                reason: RejectReason::BadReference,
                loc: idx,
            };
        };
        let res = match st.kind {
            KIND_TYPING => check_typing(view, idx, &st, &declared_deps),
            KIND_WHNF => check_whnf(view, idx, &st, &declared_deps),
            KIND_CONV => check_conv(view, idx, &st),
            KIND_SUBST => check_subst_step(view, idx, &st),
            KIND_EVAL => {
                eval_steps_checked += 1;
                check_eval(view, idx, &st)
            }
            KIND_DECL => check_decl(view, idx, &st, &mut declared_deps),
            _ => Err(StepErr::Reject(RejectReason::UnknownRule)),
        };
        if let Err(err) = res {
            return match err {
                StepErr::Reject(reason) => Verdict::Reject { reason, loc: idx },
                StepErr::Inconclusive(reason) => Verdict::Inconclusive { reason, loc: idx },
            };
        }
    }

    Verdict::Accept(Receipt {
        core_merkle_root: view.header.core_merkle_root,
        decl_digest: view.header.decl_digest,
        steps_checked: step_count,
        inductives_checked,
        eval_steps_checked,
        uses_e_eval_v1: eval_steps_checked > 0,
        uses_builtins_v1: builtins_declared > 0,
        uses_axioms,
        uses_opaque,
    })
}

fn validate_dep_level_params(view: &SbirView<'_>) -> Result<(), u32> {
    let lv_count = view.level_count() as usize;
    let mut lv_max_param: Vec<Option<u32>> = alloc::vec![None; lv_count];
    for i in 0..view.level_count() {
        let lv = view.level(i).ok_or(0u32)?;
        let mp = match lv.tag {
            LVL_ZERO => None,
            LVL_PARAM => Some(lv.a),
            LVL_SUCC => lv_max_param[lv.a as usize],
            LVL_MAX | LVL_IMAX => match (lv_max_param[lv.a as usize], lv_max_param[lv.b as usize]) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            },
            _ => return Err(0),
        };
        lv_max_param[i as usize] = mp;
    }

    let nd_count = view.node_count() as usize;
    let mut nd_max_param: Vec<Option<u32>> = alloc::vec![None; nd_count];
    for i in 0..view.node_count() {
        let n = view.node(i).ok_or(0u32)?;
        let mp = match n.tag {
            NODE_SORT => lv_max_param[n.a as usize],
            NODE_CONST => {
                let mut acc: Option<u32> = None;
                for k in 0..n.c {
                    let lv_id = view.list_elem(n.b + k).ok_or(0u32)?;
                    if let Some(p) = lv_max_param[lv_id as usize] {
                        acc = Some(acc.map_or(p, |cur| cur.max(p)));
                    }
                }
                acc
            }
            NODE_APP | NODE_LAM | NODE_PI => {
                match (nd_max_param[n.a as usize], nd_max_param[n.b as usize]) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                }
            }
            NODE_LET => {
                let mut acc = match (nd_max_param[n.a as usize], nd_max_param[n.b as usize]) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                };
                if let Some(c) = nd_max_param[n.c as usize] {
                    acc = Some(acc.map_or(c, |cur| cur.max(c)));
                }
                acc
            }
            NODE_PROJ => nd_max_param[n.c as usize],
            _ => None,
        };
        nd_max_param[i as usize] = mp;
    }

    for dep_id in 0..view.dep_count() {
        let d = view.dep(dep_id).ok_or(dep_id)?;
        if let Some(mp) = nd_max_param[d.ty_node as usize] {
            if mp >= d.num_uparams as u32 {
                return Err(dep_id);
            }
        }
        if d.val_node != NONE {
            if let Some(mp) = nd_max_param[d.val_node as usize] {
                if mp >= d.num_uparams as u32 {
                    return Err(dep_id);
                }
            }
        }
    }
    Ok(())
}

enum StepErr {
    Reject(RejectReason),
    Inconclusive(InconclusiveReason),
}

impl From<InconclusiveReason> for StepErr {
    fn from(r: InconclusiveReason) -> Self {
        StepErr::Inconclusive(r)
    }
}

impl From<VmErr> for StepErr {
    fn from(e: VmErr) -> Self {
        match e {
            VmErr::Reject(r) => StepErr::Reject(r),
            VmErr::Inconclusive(i) => StepErr::Inconclusive(i),
        }
    }
}

fn require_premise(
    view: &SbirView<'_>,
    cur_idx: u32,
    cur_level: u32,
    prem_idx: u32,
    expected_kind: u8,
) -> Result<StepRec, StepErr> {
    if prem_idx >= cur_idx {
        return Err(StepErr::Reject(RejectReason::BadStratumOrder));
    }
    let p = view
        .step(prem_idx)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if p.level >= cur_level {
        return Err(StepErr::Reject(RejectReason::BadStratumOrder));
    }
    if p.kind != expected_kind {
        return Err(StepErr::Reject(RejectReason::BadPremiseKind));
    }
    Ok(p)
}

fn check_ctx_extends(view: &SbirView<'_>, child_ctx: u32, parent_ctx: u32, expected_ty: u32, expected_val: u32) -> Result<bool, StepErr> {
    let Some(c) = view.ctx(child_ctx) else {
        return Ok(false);
    };
    if c.parent != parent_ctx {
        return Ok(false);
    }
    if !nodes_struct_eq(view, c.ty_node, expected_ty, 0)? {
        return Ok(false);
    }
    if expected_val == NONE {
        Ok(c.val_node == NONE)
    } else {
        Ok(c.val_node != NONE && nodes_struct_eq(view, c.val_node, expected_val, 0)?)
    }
}

/// Unwind an application spine `App(...App(head, a_0)..., a_{k-1})` into `(head, args)`.
fn unwind_app(view: &SbirView<'_>, mut node: u32) -> Result<(u32, Vec<u32>), StepErr> {
    let mut rev_args = Vec::new();
    let mut guard = 0u32;
    loop {
        if guard > 512 {
            return Err(StepErr::Inconclusive(InconclusiveReason::AstDepthLimit));
        }
        let n = view
            .node(node)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if n.tag == NODE_APP {
            rev_args.push(n.b);
            node = n.a;
            guard += 1;
        } else {
            rev_args.reverse();
            return Ok((node, rev_args));
        }
    }
}

/// `node` is `Const(d, [])` where `d` is the builtin with id `id`.
/// Sound to call only after `validate_builtins` accepted the view (that pass
/// guarantees every flagged dependency is well formed and ids are unique).
fn is_builtin_const(view: &SbirView<'_>, node: u32, id: u32) -> Result<bool, StepErr> {
    let n = view
        .node(node)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if n.tag != NODE_CONST || n.c != 0 {
        return Ok(false);
    }
    let d = view
        .dep(n.a)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    Ok((d.flags & DEP_FLAG_BUILTIN) != 0 && d.aux0 == id)
}

/// Errata 1 (spec/RULE_TABLE_v1.md §2a): validate every `DEP_FLAG_BUILTIN`
/// dependency. Returns the number of builtins, or the offending dep id.
fn validate_builtins(view: &SbirView<'_>) -> Result<u32, u32> {
    let is_v2 = view.header.version == VERSION_V2;
    // Pass 1: record shape, id range, uniqueness; locate BUILTIN_NAT and BUILTIN_BOOL.
    let mut seen: u64 = 0;
    let mut nat: Option<u32> = None;
    let mut bool_dep: Option<u32> = None;
    let mut count = 0u32;
    for i in 0..view.dep_count() {
        let d = view.dep(i).ok_or(i)?;
        if (d.flags & DEP_FLAG_BUILTIN) == 0 {
            continue;
        }
        let id = d.aux0;
        let valid_v1 = id == BUILTIN_NAT
            || id == BUILTIN_BITSTRING
            || id == BUILTIN_DYADIC
            || (BUILTIN_NAT_OP_BASE + 1..=BUILTIN_NAT_OP_BASE + 15).contains(&id);
        let valid_v2 = is_v2
            && (id == BUILTIN_BOOL
                || id == BUILTIN_BOOL_FALSE
                || id == BUILTIN_BOOL_TRUE
                || id == BUILTIN_NAT_ZERO
                || id == BUILTIN_NAT_SUCC);
        if d.flags != DEP_FLAG_BUILTIN
            || d.kind != DEP_AXIOM
            || d.val_node != NONE
            || d.num_uparams != 0
            || d.spec_len != 0
            || d.aux1 != 0
            || d.aux2 != 0
            || (!valid_v1 && !valid_v2)
            || (seen >> id) & 1 == 1
        {
            return Err(i);
        }
        seen |= 1u64 << id;
        if id == BUILTIN_NAT {
            nat = Some(i);
        } else if id == BUILTIN_BOOL {
            bool_dep = Some(i);
        }
        count += 1;
    }
    // Pass 2: exact type shapes.
    let is_type1 = |n: u32| -> bool {
        match view.node(n) {
            Some(s) if s.tag == NODE_SORT => match view.level(s.a) {
                Some(l) if l.tag == LVL_SUCC => {
                    matches!(view.level(l.a), Some(z) if z.tag == LVL_ZERO)
                }
                _ => false,
            },
            _ => false,
        }
    };
    let is_nat = |n: u32| -> bool {
        match (view.node(n), nat) {
            (Some(c), Some(nd)) => c.tag == NODE_CONST && c.a == nd && c.c == 0,
            _ => false,
        }
    };
    let is_bool = |n: u32| -> bool {
        match (view.node(n), bool_dep) {
            (Some(c), Some(bd)) => c.tag == NODE_CONST && c.a == bd && c.c == 0,
            _ => false,
        }
    };
    let pi = |n: u32| -> Option<(u32, u32)> {
        match view.node(n) {
            Some(p) if p.tag == NODE_PI => Some((p.a, p.b)),
            _ => None,
        }
    };
    for i in 0..view.dep_count() {
        let d = view.dep(i).ok_or(i)?;
        if (d.flags & DEP_FLAG_BUILTIN) == 0 {
            continue;
        }
        let ty = d.ty_node;
        let ok = match d.aux0 {
            BUILTIN_NAT | BUILTIN_DYADIC | BUILTIN_BOOL => is_type1(ty),
            BUILTIN_BOOL_FALSE | BUILTIN_BOOL_TRUE => is_bool(ty),
            BUILTIN_NAT_ZERO => is_nat(ty),
            BUILTIN_NAT_SUCC => matches!(pi(ty), Some((a, b)) if is_nat(a) && is_nat(b)),
            BUILTIN_BITSTRING => matches!(pi(ty), Some((a, b)) if is_nat(a) && is_type1(b)),
            id if id == BUILTIN_NAT_OP_BASE + NAT_OP_LOG2 => {
                matches!(pi(ty), Some((a, b)) if is_nat(a) && is_nat(b))
            }
            id if is_v2
                && (id == BUILTIN_NAT_OP_BASE + NAT_OP_BEQ
                    || id == BUILTIN_NAT_OP_BASE + NAT_OP_BLE) =>
            {
                match pi(ty) {
                    Some((a, rest)) if is_nat(a) => {
                        matches!(pi(rest), Some((b, c)) if is_nat(b) && is_bool(c))
                    }
                    _ => false,
                }
            }
            _ => match pi(ty) {
                Some((a, rest)) if is_nat(a) => {
                    matches!(pi(rest), Some((b, c)) if is_nat(b) && is_nat(c))
                }
                _ => false,
            },
        };
        if !ok {
            return Err(i);
        }
    }
    Ok(count)
}

fn check_typing(
    view: &SbirView<'_>,
    idx: u32,
    st: &StepRec,
    declared_deps: &[bool],
) -> Result<(), StepErr> {
    let term_id = st.r[0];
    let ty_id = st.r[1];
    let term = view
        .node(term_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    let ty = view
        .node(ty_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;

    match st.rule {
        T_SORT => {
            if term.tag != NODE_SORT || ty.tag != NODE_SORT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let lv_ty = view
                .level(ty.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if lv_ty.tag != LVL_SUCC || !levels_struct_eq(view, lv_ty.a, term.a, 0)? {
                return Err(StepErr::Reject(RejectReason::LevelMismatch));
            }
            Ok(())
        }
        T_BVAR => {
            if term.tag != NODE_BVAR || st.ctx_id == NONE {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let mut cur_ctx = st.ctx_id;
            for _ in 0..term.a {
                let c = view
                    .ctx(cur_ctx)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if c.parent == NONE {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                cur_ctx = c.parent;
            }
            let entry = view
                .ctx(cur_ctx)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if !check_shift(view, entry.ty_node, term.a + 1, 0, ty_id, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_CONST => {
            if term.tag != NODE_CONST {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let dep = view
                .dep(term.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if (dep.kind == DEP_DEF || dep.kind == DEP_THM)
                && dep.val_node != NONE
                && !declared_deps.get(term.a as usize).copied().unwrap_or(false)
            {
                return Err(StepErr::Reject(RejectReason::BadDecl));
            }
            if term.c != dep.num_uparams as u32 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if dep.num_uparams == 0 {
                if !nodes_struct_eq(view, dep.ty_node, ty_id, 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            } else {
                let s_inst = require_premise(view, idx, st.level, st.r[2], KIND_SUBST)?;
                if s_inst.rule != S_LEVEL_INST
                    || !nodes_struct_eq(view, s_inst.r[0], dep.ty_node, 0)?
                    || s_inst.r[1] != term.b
                    || s_inst.r[2] != term.c
                    || !nodes_struct_eq(view, s_inst.r[3], ty_id, 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            Ok(())
        }
        T_APP => {
            if term.tag != NODE_APP {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let tf = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let ta = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            let sub = require_premise(view, idx, st.level, st.r[4], KIND_SUBST)?;
            if tf.ctx_id != st.ctx_id || ta.ctx_id != st.ctx_id {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !nodes_struct_eq(view, tf.r[0], term.a, 0)?
                || !nodes_struct_eq(view, ta.r[0], term.b, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let pi = view
                .node(tf.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if pi.tag != NODE_PI || !nodes_struct_eq(view, pi.a, ta.r[1], 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if sub.rule != S_INST
                || !nodes_struct_eq(view, sub.r[0], pi.b, 0)?
                || !nodes_struct_eq(view, sub.r[1], term.b, 0)?
                || !nodes_struct_eq(view, sub.r[2], ty_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_LAM => {
            if term.tag != NODE_LAM || ty.tag != NODE_PI {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !nodes_struct_eq(view, term.a, ty.a, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let t_dom = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let t_body = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            if t_dom.ctx_id != st.ctx_id || !nodes_struct_eq(view, t_dom.r[0], term.a, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let dom_sort = view
                .node(t_dom.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if dom_sort.tag != NODE_SORT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !check_ctx_extends(view, t_body.ctx_id, st.ctx_id, term.a, NONE)?
                || !nodes_struct_eq(view, t_body.r[0], term.b, 0)?
                || !nodes_struct_eq(view, t_body.r[1], ty.b, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_PI => {
            if term.tag != NODE_PI || ty.tag != NODE_SORT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let t_dom = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let t_cod = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            if t_dom.ctx_id != st.ctx_id || !nodes_struct_eq(view, t_dom.r[0], term.a, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let s_u = view
                .node(t_dom.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let s_v = view
                .node(t_cod.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if s_u.tag != NODE_SORT
                || s_v.tag != NODE_SORT
                || !check_ctx_extends(view, t_cod.ctx_id, st.ctx_id, term.a, NONE)?
                || !nodes_struct_eq(view, t_cod.r[0], term.b, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !level_eq_imax(view, ty.a, s_u.a, s_v.a)? {
                return Err(StepErr::Reject(RejectReason::LevelMismatch));
            }
            Ok(())
        }
        T_LET => {
            if term.tag != NODE_LET {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let t_ty = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let t_val = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            let t_body = require_premise(view, idx, st.level, st.r[4], KIND_TYPING)?;
            let sub = require_premise(view, idx, st.level, st.r[5], KIND_SUBST)?;
            let ty_sort = view
                .node(t_ty.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if t_ty.ctx_id != st.ctx_id
                || t_val.ctx_id != st.ctx_id
                || ty_sort.tag != NODE_SORT
                || !nodes_struct_eq(view, t_ty.r[0], term.a, 0)?
                || !nodes_struct_eq(view, t_val.r[0], term.b, 0)?
                || !nodes_struct_eq(view, t_val.r[1], term.a, 0)?
                || !check_ctx_extends(view, t_body.ctx_id, st.ctx_id, term.a, term.b)?
                || !nodes_struct_eq(view, t_body.r[0], term.c, 0)?
                || sub.rule != S_INST
                || !nodes_struct_eq(view, sub.r[0], t_body.r[1], 0)?
                || !nodes_struct_eq(view, sub.r[1], term.b, 0)?
                || !nodes_struct_eq(view, sub.r[2], ty_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_CONV => {
            let te = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let tty2 = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            let ceq = require_premise(view, idx, st.level, st.r[4], KIND_CONV)?;
            let s2 = view
                .node(tty2.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if te.ctx_id != st.ctx_id
                || tty2.ctx_id != st.ctx_id
                || ceq.ctx_id != st.ctx_id
                || s2.tag != NODE_SORT
                || !nodes_struct_eq(view, te.r[0], term_id, 0)?
                || !nodes_struct_eq(view, tty2.r[0], ty_id, 0)?
                || !nodes_struct_eq(view, ceq.r[0], te.r[1], 0)?
                || !nodes_struct_eq(view, ceq.r[1], ty_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_PROJ_TYPE => {
            if term.tag != NODE_PROJ {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ind = view
                .dep(term.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ind.kind != DEP_INDUCTIVE || ind.aux2 != 1 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            // Non-Prop structures only! Prop structures MUST use T_PROJ_PROOF.
            if (ind.flags & DEP_FLAG_IS_PROP_IND) != 0 {
                return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
            }
            let ctor_id = view
                .list_elem(ind.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let field_idx = term.b;
            if field_idx >= ctor.aux2 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ts = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            if ts.ctx_id != st.ctx_id || !nodes_struct_eq(view, ts.r[0], term.c, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let (head, args) = unwind_app(view, ts.r[1])?;
            let hn = view
                .node(head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if hn.tag != NODE_CONST
                || hn.a != term.a
                || hn.c != ctor.num_uparams as u32
                || args.len() != ind.aux0 as usize
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }

            let mut vals: Vec<ProjSubstVal> = args.iter().map(|&a| ProjSubstVal::Node(a)).collect();
            let mut cur = ctor.ty_node;
            for _ in 0..ind.aux0 {
                let n = view
                    .node(cur)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if n.tag != NODE_PI {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                cur = n.b;
            }
            for j in 0..field_idx {
                let n = view
                    .node(cur)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if n.tag != NODE_PI {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                vals.push(ProjSubstVal::Proj(term.a, j, term.c));
                cur = n.b;
            }
            let field_pi = view
                .node(cur)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if field_pi.tag != NODE_PI {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !check_instantiated_node(view, field_pi.a, &vals, hn.b, hn.c, ty_id, 0, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_PROJ_PROOF => {
            // Structurally enforces Prop-structure projection soundness (prevents Exists data leak!).
            // Operands: r2 = t_s (s : ind ...), r3 = t_field_prop (field_ty : Sort 0),
            //           r4 = list_off of earlier dependent field proof-typing steps, r5 = list_len.
            if term.tag != NODE_PROJ {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ind = view
                .dep(term.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ind.kind != DEP_INDUCTIVE || ind.aux2 != 1 || (ind.flags & DEP_FLAG_IS_PROP_IND) == 0
            {
                return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
            }
            let ctor_id = view
                .list_elem(ind.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let field_idx = term.b;
            if field_idx >= ctor.aux2 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ts = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            if ts.ctx_id != st.ctx_id || !nodes_struct_eq(view, ts.r[0], term.c, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let (head, args) = unwind_app(view, ts.r[1])?;
            let hn = view
                .node(head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if hn.tag != NODE_CONST
                || hn.a != term.a
                || hn.c != ctor.num_uparams as u32
                || args.len() != ind.aux0 as usize
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }

            // 1. Projected field type MUST live in Prop (`Sort u` with `u == 0`)!
            let tfp = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            if tfp.ctx_id != st.ctx_id || !nodes_struct_eq(view, tfp.r[0], ty_id, 0)? {
                return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
            }
            let fp_sort = view
                .node(tfp.r[1])
                .ok_or(StepErr::Reject(RejectReason::PropProjectionLeak))?;
            if fp_sort.tag != NODE_SORT || !level_is_zero(view, fp_sort.a)? {
                return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
            }

            // 2. Verify every depended-upon earlier field `j < field_idx` has an explicit
            //    `T(expected_field_j_ty : Sort 0)` premise in `LISTS[r4 .. r4 + r5]`,
            //    and verify `ty_id` matches the instantiated `field_idx` field type.
            let list_off = st.r[4];
            let list_len = st.r[5];
            let list_end = list_off
                .checked_add(list_len)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if list_end > view.list_count() {
                return Err(StepErr::Reject(RejectReason::BadReference));
            }

            let mut vals: Vec<ProjSubstVal> = args.iter().map(|&a| ProjSubstVal::Node(a)).collect();
            let mut cur = ctor.ty_node;
            for _ in 0..ind.aux0 {
                let n = view
                    .node(cur)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if n.tag != NODE_PI {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                cur = n.b;
            }
            let mut k = 0u32;
            for j in 0..field_idx {
                let n = view
                    .node(cur)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if n.tag != NODE_PI {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                let body = view
                    .node(n.b)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                // If binder 0 (this field `j`) is referenced in the remaining telescope (`body.lbv > 0`):
                if body.lbv > 0 {
                    if k >= list_len {
                        return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                    }
                    let prem_step_id = view
                        .list_elem(list_off + k)
                        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                    let dp = require_premise(view, idx, st.level, prem_step_id, KIND_TYPING)?;
                    if dp.ctx_id != st.ctx_id {
                        return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                    }
                    let ds = view
                        .node(dp.r[1])
                        .ok_or(StepErr::Reject(RejectReason::PropProjectionLeak))?;
                    if ds.tag != NODE_SORT || !level_is_zero(view, ds.a)? {
                        return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                    }
                    if !check_instantiated_node(view, n.a, &vals, hn.b, hn.c, dp.r[0], 0, 0)? {
                        return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                    }
                    k += 1;
                }
                vals.push(ProjSubstVal::Proj(term.a, j, term.c));
                cur = n.b;
            }
            if k != list_len {
                return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
            }
            let field_pi = view
                .node(cur)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if field_pi.tag != NODE_PI {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !check_instantiated_node(view, field_pi.a, &vals, hn.b, hn.c, ty_id, 0, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        // Errata 1 (spec §2a): literal types must be the designated builtins.
        // Before, any constant was accepted (`LitNat 5 : False`).
        T_LIT_NAT => {
            if term.tag != NODE_LIT_NAT || !is_builtin_const(view, ty_id, BUILTIN_NAT)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_LIT_BITSTRING => {
            if term.tag != NODE_LIT_BITSTRING
                || ty.tag != NODE_APP
                || !is_builtin_const(view, ty.a, BUILTIN_BITSTRING)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let bs = view
                .bitstring(term.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let arg = view
                .node(ty.b)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if arg.tag != NODE_LIT_NAT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let len_val = load_nat_node(view, arg)?;
            if len_val != BigNat::from_u64(bs.bit_len as u64) {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        T_LIT_DYADIC => {
            if term.tag != NODE_LIT_DYADIC || !is_builtin_const(view, ty_id, BUILTIN_DYADIC)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        _ => Err(StepErr::Reject(RejectReason::UnknownRule)),
    }
}

fn check_whnf(
    view: &SbirView<'_>,
    idx: u32,
    st: &StepRec,
    declared_deps: &[bool],
) -> Result<(), StepErr> {
    let lhs_id = st.r[0];
    let rhs_id = st.r[1];
    let lhs = view
        .node(lhs_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;

    match st.rule {
        W_BETA => {
            if lhs.tag != NODE_APP {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let lam = view
                .node(lhs.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if lam.tag != NODE_LAM {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let sub = require_premise(view, idx, st.level, st.r[2], KIND_SUBST)?;
            if sub.rule != S_INST
                || !nodes_struct_eq(view, sub.r[0], lam.b, 0)?
                || !nodes_struct_eq(view, sub.r[1], lhs.b, 0)?
                || !nodes_struct_eq(view, sub.r[2], rhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_ZETA => {
            if lhs.tag != NODE_LET {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let sub = require_premise(view, idx, st.level, st.r[2], KIND_SUBST)?;
            if sub.rule != S_INST
                || !nodes_struct_eq(view, sub.r[0], lhs.c, 0)?
                || !nodes_struct_eq(view, sub.r[1], lhs.b, 0)?
                || !nodes_struct_eq(view, sub.r[2], rhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_DELTA => {
            if lhs.tag != NODE_CONST {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let dep = view
                .dep(lhs.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if (dep.kind != DEP_DEF && dep.kind != DEP_THM) || dep.val_node == NONE {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !declared_deps.get(lhs.a as usize).copied().unwrap_or(false) {
                return Err(StepErr::Reject(RejectReason::BadDecl));
            }
            if lhs.c != dep.num_uparams as u32 {
                return Err(StepErr::Reject(RejectReason::LevelMismatch));
            }
            if dep.num_uparams == 0 {
                if !nodes_struct_eq(view, dep.val_node, rhs_id, 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            } else {
                let sub = require_premise(view, idx, st.level, st.r[2], KIND_SUBST)?;
                if sub.rule != S_LEVEL_INST
                    || !nodes_struct_eq(view, sub.r[0], dep.val_node, 0)?
                    || sub.r[1] != lhs.b
                    || sub.r[2] != lhs.c
                    || !nodes_struct_eq(view, sub.r[3], rhs_id, 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            Ok(())
        }
        W_PROJ_RED => {
            let is_v2 = view.header.version == VERSION_V2;
            if lhs.tag != NODE_PROJ {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ind = view
                .dep(lhs.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ind.kind != DEP_INDUCTIVE || ind.aux2 != 1 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if (ind.flags & DEP_FLAG_IS_PROP_IND) != 0 {
                if !is_v2 {
                    return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                }
                let tp = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)
                    .map_err(|_| StepErr::Reject(RejectReason::PropProjectionLeak))?;
                if tp.rule != T_PROJ_PROOF
                    || tp.ctx_id != st.ctx_id
                    || !nodes_struct_eq(view, tp.r[0], lhs_id, 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                }
            }
            let ctor_id = view
                .list_elem(ind.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let (head, args) = unwind_app(view, lhs.c)?;
            let hn = view
                .node(head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if hn.tag != NODE_CONST
                || hn.a != ctor_id
                || args.len() != (ind.aux0 + ctor.aux2) as usize
                || lhs.b >= ctor.aux2
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let field_val = args[(ind.aux0 + lhs.b) as usize];
            if !nodes_struct_eq(view, field_val, rhs_id, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_IOTA_PLAIN => {
            // Strictly non-indexed recursor (`ni == 0`) with full parameter & universe equality!
            // Spine: `Rec(us) params[0..np] motives[0..nm] minors[0..nc] major`
            // Major: `Ctor(us') major_params[0..np] fields[0..nf]`
            // r2 = minor_idx (ctor_idx), r3 = ctor_dep
            let (rec_head, spine_args) = unwind_app(view, lhs_id)?;
            let rn = view
                .node(rec_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rn.tag != NODE_CONST {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rec = view
                .dep(rn.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rec.kind != DEP_REC {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let np = rec.aux1;
            let ni = rec.aux2;
            if ni != 0 {
                return Err(StepErr::Reject(RejectReason::PlainIotaOnIndexedRecursor));
            }
            let num_minors = view
                .list_elem(rec.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let num_motives = view
                .list_elem(rec.spec_off + 1)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let expected_spine = np
                .checked_add(num_motives)
                .and_then(|v| v.checked_add(num_minors))
                .and_then(|v| v.checked_add(1))
                .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?
                as usize;
            if spine_args.len() != expected_spine {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let major = spine_args[expected_spine - 1];
            let (maj_head, maj_args) = unwind_app(view, major)?;
            let mn = view
                .node(maj_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor_id = st.r[3];
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let expected_maj_args = np
                .checked_add(ctor.aux2)
                .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?
                as usize;
            if mn.tag != NODE_CONST
                || mn.a != ctor_id
                || ctor.kind != DEP_CTOR
                || ctor.aux0 != rec.aux0
                || ctor.aux1 != st.r[2]
                || maj_args.len() != expected_maj_args
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            // Compare spine parameters == major parameters!
            for p in 0..np as usize {
                if !nodes_struct_eq(view, spine_args[p], maj_args[p], 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            // Compare universe arguments (recursor has optional eliminator level at index 0).
            check_rec_ctor_levels(view, &rec, rn, mn)?;
            // Check rhs equals `minor` applied to the constructor's `nf` fields + recursive IHs.
            check_iota_minor_args(
                view,
                &rec,
                &ctor,
                rec_head,
                &spine_args,
                mn,
                &maj_args,
                rhs_id,
                num_motives,
                num_minors,
            )
        }
        W_IOTA_IDX => {
            // Structurally closes the `KM-S5` indexed-recursor soundness class!
            // Spine: `Rec(us) params[0..np] motives[0..nm] minors[0..nc] indices[0..ni] major`
            // r2 = ctor_idx, r3 = ctor_dep, r4 = instantiated_ctor_ret_node (after level + param/field subst)
            // r5 = list_off of S_INST chain proving ctor codomain instantiation, r6 = list_len,
            // r7 = optional S_LEVEL_INST step (or NONE if ind.num_uparams == 0).
            let (rec_head, spine_args) = unwind_app(view, lhs_id)?;
            let rn = view
                .node(rec_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rn.tag != NODE_CONST {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rec = view
                .dep(rn.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rec.kind != DEP_REC {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let np = rec.aux1;
            let ni = rec.aux2;
            if ni == 0 {
                return Err(StepErr::Reject(RejectReason::IndexedIotaRequiresIdxRule));
            }
            let num_minors = view
                .list_elem(rec.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let num_motives = view
                .list_elem(rec.spec_off + 1)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let idx_start_u32 = np
                .checked_add(num_motives)
                .and_then(|v| v.checked_add(num_minors))
                .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?;
            let expected_spine = idx_start_u32
                .checked_add(ni)
                .and_then(|v| v.checked_add(1))
                .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?
                as usize;
            if spine_args.len() != expected_spine {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let idx_start = idx_start_u32 as usize;
            let major = spine_args[expected_spine - 1];
            let (maj_head, maj_args) = unwind_app(view, major)?;
            let mn = view
                .node(maj_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor_id = st.r[3];
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let expected_maj_args = np
                .checked_add(ctor.aux2)
                .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?
                as usize;
            if mn.tag != NODE_CONST
                || mn.a != ctor_id
                || ctor.kind != DEP_CTOR
                || ctor.aux0 != rec.aux0
                || ctor.aux1 != st.r[2]
                || maj_args.len() != expected_maj_args
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            // 1. Check spine params == major params
            for p in 0..np as usize {
                if !nodes_struct_eq(view, spine_args[p], maj_args[p], 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            // 2. Check recursor vs major universe args
            check_rec_ctor_levels(view, &rec, rn, mn)?;

            // 3. Instantiate ctor.ty_node with major's levels (if any) and then its `np + nf` args
            //    via verified S_LEVEL_INST + S_INST steps, arriving at `inst_ret = st.r[4]`.
            let mut cur_ty = if ctor.num_uparams == 0 {
                if st.r[7] != NONE {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                ctor.ty_node
            } else {
                let sl = require_premise(view, idx, st.level, st.r[7], KIND_SUBST)?;
                if sl.rule != S_LEVEL_INST
                    || !nodes_struct_eq(view, sl.r[0], ctor.ty_node, 0)?
                    || sl.r[1] != mn.b
                    || sl.r[2] != mn.c
                {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                sl.r[3]
            };

            let chain_off = st.r[5];
            let chain_len = st.r[6];
            let chain_end = chain_off
                .checked_add(chain_len)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if chain_end > view.list_count() {
                return Err(StepErr::Reject(RejectReason::BadReference));
            }
            if chain_len != expected_maj_args as u32 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            for k in 0..chain_len {
                let pi = view
                    .node(cur_ty)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if pi.tag != NODE_PI {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                let s_id = view
                    .list_elem(chain_off + k)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                let sub = require_premise(view, idx, st.level, s_id, KIND_SUBST)?;
                if sub.rule != S_INST
                    || !nodes_struct_eq(view, sub.r[0], pi.b, 0)?
                    || !nodes_struct_eq(view, sub.r[1], maj_args[k as usize], 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                cur_ty = sub.r[2];
            }
            if !nodes_struct_eq(view, cur_ty, st.r[4], 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }

            // 4. Unwind instantiated constructor return type `Ind(us) ret_params[0..np] ret_indices[0..ni]`
            //    and verify head == Ind, levels == major levels, ret_params == spine_params,
            //    AND ret_indices == spine_indices!
            let (ret_head, ret_args) = unwind_app(view, cur_ty)?;
            let rhn = view
                .node(ret_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rhn.tag != NODE_CONST
                || rhn.a != rec.aux0
                || rhn.c != mn.c
                || ret_args.len() != (np + ni) as usize
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            for u in 0..mn.c {
                let la = view
                    .list_elem(rhn.b + u)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                let lb = view
                    .list_elem(mn.b + u)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if !level_eq(view, la, lb)? {
                    return Err(StepErr::Reject(RejectReason::LevelMismatch));
                }
            }
            for p in 0..np as usize {
                if !nodes_struct_eq(view, ret_args[p], spine_args[p], 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            for j in 0..ni as usize {
                if !nodes_struct_eq(view, ret_args[np as usize + j], spine_args[idx_start + j], 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }

            // 5. Check rhs == minor applied to major's `nf` fields + recursive IHs
            check_iota_minor_args(
                view,
                &rec,
                &ctor,
                rec_head,
                &spine_args,
                mn,
                &maj_args,
                rhs_id,
                num_motives,
                num_minors,
            )
        }
        W_QUOT_RED => {
            // lhs = Quot.lift α r β f h (Quot.mk α' r' a)  ~>  rhs = App(f, a)
            let (head, args) = unwind_app(view, lhs_id)?;
            let hn = view
                .node(head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if hn.tag != NODE_CONST || args.len() != 6 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let lift_dep = view
                .dep(hn.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if lift_dep.kind != DEP_QUOT || lift_dep.aux0 != 2 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let (mk_head, mk_args) = unwind_app(view, args[5])?;
            let mhn = view
                .node(mk_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if mhn.tag != NODE_CONST || mk_args.len() != 3 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let mk_dep = view
                .dep(mhn.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if mk_dep.kind != DEP_QUOT || mk_dep.aux0 != 1 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rhs = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rhs.tag != NODE_APP
                || !nodes_struct_eq(view, rhs.a, args[3], 0)?
                || !nodes_struct_eq(view, rhs.b, mk_args[2], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_NAT_OP => {
            let is_v2 = view.header.version == VERSION_V2;
            // r2 = op_code (1..=15), lhs = App(App(op, LitNat a), LitNat b) (or App(op, LitNat a) for LOG2)
            let op = st.r[2];
            if !(1..=15).contains(&op) {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let (head, args) = unwind_app(view, lhs_id)?;
            // Errata 1: the applied function must be the builtin for `op`
            // (spec §2a). Before this check, any constant applied to literals
            // could be claimed to compute any operation (42 ≡ 13).
            if !is_builtin_const(view, head, BUILTIN_NAT_OP_BASE + op)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let max_limbs = view.header.max_limbs;
            let rhs_node = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;

            if op == NAT_OP_LOG2 {
                if rhs_node.tag != NODE_LIT_NAT {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                let expected = load_nat_node(view, rhs_node)?;
                if args.len() != 1 {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                let a = load_nat_node(
                    view,
                    view.node(args[0])
                        .ok_or(StepErr::Reject(RejectReason::BadReference))?,
                )?;
                let res = BigNat::from_u64(a.bit_len().saturating_sub(1) as u64);
                return if res == expected {
                    Ok(())
                } else {
                    Err(StepErr::Reject(RejectReason::PremiseMismatch))
                };
            }

            if args.len() != 2 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let a = load_nat_node(
                view,
                view.node(args[0])
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?,
            )?;
            let b = load_nat_node(
                view,
                view.node(args[1])
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?,
            )?;
            if is_v2 && (op == NAT_OP_BEQ || op == NAT_OP_BLE) {
                let bool_res = if op == NAT_OP_BEQ {
                    a == b
                } else {
                    a.cmp_nat(&b) != core::cmp::Ordering::Greater
                };
                let expected_id = if bool_res {
                    BUILTIN_BOOL_TRUE
                } else {
                    BUILTIN_BOOL_FALSE
                };
                if !is_builtin_const(view, rhs_id, expected_id)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                return Ok(());
            }
            if rhs_node.tag != NODE_LIT_NAT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let expected = load_nat_node(view, rhs_node)?;
            let computed = match op {
                NAT_OP_ADD => a.add(&b, max_limbs)?,
                NAT_OP_SUB => a.sub_trunc(&b),
                NAT_OP_MUL => a.mul(&b, max_limbs)?,
                NAT_OP_DIV => a.div_rem(&b, max_limbs)?.0,
                NAT_OP_MOD => a.div_rem(&b, max_limbs)?.1,
                NAT_OP_GCD => a.gcd(&b, max_limbs)?,
                NAT_OP_BEQ => BigNat::from_u64(if a == b { 1 } else { 0 }),
                NAT_OP_BLE => BigNat::from_u64(if a.cmp_nat(&b) != core::cmp::Ordering::Greater {
                    1
                } else {
                    0
                }),
                NAT_OP_POW => a.pow(&b, max_limbs)?,
                NAT_OP_LAND => a.bit_and(&b),
                NAT_OP_LOR => a.bit_or(&b),
                NAT_OP_XOR => a.bit_xor(&b),
                NAT_OP_SHL => {
                    let s = b
                        .to_u64()
                        .and_then(|v| u32::try_from(v).ok())
                        .ok_or(StepErr::Inconclusive(InconclusiveReason::LimbOverflow))?;
                    a.shl(s, max_limbs)?
                }
                NAT_OP_SHR => {
                    let s = b
                        .to_u64()
                        .and_then(|v| u32::try_from(v).ok())
                        .unwrap_or(u32::MAX);
                    a.shr(s)
                }
                _ => return Err(StepErr::Reject(RejectReason::UnknownRule)),
            };
            if computed != expected {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_NAT_ZERO => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            if !is_builtin_const(view, lhs_id, BUILTIN_NAT_ZERO)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rhs_node = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rhs_node.tag != NODE_LIT_NAT || rhs_node.b != 0 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_NAT_SUCC => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let (head, args) = unwind_app(view, lhs_id)?;
            if args.len() != 1 || !is_builtin_const(view, head, BUILTIN_NAT_SUCC)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let arg_node = view
                .node(args[0])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if arg_node.tag != NODE_LIT_NAT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let n = load_nat_node(view, arg_node)?;
            let rhs_node = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rhs_node.tag != NODE_LIT_NAT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let expected = load_nat_node(view, rhs_node)?;
            let one = BigNat::from_u64(1);
            let computed = n.add(&one, view.header.max_limbs)?;
            if computed != expected {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_IOTA_NAT => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let (rec_head, spine_args) = unwind_app(view, lhs_id)?;
            let rn = view
                .node(rec_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rn.tag != NODE_CONST {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rec = view
                .dep(rn.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rec.kind != DEP_REC || rec.aux1 != 0 || rec.aux2 != 0 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let num_minors = view
                .list_elem(rec.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let num_motives = view
                .list_elem(rec.spec_off + 1)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if num_minors != 2 || num_motives != 1 || spine_args.len() != 4 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let major_node = view
                .node(spine_args[3])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if major_node.tag != NODE_LIT_NAT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let n = load_nat_node(view, major_node)?;
            if n.is_zero() {
                if !nodes_struct_eq(view, spine_args[1], rhs_id, 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                return Ok(());
            }
            let pred = n.sub_trunc(&BigNat::from_u64(1));
            let (rhs_head, rhs_args) = unwind_app(view, rhs_id)?;
            if rhs_args.len() != 2
                || !nodes_struct_eq(view, rhs_head, spine_args[2], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let pred_node = view
                .node(rhs_args[0])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if pred_node.tag != NODE_LIT_NAT || load_nat_node(view, pred_node)? != pred {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let (rec_pred_head, rec_pred_args) = unwind_app(view, rhs_args[1])?;
            if rec_pred_args.len() != 4
                || !nodes_struct_eq(view, rec_pred_head, rec_head, 0)?
                || !nodes_struct_eq(view, rec_pred_args[0], spine_args[0], 0)?
                || !nodes_struct_eq(view, rec_pred_args[1], spine_args[1], 0)?
                || !nodes_struct_eq(view, rec_pred_args[2], spine_args[2], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let rec_pred_major = view
                .node(rec_pred_args[3])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if rec_pred_major.tag != NODE_LIT_NAT || load_nat_node(view, rec_pred_major)? != pred {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        W_DELTA_LOCAL => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            if lhs.tag != NODE_BVAR || st.ctx_id == NONE {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let mut cur_ctx = st.ctx_id;
            for _ in 0..lhs.a {
                let c = view
                    .ctx(cur_ctx)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if c.parent == NONE {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                cur_ctx = c.parent;
            }
            let entry = view
                .ctx(cur_ctx)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if entry.val_node == NONE {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !check_shift(view, entry.val_node, lhs.a + 1, 0, rhs_id, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        _ => Err(StepErr::Reject(RejectReason::UnknownRule)),
    }
}

fn check_rec_ctor_levels(
    view: &SbirView<'_>,
    rec: &DepRec,
    rn: NodeRec,
    mn: NodeRec,
) -> Result<(), StepErr> {
    let ind = view
        .dep(rec.aux0)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if mn.c != ind.num_uparams as u32 {
        return Err(StepErr::Reject(RejectReason::LevelMismatch));
    }
    let has_elim_lvl = (ind.flags & DEP_FLAG_ALLOWS_LARGE_ELIM) != 0
        || (ind.flags & DEP_FLAG_IS_PROP_IND) == 0;
    let offset = if has_elim_lvl { 1u32 } else { 0u32 };
    if rn.c != mn.c + offset {
        return Err(StepErr::Reject(RejectReason::LevelMismatch));
    }
    for u in 0..mn.c {
        let lr = view
            .list_elem(rn.b + offset + u)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        let lm = view
            .list_elem(mn.b + u)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if !level_eq(view, lr, lm)? {
            return Err(StepErr::Reject(RejectReason::LevelMismatch));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_iota_minor_args(
    view: &SbirView<'_>,
    rec: &DepRec,
    ctor: &DepRec,
    rec_head: u32,
    spine_args: &[u32],
    mn: NodeRec,
    maj_args: &[u32],
    rhs_id: u32,
    num_motives: u32,
    num_minors: u32,
) -> Result<(), StepErr> {
    let np = rec.aux1;
    let ni = rec.aux2;
    let nf = ctor.aux2;
    let minor = spine_args[(np + num_motives + ctor.aux1) as usize];
    let (rhs_head, rhs_args) = unwind_app(view, rhs_id)?;
    if !nodes_struct_eq(view, rhs_head, minor, 0)? || rhs_args.len() < nf as usize {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }
    for f in 0..nf as usize {
        if !nodes_struct_eq(view, rhs_args[f], maj_args[np as usize + f], 0)? {
            return Err(StepErr::Reject(RejectReason::PremiseMismatch));
        }
    }

    let mut cur = ctor.ty_node;
    for _ in 0..np {
        let n = view
            .node(cur)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if n.tag != NODE_PI {
            return Err(StepErr::Reject(RejectReason::PremiseMismatch));
        }
        cur = n.b;
    }

    let mut vals: Vec<ProjSubstVal> = maj_args[..np as usize]
        .iter()
        .map(|&a| ProjSubstVal::Node(a))
        .collect();
    let prefix_len = (np + num_motives + num_minors) as usize;
    let mut ih_idx = nf as usize;

    for f in 0..nf as usize {
        let n = view
            .node(cur)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if n.tag != NODE_PI {
            return Err(StepErr::Reject(RejectReason::PremiseMismatch));
        }
        let mut f_dom = n.a;
        let mut k_pi = 0u32;
        loop {
            let fn_node = view
                .node(f_dom)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if fn_node.tag == NODE_PI {
                k_pi = k_pi
                    .checked_add(1)
                    .ok_or(StepErr::Reject(RejectReason::PremiseMismatch))?;
                f_dom = fn_node.b;
            } else {
                break;
            }
        }
        let (f_head, f_args) = unwind_app(view, f_dom)?;
        let f_hn = view
            .node(f_head)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if f_hn.tag == NODE_CONST && f_hn.a == rec.aux0 {
            if ih_idx >= rhs_args.len() || f_args.len() != (np + ni) as usize {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let mut ih_body = rhs_args[ih_idx];
            ih_idx += 1;
            for _ in 0..k_pi {
                let ln = view
                    .node(ih_body)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if ln.tag != NODE_LAM {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                ih_body = ln.b;
            }
            let (ih_head, ih_args) = unwind_app(view, ih_body)?;
            if !nodes_struct_eq(view, ih_head, rec_head, 0)?
                || ih_args.len() != prefix_len + ni as usize + 1
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            for m in 0..prefix_len {
                if !check_shift(view, spine_args[m], k_pi, 0, ih_args[m], 0)? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            for j in 0..ni as usize {
                if !check_instantiated_node(
                    view,
                    f_args[np as usize + j],
                    &vals,
                    mn.b,
                    mn.c,
                    ih_args[prefix_len + j],
                    k_pi,
                    0,
                )? {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
            }
            let mut field_app = ih_args[prefix_len + ni as usize];
            for rev in 0..k_pi {
                let an = view
                    .node(field_app)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if an.tag != NODE_APP {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                let bv = view
                    .node(an.b)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if bv.tag != NODE_BVAR || bv.a != rev {
                    return Err(StepErr::Reject(RejectReason::PremiseMismatch));
                }
                field_app = an.a;
            }
            if !check_shift(
                view,
                maj_args[np as usize + f],
                k_pi,
                0,
                field_app,
                0,
            )? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
        }
        vals.push(ProjSubstVal::Node(maj_args[np as usize + f]));
        cur = n.b;
    }
    if ih_idx != rhs_args.len() {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }
    Ok(())
}

fn load_nat_node(view: &SbirView<'_>, n: NodeRec) -> Result<BigNat, StepErr> {
    if n.tag != NODE_LIT_NAT {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }
    if n.b > view.header.max_limbs {
        return Err(StepErr::Inconclusive(InconclusiveReason::LimbOverflow));
    }
    let end = n
        .a
        .checked_add(n.b)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if end > view.limb_count() {
        return Err(StepErr::Reject(RejectReason::BadReference));
    }
    let mut limbs = Vec::with_capacity(n.b as usize);
    for k in 0..n.b {
        limbs.push(
            view.limb(n.a + k)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?,
        );
    }
    match BigNat::from_canonical_limbs(limbs, view.header.max_limbs)? {
        Some(v) => Ok(v),
        None => Err(StepErr::Reject(RejectReason::PremiseMismatch)),
    }
}

fn check_conv(view: &SbirView<'_>, idx: u32, st: &StepRec) -> Result<(), StepErr> {
    let lhs_id = st.r[0];
    let rhs_id = st.r[1];
    match st.rule {
        C_REFL => {
            if !nodes_struct_eq(view, lhs_id, rhs_id, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_SYM => {
            let p = require_premise(view, idx, st.level, st.r[2], KIND_CONV)?;
            if p.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, p.r[0], rhs_id, 0)?
                || !nodes_struct_eq(view, p.r[1], lhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_TRANS => {
            let p1 = require_premise(view, idx, st.level, st.r[2], KIND_CONV)?;
            let p2 = require_premise(view, idx, st.level, st.r[3], KIND_CONV)?;
            if p1.ctx_id != st.ctx_id
                || p2.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, p1.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, p1.r[1], p2.r[0], 0)?
                || !nodes_struct_eq(view, p2.r[1], rhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_SORT_EQ => {
            let na = view
                .node(lhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let nb = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if na.tag != NODE_SORT || nb.tag != NODE_SORT {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !level_eq(view, na.a, nb.a)? {
                return Err(StepErr::Reject(RejectReason::LevelMismatch));
            }
            Ok(())
        }
        C_WHNF => {
            let p = require_premise(view, idx, st.level, st.r[2], KIND_WHNF)?;
            if p.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, p.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, p.r[1], rhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_CONG_APP => {
            let na = view
                .node(lhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let nb = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let pf = require_premise(view, idx, st.level, st.r[2], KIND_CONV)?;
            let pa = require_premise(view, idx, st.level, st.r[3], KIND_CONV)?;
            if na.tag != NODE_APP
                || nb.tag != NODE_APP
                || pf.ctx_id != st.ctx_id
                || pa.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, pf.r[0], na.a, 0)?
                || !nodes_struct_eq(view, pf.r[1], nb.a, 0)?
                || !nodes_struct_eq(view, pa.r[0], na.b, 0)?
                || !nodes_struct_eq(view, pa.r[1], nb.b, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_CONG_LAM | C_CONG_PI => {
            let expected_tag = if st.rule == C_CONG_LAM {
                NODE_LAM
            } else {
                NODE_PI
            };
            let na = view
                .node(lhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let nb = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let pd = require_premise(view, idx, st.level, st.r[2], KIND_CONV)?;
            let pb = require_premise(view, idx, st.level, st.r[3], KIND_CONV)?;
            if na.tag != expected_tag
                || nb.tag != expected_tag
                || pd.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, pd.r[0], na.a, 0)?
                || !nodes_struct_eq(view, pd.r[1], nb.a, 0)?
                || !check_ctx_extends(view, pb.ctx_id, st.ctx_id, na.a, NONE)?
                || !nodes_struct_eq(view, pb.r[0], na.b, 0)?
                || !nodes_struct_eq(view, pb.r[1], nb.b, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_CONG_PROJ => {
            let is_v2 = view.header.version == VERSION_V2;
            let na = view
                .node(lhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let nb = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if na.tag != NODE_PROJ || nb.tag != NODE_PROJ || na.a != nb.a || na.b != nb.b {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ind = view
                .dep(na.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if (ind.flags & DEP_FLAG_IS_PROP_IND) != 0 {
                if !is_v2 {
                    return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                }
                let tp = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)
                    .map_err(|_| StepErr::Reject(RejectReason::PropProjectionLeak))?;
                if tp.rule != T_PROJ_PROOF
                    || tp.ctx_id != st.ctx_id
                    || !nodes_struct_eq(view, tp.r[0], lhs_id, 0)?
                {
                    return Err(StepErr::Reject(RejectReason::PropProjectionLeak));
                }
            }
            let ps = require_premise(view, idx, st.level, st.r[2], KIND_CONV)?;
            if ps.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, ps.r[0], na.c, 0)?
                || !nodes_struct_eq(view, ps.r[1], nb.c, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_PROOF_IRREL => {
            let ta = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let tb = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            let tp = require_premise(view, idx, st.level, st.r[4], KIND_TYPING)?;
            if ta.ctx_id != st.ctx_id
                || tb.ctx_id != st.ctx_id
                || tp.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, ta.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, tb.r[0], rhs_id, 0)?
                || !nodes_struct_eq(view, ta.r[1], tb.r[1], 0)?
                || !nodes_struct_eq(view, tp.r[0], ta.r[1], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ps = view
                .node(tp.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ps.tag != NODE_SORT || !level_is_zero(view, ps.a)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_EVAL => {
            let ev = require_premise(view, idx, st.level, st.r[2], KIND_EVAL)?;
            if !nodes_struct_eq(view, ev.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, ev.r[1], rhs_id, 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_ETA_FUN => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let tl = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let tr = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            if tl.ctx_id != st.ctx_id
                || tr.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, tl.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, tr.r[0], rhs_id, 0)?
                || !nodes_struct_eq(view, tl.r[1], tr.r[1], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ty = view
                .node(tl.r[1])
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ty.tag != NODE_PI {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !is_eta_fun(view, lhs_id, rhs_id)? && !is_eta_fun(view, rhs_id, lhs_id)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_ETA_STRUCT => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let ind_dep = st.r[4];
            let ind = view
                .dep(ind_dep)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if ind.kind != DEP_INDUCTIVE
                || (ind.flags & DEP_FLAG_IS_PROP_IND) != 0
                || ind.aux2 != 1
                || ind.aux1 != 0
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let ctor_id = view
                .list_elem(ind.spec_off)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let ctor = view
                .dep(ctor_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let tl = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
            let tr = require_premise(view, idx, st.level, st.r[3], KIND_TYPING)?;
            if tl.ctx_id != st.ctx_id
                || tr.ctx_id != st.ctx_id
                || !nodes_struct_eq(view, tl.r[0], lhs_id, 0)?
                || !nodes_struct_eq(view, tr.r[0], rhs_id, 0)?
                || !nodes_struct_eq(view, tl.r[1], tr.r[1], 0)?
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let (ty_head, ty_params) = unwind_app(view, tl.r[1])?;
            let thn = view
                .node(ty_head)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if thn.tag != NODE_CONST
                || thn.a != ind_dep
                || thn.c != ind.num_uparams as u32
                || ty_params.len() != ind.aux0 as usize
            {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            if !is_eta_struct(
                view,
                lhs_id,
                rhs_id,
                ind_dep,
                ctor_id,
                thn.b,
                thn.c,
                &ty_params,
                ctor.aux2,
            )? && !is_eta_struct(
                view,
                rhs_id,
                lhs_id,
                ind_dep,
                ctor_id,
                thn.b,
                thn.c,
                &ty_params,
                ctor.aux2,
            )? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        C_CONST_EQ => {
            if view.header.version != VERSION_V2 {
                return Err(StepErr::Reject(RejectReason::UnknownRule));
            }
            let na = view
                .node(lhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            let nb = view
                .node(rhs_id)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if na.tag != NODE_CONST || nb.tag != NODE_CONST || na.a != nb.a || na.c != nb.c {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            let dep = view
                .dep(na.a)
                .ok_or(StepErr::Reject(RejectReason::BadReference))?;
            if na.c != dep.num_uparams as u32 {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            for j in 0..na.c {
                let la = view
                    .list_elem(na.b + j)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                let lb = view
                    .list_elem(nb.b + j)
                    .ok_or(StepErr::Reject(RejectReason::BadReference))?;
                if !level_eq(view, la, lb)? {
                    return Err(StepErr::Reject(RejectReason::LevelMismatch));
                }
            }
            Ok(())
        }
        _ => Err(StepErr::Reject(RejectReason::UnknownRule)),
    }
}

fn is_eta_fun(view: &SbirView<'_>, lam_id: u32, f_id: u32) -> Result<bool, StepErr> {
    let lam = view
        .node(lam_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if lam.tag != NODE_LAM {
        return Ok(false);
    }
    let body = view
        .node(lam.b)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if body.tag != NODE_APP {
        return Ok(false);
    }
    let arg = view
        .node(body.b)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if arg.tag != NODE_BVAR || arg.a != 0 {
        return Ok(false);
    }
    Ok(check_shift(view, f_id, 1, 0, body.a, 0)?)
}

#[allow(clippy::too_many_arguments)]
fn is_eta_struct(
    view: &SbirView<'_>,
    ctor_app_id: u32,
    s_id: u32,
    ind_dep: u32,
    ctor_id: u32,
    ind_lv_off: u32,
    ind_lv_len: u32,
    ty_params: &[u32],
    nf: u32,
) -> Result<bool, StepErr> {
    let (head, args) = unwind_app(view, ctor_app_id)?;
    let hn = view
        .node(head)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if hn.tag != NODE_CONST || hn.a != ctor_id || hn.c != ind_lv_len {
        return Ok(false);
    }
    for k in 0..ind_lv_len {
        let la = view
            .list_elem(hn.b + k)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        let lb = view
            .list_elem(ind_lv_off + k)
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if !levels_struct_eq(view, la, lb, 0)? {
            return Ok(false);
        }
    }
    let np = ty_params.len();
    if args.len() != np + nf as usize {
        return Ok(false);
    }
    for p in 0..np {
        if !nodes_struct_eq(view, args[p], ty_params[p], 0)? {
            return Ok(false);
        }
    }
    for f in 0..nf {
        let fn_node = view
            .node(args[np + f as usize])
            .ok_or(StepErr::Reject(RejectReason::BadReference))?;
        if fn_node.tag != NODE_PROJ
            || fn_node.a != ind_dep
            || fn_node.b != f
            || !nodes_struct_eq(view, fn_node.c, s_id, 0)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn check_subst_step(view: &SbirView<'_>, _idx: u32, st: &StepRec) -> Result<(), StepErr> {
    match st.rule {
        S_INST => {
            if !check_subst(view, st.r[0], st.r[1], st.r[2], 0, 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        S_LEVEL_INST => {
            if !check_level_inst_node(view, st.r[0], st.r[1], st.r[2], st.r[3], 0)? {
                return Err(StepErr::Reject(RejectReason::PremiseMismatch));
            }
            Ok(())
        }
        _ => Err(StepErr::Reject(RejectReason::UnknownRule)),
    }
}

fn check_eval(view: &SbirView<'_>, _idx: u32, st: &StepRec) -> Result<(), StepErr> {
    if st.rule != E_EVAL {
        return Err(StepErr::Reject(RejectReason::UnknownRule));
    }
    let lhs_id = st.r[0];
    let rhs_id = st.r[1];
    let engine_id = st.r[2];
    let pc_start = st.r[3];
    let pc_len = st.r[4];
    let step_limit = st.r[5];

    let lhs = view
        .node(lhs_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if lhs.lbv != 0 {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }
    // Errata 2 (spec §3.5): E_EVAL certifies a computation, "program P
    // evaluates to the literal rhs". No SBIR term denotes a VM program, so
    // `lhs` cannot be bound to P; it must be the same literal as `rhs`.
    // Before, any closed `lhs` was accepted, and C_EVAL then concluded
    // `lhs ≡ rhs` for unrelated terms (e.g. LitBitString(0x57) ≡ LitNat(1)).
    if !nodes_struct_eq(view, lhs_id, rhs_id, 0)? {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }
    if step_limit == 0 || step_limit > view.header.step_budget {
        return Err(StepErr::Reject(RejectReason::PremiseMismatch));
    }

    // Engine must exist in ENGINE_TABLE with exact_integer == 1 and engine_id == ENGINE_EXACT_VM_V1.
    let mut found = false;
    for i in 0..view.engine_count() {
        if let Some(e) = view.engine(i) {
            if e.engine_id == engine_id
                && e.engine_id == ENGINE_EXACT_VM_V1
                && e.exact_integer == 1
                && pc_len <= e.max_opcodes
            {
                found = true;
                break;
            }
        }
    }
    if !found {
        return Err(StepErr::Reject(RejectReason::UnknownRule));
    }

    // Reject non-canonical trailing zero limbs in VM_LOAD_NAT / VM_LOAD_NEG_INT wire slices.
    let pc_end = pc_start
        .checked_add(pc_len)
        .ok_or(StepErr::Reject(RejectReason::VmBadProgram))?;
    if pc_end > view.vm_count() {
        return Err(StepErr::Reject(RejectReason::VmBadProgram));
    }
    for pc in pc_start..pc_end {
        let ins = view
            .vm_instr(pc)
            .ok_or(StepErr::Reject(RejectReason::VmBadProgram))?;
        if (ins.opcode == VM_LOAD_NAT || ins.opcode == VM_LOAD_NEG_INT) && ins.src1 > 0 {
            let end = ins
                .src0
                .checked_add(ins.src1)
                .ok_or(StepErr::Reject(RejectReason::VmBadProgram))?;
            if end > view.limb_count() {
                return Err(StepErr::Reject(RejectReason::VmBadProgram));
            }
            if view.limb(end - 1) == Some(0) {
                return Err(StepErr::Reject(RejectReason::VmBadProgram));
            }
        }
    }

    let computed = eval_vm_slice(view, pc_start, pc_len, step_limit)?;
    if !vm_val_matches_node(view, &computed, rhs_id)? {
        return Err(StepErr::Reject(RejectReason::VmValueMismatch));
    }
    Ok(())
}

fn check_decl(
    view: &SbirView<'_>,
    idx: u32,
    st: &StepRec,
    declared_deps: &mut [bool],
) -> Result<(), StepErr> {
    if st.rule != D_DECL {
        return Err(StepErr::Reject(RejectReason::UnknownRule));
    }
    let dep_id = st.r[0];
    let dep = view
        .dep(dep_id)
        .ok_or(StepErr::Reject(RejectReason::BadReference))?;
    if (dep.flags & DEP_FLAG_FORBIDDEN_AXIOM) != 0 {
        return Err(StepErr::Reject(RejectReason::ForbiddenAxiom));
    }
    if (dep.kind == DEP_DEF || dep.kind == DEP_THM) && dep.val_node == NONE {
        return Err(StepErr::Reject(RejectReason::BadDecl));
    }
    if matches!(
        dep.kind,
        DEP_INDUCTIVE | DEP_CTOR | DEP_REC | DEP_QUOT
    ) {
        check_decl_inductive(view, dep_id, &dep)
            .map_err(|e| StepErr::Reject(RejectReason::Inductive(e)))?;
    }
    // r1 = typing step proving `[] |- dep.ty_node : Sort _`
    let t_ty = require_premise(view, idx, st.level, st.r[1], KIND_TYPING)?;
    if t_ty.ctx_id != NONE || !nodes_struct_eq(view, t_ty.r[0], dep.ty_node, 0)? {
        return Err(StepErr::Reject(RejectReason::BadDecl));
    }
    let s = view
        .node(t_ty.r[1])
        .ok_or(StepErr::Reject(RejectReason::BadDecl))?;
    if s.tag != NODE_SORT {
        return Err(StepErr::Reject(RejectReason::BadDecl));
    }
    // If def/thm has a value, r2 must prove `[] |- dep.val_node : dep.ty_node`
    if dep.val_node != NONE {
        let t_val = require_premise(view, idx, st.level, st.r[2], KIND_TYPING)?;
        if t_val.ctx_id != NONE
            || !nodes_struct_eq(view, t_val.r[0], dep.val_node, 0)?
            || !nodes_struct_eq(view, t_val.r[1], dep.ty_node, 0)?
        {
            return Err(StepErr::Reject(RejectReason::BadDecl));
        }
    }
    if let Some(slot) = declared_deps.get_mut(dep_id as usize) {
        *slot = true;
    }
    Ok(())
}
