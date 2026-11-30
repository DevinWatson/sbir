use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::ir::*;
use crate::passes::{canonicalize_thm_type, count_decl_uses, pass1_tree_shake};

#[derive(Clone, Debug)]
pub struct CloneHotspot {
    pub decl_name: String,
    pub expr_id: ExprId,
    pub uses: u32,
    pub size: u32,
    pub depth: u32,
    pub saving: u32,
}

#[derive(Clone, Debug)]
pub struct RefactorPlan {
    pub dead_decls: Vec<String>,
    pub semantic_dup_groups: Vec<Vec<String>>,
    pub hyp_perm_dup_groups: Vec<Vec<String>>,
    pub single_use_inline_candidates: Vec<String>,
    pub clone_hotspots: Vec<CloneHotspot>,
}

pub fn analyze_refactor_plan(g: &SpineGraph, root_vec: &[DeclId]) -> RefactorPlan {
    let mut work = g.clone();
    pass1_tree_shake(&mut work, root_vec);

    let mut dead_decls = Vec::new();
    for d in &work.decls {
        if !d.alive {
            dead_decls.push(d.name.clone());
        }
    }

    let roots: HashSet<DeclId> = root_vec.iter().copied().collect();
    let uses = count_decl_uses(&work);

    let mut single_use_inline_candidates = Vec::new();
    let mut exact_groups: HashMap<(usize, ExprId), Vec<String>> = HashMap::new();
    let mut canon_groups: HashMap<(usize, ExprId), Vec<(String, ExprId)>> = HashMap::new();

    for i in 0..work.decls.len() {
        if !work.decls[i].alive || work.decls[i].kind != DeclKind::Thm {
            continue;
        }
        let id = work.decls[i].id;
        let name = work.decls[i].name.clone();
        let ty = work.decls[i].ty;
        let num_up = work.decls[i].level_params.len();

        if !roots.contains(&id) && uses[id as usize] == 1 {
            single_use_inline_candidates.push(name.clone());
        }

        exact_groups
            .entry((num_up, ty))
            .or_default()
            .push(name.clone());

        let (canon_ty, _, _) = canonicalize_thm_type(&mut work, ty);
        canon_groups
            .entry((num_up, canon_ty))
            .or_default()
            .push((name, ty));
    }

    let mut semantic_dup_groups: Vec<Vec<String>> = exact_groups
        .into_values()
        .filter(|v| v.len() >= 2)
        .collect();
    semantic_dup_groups.sort();

    let mut hyp_perm_dup_groups: Vec<Vec<String>> = Vec::new();
    for (_, entries) in canon_groups {
        if entries.len() < 2 {
            continue;
        }
        let distinct_raw_tys: HashSet<ExprId> = entries.iter().map(|(_, ty)| *ty).collect();
        if distinct_raw_tys.len() >= 2 {
            let mut names: Vec<String> = entries.into_iter().map(|(n, _)| n).collect();
            names.sort();
            hyp_perm_dup_groups.push(names);
        }
    }
    hyp_perm_dup_groups.sort();

    let mut clone_hotspots = Vec::new();
    for d in &work.decls {
        if !d.alive || d.kind != DeclKind::Thm {
            continue;
        }
        let Some(val) = d.val else { continue };
        let mut counts: HashMap<ExprId, u32> = HashMap::new();
        let mut stack = vec![val];
        while let Some(e) = stack.pop() {
            if work.expr_lbv(e) == 0 && work.expr_depth(e) >= 2 && work.expr_size(e) >= 4 {
                *counts.entry(e).or_insert(0) += 1;
            }
            match &work.exprs[e as usize] {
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
        for (e, u) in counts {
            if u < 2 {
                continue;
            }
            let sz = work.expr_size(e);
            let cost_inlined = u.saturating_mul(sz);
            let cost_shared = sz.saturating_add(u).saturating_add(2);
            if cost_shared < cost_inlined {
                clone_hotspots.push(CloneHotspot {
                    decl_name: d.name.clone(),
                    expr_id: e,
                    uses: u,
                    size: sz,
                    depth: work.expr_depth(e),
                    saving: cost_inlined - cost_shared,
                });
            }
        }
    }
    clone_hotspots.sort_by(|a, b| b.saving.cmp(&a.saving).then_with(|| a.decl_name.cmp(&b.decl_name)));

    RefactorPlan {
        dead_decls,
        semantic_dup_groups,
        hyp_perm_dup_groups,
        single_use_inline_candidates,
        clone_hotspots,
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn plan_to_json(plan: &RefactorPlan) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(
        out,
        "  \"dead_decls\": [{}],",
        plan.dead_decls
            .iter()
            .map(|s| json_escape(s))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let sem: Vec<String> = plan
        .semantic_dup_groups
        .iter()
        .map(|g| format!("[{}]", g.iter().map(|s| json_escape(s)).collect::<Vec<_>>().join(", ")))
        .collect();
    let _ = writeln!(out, "  \"semantic_duplicate_groups\": [{}],", sem.join(", "));
    let hyp: Vec<String> = plan
        .hyp_perm_dup_groups
        .iter()
        .map(|g| format!("[{}]", g.iter().map(|s| json_escape(s)).collect::<Vec<_>>().join(", ")))
        .collect();
    let _ = writeln!(out, "  \"hyp_perm_duplicate_groups\": [{}],", hyp.join(", "));
    let _ = writeln!(
        out,
        "  \"single_use_inline_candidates\": [{}],",
        plan.single_use_inline_candidates
            .iter()
            .map(|s| json_escape(s))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let hotspots: Vec<String> = plan
        .clone_hotspots
        .iter()
        .map(|h| {
            format!(
                "{{\"decl\": {}, \"expr_id\": {}, \"uses\": {}, \"size\": {}, \"depth\": {}, \"saving\": {}}}",
                json_escape(&h.decl_name),
                h.expr_id,
                h.uses,
                h.size,
                h.depth,
                h.saving
            )
        })
        .collect();
    let _ = writeln!(out, "  \"clone_hotspots\": [{}]", hotspots.join(", "));
    out.push_str("}\n");
    out
}
