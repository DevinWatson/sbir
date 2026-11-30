use std::collections::HashSet;
use std::fmt::Write as _;

use crate::ir::*;
use crate::passes::collect_expr_decl_refs;

pub fn is_lean_builtin(name: &str) -> bool {
    matches!(
        name,
        "Eq" | "Eq.refl"
            | "Eq.symm"
            | "Eq.trans"
            | "Eq.mp"
            | "Eq.mpr"
            | "Eq.ndrec"
            | "Eq.rec"
            | "rfl"
            | "And"
            | "And.intro"
            | "And.left"
            | "And.right"
            | "And.rec"
            | "Or"
            | "Or.inl"
            | "Or.inr"
            | "Or.rec"
            | "Not"
            | "True"
            | "True.intro"
            | "True.rec"
            | "False"
            | "False.rec"
            | "False.elim"
            | "Iff"
            | "Iff.intro"
            | "Iff.mp"
            | "Iff.mpr"
            | "Iff.refl"
            | "Exists"
            | "Exists.intro"
            | "Exists.rec"
            | "Subtype"
            | "Subtype.mk"
            | "Subtype.val"
            | "Nat"
            | "Nat.zero"
            | "Nat.succ"
            | "Nat.rec"
            | "Nat.add"
            | "Nat.sub"
            | "Nat.mul"
            | "Nat.div"
            | "Nat.mod"
            | "Nat.beq"
            | "Nat.ble"
            | "Nat.pow"
            | "Nat.gcd"
            | "Bool"
            | "Bool.true"
            | "Bool.false"
            | "Bool.rec"
            | "Unit"
            | "Unit.unit"
            | "PUnit"
            | "PUnit.unit"
            | "Empty"
            | "PEmpty"
            | "HEq"
            | "HEq.refl"
            | "HEq.symm"
            | "HEq.trans"
            | "id"
            | "Function.comp"
            | "propext"
            | "funext"
            | "Classical.choice"
            | "Classical.em"
            | "Classical.propDecidable"
            | "Quot"
            | "Quot.mk"
            | "Quot.lift"
            | "Quot.ind"
            | "Quot.sound"
            | "Fin"
            | "Fin.mk"
            | "BitVec"
            | "BitVec.ofNat"
            | "Decidable"
            | "Decidable.isTrue"
            | "Decidable.isFalse"
    )
}

fn sanitize_ident(s: &str) -> String {
    if s.is_empty() {
        return "_x".to_string();
    }
    let mut out = String::with_capacity(s.len());
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '.' || ch == '\'' {
            if i == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}

fn sanitize_uparam(s: &str, idx: usize) -> String {
    let clean: String = s
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if clean.is_empty() || clean.starts_with(|c: char| c.is_ascii_digit()) {
        format!("u{}", idx)
    } else {
        clean
    }
}

fn level_to_nat(g: &SpineGraph, mut lv: LevelId) -> Option<u32> {
    let mut n = 0u32;
    loop {
        match g.levels[lv as usize] {
            LevelNode::Zero => return Some(n),
            LevelNode::Succ(inner) => {
                n = n.saturating_add(1);
                lv = inner;
            }
            _ => return None,
        }
    }
}

fn emit_level(g: &SpineGraph, lv: LevelId, uparams: &[String], atom: bool) -> String {
    if let Some(n) = level_to_nat(g, lv) {
        return n.to_string();
    }
    match &g.levels[lv as usize] {
        LevelNode::Zero => "0".to_string(),
        LevelNode::Succ(a) => {
            let inner = emit_level(g, *a, uparams, true);
            let s = format!("{} + 1", inner);
            if atom {
                format!("({})", s)
            } else {
                s
            }
        }
        LevelNode::Max(a, b) => {
            let sa = emit_level(g, *a, uparams, true);
            let sb = emit_level(g, *b, uparams, true);
            let s = format!("max {} {}", sa, sb);
            if atom {
                format!("({})", s)
            } else {
                s
            }
        }
        LevelNode::IMax(a, b) => {
            let sa = emit_level(g, *a, uparams, true);
            let sb = emit_level(g, *b, uparams, true);
            let s = format!("imax {} {}", sa, sb);
            if atom {
                format!("({})", s)
            } else {
                s
            }
        }
        LevelNode::Param(i) => uparams
            .get(*i as usize)
            .cloned()
            .unwrap_or_else(|| format!("u{}", i)),
    }
}

struct EmitCtx<'a> {
    g: &'a SpineGraph,
    uparams: Vec<String>,
    binders: Vec<String>,
    next_type_idx: usize,
    next_hyp_idx: usize,
    next_cse_idx: usize,
}

impl<'a> EmitCtx<'a> {
    fn new(g: &'a SpineGraph, raw_uparams: &[String]) -> Self {
        let uparams = raw_uparams
            .iter()
            .enumerate()
            .map(|(i, s)| sanitize_uparam(s, i))
            .collect();
        Self {
            g,
            uparams,
            binders: Vec::new(),
            next_type_idx: 0,
            next_hyp_idx: 0,
            next_cse_idx: 0,
        }
    }

    fn fresh_binder(&mut self, dom: ExprId) -> String {
        if matches!(self.g.exprs[dom as usize], ExprNode::Sort(_)) {
            let names = ["a", "b", "c", "d", "e", "f"];
            loop {
                let idx = self.next_type_idx;
                self.next_type_idx += 1;
                let cand = if idx < names.len() {
                    names[idx].to_string()
                } else {
                    format!("α{}", idx)
                };
                if !self.binders.contains(&cand) {
                    return cand;
                }
            }
        } else {
            loop {
                let idx = self.next_hyp_idx;
                self.next_hyp_idx += 1;
                let cand = format!("h{}", idx);
                if !self.binders.contains(&cand) {
                    return cand;
                }
            }
        }
    }

    fn fresh_cse(&mut self) -> String {
        let idx = self.next_cse_idx;
        self.next_cse_idx += 1;
        format!("_s{}", idx)
    }

    fn emit_expr(&mut self, e: ExprId, prec: u8) -> Result<String, String> {
        match &self.g.exprs[e as usize] {
            ExprNode::BVar(k) => {
                let idx = *k as usize;
                if idx < self.binders.len() {
                    Ok(self.binders[self.binders.len() - 1 - idx].clone())
                } else {
                    Ok(format!("_bvar{}", k))
                }
            }
            ExprNode::Sort(lv) => {
                if let Some(n) = level_to_nat(self.g, *lv) {
                    match n {
                        0 => Ok("Prop".to_string()),
                        1 => Ok("Type".to_string()),
                        k => {
                            let s = format!("Type {}", k - 1);
                            if prec >= 2 {
                                Ok(format!("({})", s))
                            } else {
                                Ok(s)
                            }
                        }
                    }
                } else {
                    let lvs = emit_level(self.g, *lv, &self.uparams, true);
                    let s = format!("Sort {}", lvs);
                    if prec >= 2 {
                        Ok(format!("({})", s))
                    } else {
                        Ok(s)
                    }
                }
            }
            ExprNode::Const(d, us) => {
                let name = sanitize_ident(&self.g.decls[*d as usize].name);
                if us.is_empty() {
                    Ok(format!("@{}", name))
                } else {
                    let ustrs: Vec<String> = us
                        .iter()
                        .map(|&u| emit_level(self.g, u, &self.uparams, false))
                        .collect();
                    Ok(format!("@{}.{{{}}}", name, ustrs.join(", ")))
                }
            }
            ExprNode::App(f, a) => {
                let sf = self.emit_expr(*f, 1)?;
                let sa = self.emit_expr(*a, 2)?;
                let s = format!("{} {}", sf, sa);
                if prec > 1 {
                    Ok(format!("({})", s))
                } else {
                    Ok(s)
                }
            }
            ExprNode::Lam(dom, body) => {
                let sdom = self.emit_expr(*dom, 0)?;
                let bname = if !self.g.has_free_bvar(*body, 0) {
                    "_".to_string()
                } else {
                    self.fresh_binder(*dom)
                };
                self.binders.push(bname.clone());
                let sbody = self.emit_expr(*body, 0)?;
                self.binders.pop();
                let s = format!("fun ({} : {}) => {}", bname, sdom, sbody);
                if prec > 0 {
                    Ok(format!("({})", s))
                } else {
                    Ok(s)
                }
            }
            ExprNode::ForallE(dom, body) => {
                if !self.g.has_free_bvar(*body, 0) {
                    let sdom = self.emit_expr(*dom, 1)?;
                    self.binders.push("_".to_string());
                    let sbody = self.emit_expr(*body, 0)?;
                    self.binders.pop();
                    let s = format!("{} → {}", sdom, sbody);
                    if prec > 0 {
                        Ok(format!("({})", s))
                    } else {
                        Ok(s)
                    }
                } else {
                    let sdom = self.emit_expr(*dom, 0)?;
                    let bname = self.fresh_binder(*dom);
                    self.binders.push(bname.clone());
                    let sbody = self.emit_expr(*body, 0)?;
                    self.binders.pop();
                    let s = format!("∀ ({} : {}), {}", bname, sdom, sbody);
                    if prec > 0 {
                        Ok(format!("({})", s))
                    } else {
                        Ok(s)
                    }
                }
            }
            ExprNode::LetE(_ty, val, body) => {
                let sval = self.emit_expr(*val, 0)?;
                let vname = self.fresh_cse();
                self.binders.push(vname.clone());
                let sbody = self.emit_expr(*body, 0)?;
                self.binders.pop();
                let s = format!("let {} := {};\n  {}", vname, sval, sbody);
                if prec > 0 {
                    Ok(format!("({})", s))
                } else {
                    Ok(s)
                }
            }
            ExprNode::Proj(_ind, idx, st) => {
                let sst = self.emit_expr(*st, 2)?;
                Ok(format!("{}.{}", sst, idx + 1))
            }
            ExprNode::LitNat(limbs) => Ok(limbs_to_decimal(limbs)),
            ExprNode::LitStr(s) => {
                let escaped = s
                    .replace('\\', "\\\\")
                    .replace('"', "\\\"")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r")
                    .replace('\t', "\\t");
                Ok(format!("\"{}\"", escaped))
            }
            ExprNode::LitBitString { bit_len, .. } => Err(format!(
                "emit_lean: unsupported ExprNode::LitBitString (bit_len={})",
                bit_len
            )),
            ExprNode::LitDyadic { m_exp, .. } => Err(format!(
                "emit_lean: unsupported ExprNode::LitDyadic (m_exp={})",
                m_exp
            )),
        }
    }
}

fn topo_sort_decls(g: &SpineGraph) -> Vec<DeclId> {
    let mut visited = vec![false; g.decls.len()];
    let mut order = Vec::new();

    fn dfs(g: &SpineGraph, id: DeclId, visited: &mut [bool], order: &mut Vec<DeclId>) {
        let idx = id as usize;
        if idx >= g.decls.len() || !g.decls[idx].alive || visited[idx] {
            return;
        }
        visited[idx] = true;
        let d = &g.decls[idx];
        let mut refs = HashSet::new();
        collect_expr_decl_refs(g, d.ty, &mut refs);
        if let Some(v) = d.val {
            collect_expr_decl_refs(g, v, &mut refs);
        }
        if d.kind == DeclKind::Ctor {
            refs.insert(d.aux[0]);
        }
        let mut sorted_refs: Vec<DeclId> = refs.into_iter().collect();
        sorted_refs.sort_unstable();
        for r in sorted_refs {
            dfs(g, r, visited, order);
        }
        order.push(id);
    }

    for d in &g.decls {
        if d.alive {
            dfs(g, d.id, &mut visited, &mut order);
        }
    }
    order
}

/// Emit a minimal, self-contained, deterministic Lean 4.37 `.lean` file.
pub fn emit_lean(g: &SpineGraph) -> Result<String, String> {
    let mut out = String::new();
    out.push_str("/- Auto-generated by sbir-spine (sbir-to-lean) -/\n");
    out.push_str("set_option autoImplicit false\n\n");

    let order = topo_sort_decls(g);
    let mut emitted_ctors: HashSet<DeclId> = HashSet::new();

    for did in order {
        let d = &g.decls[did as usize];
        if !d.alive || d.kind == DeclKind::Quot || d.kind == DeclKind::Rec || is_lean_builtin(&d.name) {
            continue;
        }
        if d.kind == DeclKind::Ctor && emitted_ctors.contains(&did) {
            continue;
        }

        let name = sanitize_ident(&d.name);
        let mut ctx = EmitCtx::new(g, &d.level_params);
        let uparam_suffix = if ctx.uparams.is_empty() {
            String::new()
        } else {
            format!(".{{{}}}", ctx.uparams.join(", "))
        };

        match d.kind {
            DeclKind::Axiom => {
                let ty_str = ctx.emit_expr(d.ty, 0)?;
                let _ = writeln!(out, "axiom {}{} : {}\n", name, uparam_suffix, ty_str);
            }
            DeclKind::Opaque => {
                let ty_str = ctx.emit_expr(d.ty, 0)?;
                if let Some(v) = d.val {
                    let val_str = ctx.emit_expr(v, 0)?;
                    let _ = writeln!(out, "opaque {}{} : {} :=\n  {}\n", name, uparam_suffix, ty_str, val_str);
                } else {
                    let _ = writeln!(out, "opaque {}{} : {}\n", name, uparam_suffix, ty_str);
                }
            }
            DeclKind::Def => {
                let ty_str = ctx.emit_expr(d.ty, 0)?;
                if let Some(v) = d.val {
                    let val_str = ctx.emit_expr(v, 0)?;
                    let _ = writeln!(out, "def {}{} : {} :=\n  {}\n", name, uparam_suffix, ty_str, val_str);
                } else {
                    let _ = writeln!(out, "axiom {}{} : {}\n", name, uparam_suffix, ty_str);
                }
            }
            DeclKind::Thm => {
                let ty_str = ctx.emit_expr(d.ty, 0)?;
                if let Some(v) = d.val {
                    let val_str = ctx.emit_expr(v, 0)?;
                    let _ = writeln!(
                        out,
                        "theorem {}{} : {} :=\n  {}\n",
                        name, uparam_suffix, ty_str, val_str
                    );
                } else {
                    let _ = writeln!(out, "axiom {}{} : {}\n", name, uparam_suffix, ty_str);
                }
            }
            DeclKind::Inductive => {
                let num_params = d.aux[0] as usize;
                let mut param_binders = Vec::new();
                let mut cur_ty = d.ty;
                for _ in 0..num_params {
                    if let ExprNode::ForallE(dom, body) = g.exprs[cur_ty as usize] {
                        let sdom = ctx.emit_expr(dom, 0)?;
                        let bname = ctx.fresh_binder(dom);
                        ctx.binders.push(bname.clone());
                        param_binders.push(format!("({} : {})", bname, sdom));
                        cur_ty = body;
                    }
                }
                let rest_ty = ctx.emit_expr(cur_ty, 0)?;
                let params_str = if param_binders.is_empty() {
                    String::new()
                } else {
                    format!(" {}", param_binders.join(" "))
                };
                let _ = writeln!(
                    out,
                    "inductive {}{}{} : {} where",
                    name, uparam_suffix, params_str, rest_ty
                );

                for &cid in &d.spec {
                    emitted_ctors.insert(cid);
                    let cd = &g.decls[cid as usize];
                    if !cd.alive {
                        continue;
                    }
                    let short_cname = cd
                        .name
                        .rsplit('.')
                        .next()
                        .unwrap_or(&cd.name);
                    let mut cctx = EmitCtx::new(g, &cd.level_params);
                    let mut c_ty = cd.ty;
                    for p in &param_binders {
                        let pname = p
                            .trim_start_matches('(')
                            .split_whitespace()
                            .next()
                            .unwrap_or("_")
                            .to_string();
                        if let ExprNode::ForallE(_, body) = g.exprs[c_ty as usize] {
                            cctx.binders.push(pname);
                            c_ty = body;
                        }
                    }
                    let c_ty_str = cctx.emit_expr(c_ty, 0)?;
                    let _ = writeln!(out, "  | {} : {}", sanitize_ident(short_cname), c_ty_str);
                }
                out.push('\n');
            }
            DeclKind::Ctor => {
                // Standalone ctor if parent inductive wasn't emitted
                let ty_str = ctx.emit_expr(d.ty, 0)?;
                let _ = writeln!(out, "axiom {}{} : {}\n", name, uparam_suffix, ty_str);
            }
            DeclKind::Rec | DeclKind::Quot => {}
        }
    }

    Ok(out)
}
