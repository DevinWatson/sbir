mod compact_big;
mod emit_lean;
mod hybrid_lean;
mod ir;
mod passes;
mod refactor_plan;

use std::env;
use std::fs;
use std::path::Path;
use std::process;

use emit_lean::emit_lean;
use ir::SpineGraph;
use passes::{resolve_roots, run_all_passes, CollapseReport, InlineSchedule};
use refactor_plan::{analyze_refactor_plan, plan_to_json};

fn print_usage() {
    eprintln!(
        "Usage:\n  sbir-spine collapse <input.ndjson|input.sbir> [--roots r1,r2] [--out-sbir out.sbir] [--out-lean out.lean] [--out-plan plan.json] [--report rep.json] [--schedule-json sched.json]\n  sbir-spine collapse-big <input.ndjson|-> [--roots r1,r2] [--challenge challenge.ndjson] [--inline-rounds N] [--out-ndjson out.ndjson|-] [--report rep.json] [--out-plan plan.json]\n  sbir-spine rh-audit <repo_dir> [--entry <Main.lean>] [--spine-report <rh_spine_report.json>] [--out-json <out.json>]\n  sbir-spine hybrid-shrink <in.lean> <in.ndjson> [--roots r1,r2] [--out-lean out.lean] [--report rep.json]"
    );
}

fn report_to_json(rep: &CollapseReport, sbir_status: Option<&str>) -> String {
    let sbir_field = match sbir_status {
        Some(s) => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
        None => "null".to_string(),
    };
    format!(
        "{{\n  \"initial_decls\": {},\n  \"initial_exprs\": {},\n  \"pass1_dead_decls\": {},\n  \"pass2_stripped_uparams\": {},\n  \"pass2_merged_thms\": {},\n  \"pass3_rewrites\": {},\n  \"pass4_inlined_thms\": {},\n  \"pass5_cse_bindings\": {},\n  \"final_decls\": {},\n  \"final_exprs\": {},\n  \"final_levels\": {},\n  \"final_proof_nodes\": {},\n  \"out_sbir_status\": {}\n}}\n",
        rep.initial_decls,
        rep.initial_exprs,
        rep.pass1_dead_decls,
        rep.pass2_stripped_uparams,
        rep.pass2_merged_thms,
        rep.pass3_rewrites,
        rep.pass4_inlined_thms,
        rep.pass5_cse_bindings,
        rep.final_decls,
        rep.final_exprs,
        rep.final_levels,
        rep.final_proof_nodes,
        sbir_field
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "collapse-big" {
        let code = compact_big::run_collapse_big_cli(&args[2..]);
        process::exit(code);
    }
    if args.len() >= 2 && args[1] == "rh-audit" {
        let code = hybrid_lean::run_rh_audit_cli(&args[2..]);
        process::exit(code);
    }
    if args.len() >= 2 && args[1] == "hybrid-shrink" {
        let code = hybrid_lean::run_hybrid_shrink_cli(&args[2..]);
        process::exit(code);
    }
    if args.len() < 3 || args[1] != "collapse" {
        print_usage();
        process::exit(2);
    }

    let input_path = &args[2];
    let mut root_names: Vec<String> = Vec::new();
    let mut out_sbir: Option<String> = None;
    let mut out_lean: Option<String> = None;
    let mut out_plan: Option<String> = None;
    let mut out_report: Option<String> = None;
    let mut schedule_path: Option<String> = None;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--roots" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --roots");
                    process::exit(2);
                }
                for r in args[i].split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    root_names.push(r.to_string());
                }
            }
            "--out-sbir" => {
                i += 1;
                out_sbir = args.get(i).cloned();
            }
            "--out-lean" => {
                i += 1;
                out_lean = args.get(i).cloned();
            }
            "--out-plan" => {
                i += 1;
                out_plan = args.get(i).cloned();
            }
            "--report" => {
                i += 1;
                out_report = args.get(i).cloned();
            }
            "--schedule-json" => {
                i += 1;
                schedule_path = args.get(i).cloned();
            }
            other => {
                eprintln!("unknown flag: {}", other);
                print_usage();
                process::exit(2);
            }
        }
        i += 1;
    }

    let is_sbir = Path::new(input_path)
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.eq_ignore_ascii_case("sbir"))
        .unwrap_or(false);

    let mut graph = if is_sbir {
        let bytes = fs::read(input_path).unwrap_or_else(|e| {
            eprintln!("failed to read {}: {}", input_path, e);
            process::exit(1);
        });
        SpineGraph::from_sbir(&bytes).unwrap_or_else(|e| {
            eprintln!("failed to parse SBIR {}: {}", input_path, e);
            process::exit(1);
        })
    } else {
        let text = fs::read_to_string(input_path).unwrap_or_else(|e| {
            eprintln!("failed to read {}: {}", input_path, e);
            process::exit(1);
        });
        SpineGraph::from_ndjson(&text).unwrap_or_else(|e| {
            eprintln!("failed to parse NDJSON {}: {}", input_path, e);
            process::exit(1);
        })
    };

    let roots = resolve_roots(&graph, &root_names).unwrap_or_else(|e| {
        eprintln!("root resolution error: {}", e);
        process::exit(1);
    });

    let schedule = schedule_path.as_ref().map(|p| {
        let s = fs::read_to_string(p).unwrap_or_else(|e| {
            eprintln!("failed to read schedule {}: {}", p, e);
            process::exit(1);
        });
        InlineSchedule::from_json_str(&s).unwrap_or_else(|e| {
            eprintln!("failed to parse schedule {}: {}", p, e);
            process::exit(1);
        })
    });

    if let Some(plan_path) = &out_plan {
        let plan = analyze_refactor_plan(&graph, &roots);
        let json = plan_to_json(&plan);
        fs::write(plan_path, json).unwrap_or_else(|e| {
            eprintln!("failed to write plan {}: {}", plan_path, e);
            process::exit(1);
        });
    }

    let rep = run_all_passes(&mut graph, &roots, schedule.as_ref());

    if let Some(lean_path) = &out_lean {
        let lean_src = emit_lean(&graph).unwrap_or_else(|e| {
            eprintln!("emit_lean error: {}", e);
            process::exit(1);
        });
        fs::write(lean_path, lean_src).unwrap_or_else(|e| {
            eprintln!("failed to write Lean file {}: {}", lean_path, e);
            process::exit(1);
        });
    }

    let mut sbir_status: Option<String> = None;
    if let Some(sbir_path) = &out_sbir {
        match graph.to_sbir() {
            Ok(bytes) => {
                fs::write(sbir_path, &bytes).unwrap_or_else(|e| {
                    eprintln!("failed to write SBIR {}: {}", sbir_path, e);
                    process::exit(1);
                });
                sbir_status = Some(format!("ok ({} bytes)", bytes.len()));
            }
            Err(e) => {
                eprintln!("note: skipped --out-sbir ({})", e);
                sbir_status = Some(format!("skipped: {}", e));
            }
        }
    }

    let rep_json = report_to_json(&rep, sbir_status.as_deref());
    if let Some(rep_path) = &out_report {
        fs::write(rep_path, &rep_json).unwrap_or_else(|e| {
            eprintln!("failed to write report {}: {}", rep_path, e);
            process::exit(1);
        });
    } else {
        print!("{}", rep_json);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir::{Decl, DeclKind, ExprNode};
    use passes::{
        pass1_tree_shake, pass2_canonical_dedup, pass3_normalize, pass4_inline,
        pass5_cse_and_hashcons,
    };
    use sbir_format::{SbirBuilder, SbirView};
    use std::collections::HashSet;

    fn mk_prop(g: &mut SpineGraph) -> u32 {
        let z = g.level_zero();
        g.intern_expr(ExprNode::Sort(z))
    }

    fn add_ax(g: &mut SpineGraph, name: &str, ty: u32) -> u32 {
        g.add_decl(Decl {
            id: 0,
            name: name.to_string(),
            kind: DeclKind::Axiom,
            flags: 0,
            level_params: Vec::new(),
            ty,
            val: None,
            spec: Vec::new(),
            aux: [0, 0, 0],
            alive: true,
        })
    }

    fn add_thm(g: &mut SpineGraph, name: &str, uparams: Vec<&str>, ty: u32, val: u32) -> u32 {
        g.add_decl(Decl {
            id: 0,
            name: name.to_string(),
            kind: DeclKind::Thm,
            flags: 0,
            level_params: uparams.into_iter().map(|s| s.to_string()).collect(),
            ty,
            val: Some(val),
            spec: Vec::new(),
            aux: [0, 0, 0],
            alive: true,
        })
    }

    #[test]
    fn test_pass1_tree_shake() {
        let mut g = SpineGraph::new();
        let prop = mk_prop(&mut g);
        let p = add_ax(&mut g, "P", prop);
        let q = add_ax(&mut g, "Q", prop);
        let p_const = g.intern_expr(ExprNode::Const(p, vec![]));
        let q_const = g.intern_expr(ExprNode::Const(q, vec![]));
        let hp = add_ax(&mut g, "hp", p_const);
        let hq = add_ax(&mut g, "hq", q_const);
        let hp_c = g.intern_expr(ExprNode::Const(hp, vec![]));
        let hq_c = g.intern_expr(ExprNode::Const(hq, vec![]));
        let root = add_thm(&mut g, "main_thm", vec![], p_const, hp_c);
        let _dead = add_thm(&mut g, "dead_thm", vec![], q_const, hq_c);

        let killed = pass1_tree_shake(&mut g, &[root]);
        assert_eq!(killed, 3); // Q, hq, dead_thm
        assert!(g.decls[root as usize].alive);
        assert!(g.decls[p as usize].alive);
        assert!(!g.decls[_dead as usize].alive);
    }

    #[test]
    fn test_pass2_dead_uparam_and_hyp_perm_dedup() {
        let mut g = SpineGraph::new();
        let prop = mk_prop(&mut g);
        let p = add_ax(&mut g, "P", prop);
        let q = add_ax(&mut g, "Q", prop);
        let r = add_ax(&mut g, "R", prop);
        let pc = g.intern_expr(ExprNode::Const(p, vec![]));
        let qc = g.intern_expr(ExprNode::Const(q, vec![]));
        let rc = g.intern_expr(ExprNode::Const(r, vec![]));

        // thm1 : P -> Q -> R (smaller proof: ax_r)
        let ax_r = add_ax(&mut g, "ax_r", rc);
        let ax_r_c = g.intern_expr(ExprNode::Const(ax_r, vec![]));
        let ty1_inner = g.intern_expr(ExprNode::ForallE(qc, rc));
        let ty1 = g.intern_expr(ExprNode::ForallE(pc, ty1_inner));
        let lam1_inner = g.intern_expr(ExprNode::Lam(qc, ax_r_c));
        let lam1 = g.intern_expr(ExprNode::Lam(pc, lam1_inner));
        let t1 = add_thm(&mut g, "thm1", vec!["u_unused"], ty1, lam1);

        // thm2 : Q -> P -> R (larger proof: id _ ax_r)
        let id_ax = add_ax(&mut g, "id", prop);
        let id_c = g.intern_expr(ExprNode::Const(id_ax, vec![]));
        let app1 = g.intern_expr(ExprNode::App(id_c, rc));
        let app2 = g.intern_expr(ExprNode::App(app1, ax_r_c));
        let ty2_inner = g.intern_expr(ExprNode::ForallE(pc, rc));
        let ty2 = g.intern_expr(ExprNode::ForallE(qc, ty2_inner));
        let lam2_inner = g.intern_expr(ExprNode::Lam(pc, app2));
        let lam2 = g.intern_expr(ExprNode::Lam(qc, lam2_inner));
        let t2 = add_thm(&mut g, "thm2", vec![], ty2, lam2);

        // caller uses thm2
        let t2_c = g.intern_expr(ExprNode::Const(t2, vec![]));
        let root = add_thm(&mut g, "root", vec![], ty2, t2_c);

        let roots: HashSet<u32> = [root].into_iter().collect();
        let (stripped, merged) = pass2_canonical_dedup(&mut g, &roots);
        assert_eq!(stripped, 1);
        assert_eq!(merged, 2); // thm2 (non-root) + root (body redirected to thm1)
        assert!(g.decls[t1 as usize].alive);
        assert!(!g.decls[t2 as usize].alive);
        assert!(g.decls[root as usize].alive);
        assert!(g.decls[t1 as usize].level_params.is_empty());
        // root now calls thm1 via lambda perm adapter
        assert_ne!(g.decls[root as usize].val.unwrap(), t2_c);
    }

    #[test]
    fn test_pass3_normalize_no_eta() {
        let mut g = SpineGraph::new();
        let prop = mk_prop(&mut g);
        let p = add_ax(&mut g, "P", prop);
        let pc = g.intern_expr(ExprNode::Const(p, vec![]));
        let hp = add_ax(&mut g, "hp", pc);
        let hpc = g.intern_expr(ExprNode::Const(hp, vec![]));

        // Build Eq.symm (Eq.symm hp) and id _ hp and (\x. x) hp and let x := hp in x
        let eq_symm = add_ax(&mut g, "Eq.symm", prop);
        let eq_symm_c = g.intern_expr(ExprNode::Const(eq_symm, vec![]));
        let s1 = g.intern_expr(ExprNode::App(eq_symm_c, prop));
        let s1 = g.intern_expr(ExprNode::App(s1, pc));
        let s1 = g.intern_expr(ExprNode::App(s1, pc));
        let inner_symm = g.intern_expr(ExprNode::App(s1, hpc));
        let outer_symm = g.intern_expr(ExprNode::App(s1, inner_symm));

        let b0 = g.intern_expr(ExprNode::BVar(0));
        let lam_id = g.intern_expr(ExprNode::Lam(pc, b0));
        let beta_term = g.intern_expr(ExprNode::App(lam_id, outer_symm));
        let let_term = g.intern_expr(ExprNode::LetE(pc, beta_term, b0));

        let thm = add_thm(&mut g, "norm_thm", vec![], pc, let_term);

        // Also test NO unsound eta: (fun x => f x) stays Lam!
        let f_ax = add_ax(&mut g, "f", prop);
        let fc = g.intern_expr(ExprNode::Const(f_ax, vec![]));
        let fx = g.intern_expr(ExprNode::App(fc, b0));
        let eta_lam = g.intern_expr(ExprNode::Lam(pc, fx));
        let eta_thm = add_thm(&mut g, "eta_stay", vec![], prop, eta_lam);

        let rewrites = pass3_normalize(&mut g);
        assert!(rewrites >= 3);
        assert_eq!(g.decls[thm as usize].val, Some(hpc));
        assert_eq!(g.decls[eta_thm as usize].val, Some(eta_lam));
    }

    #[test]
    fn test_pass4_inline_and_pass5_cse() {
        let mut g = SpineGraph::new();
        let prop = mk_prop(&mut g);
        let p = add_ax(&mut g, "P", prop);
        let pc = g.intern_expr(ExprNode::Const(p, vec![]));
        let hp = add_ax(&mut g, "hp", pc);
        let hpc = g.intern_expr(ExprNode::Const(hp, vec![]));

        // helper theorem used once -> inlined
        let helper = add_thm(&mut g, "helper", vec![], pc, hpc);
        let helper_c = g.intern_expr(ExprNode::Const(helper, vec![]));

        // Big repeated subterm: f (f (f (f hp)))
        let p_to_p = g.intern_expr(ExprNode::ForallE(pc, pc));
        let f_ax = add_ax(&mut g, "f", p_to_p);
        let fc = g.intern_expr(ExprNode::Const(f_ax, vec![]));
        let a1 = g.intern_expr(ExprNode::App(fc, helper_c));
        let a2 = g.intern_expr(ExprNode::App(fc, a1));
        let a3 = g.intern_expr(ExprNode::App(fc, a2));
        let a4 = g.intern_expr(ExprNode::App(fc, a3));

        // pair_op a4 a4
        let p2p2p = g.intern_expr(ExprNode::ForallE(pc, p_to_p));
        let pair_ax = add_ax(&mut g, "pair_op", p2p2p);
        let pair_c = g.intern_expr(ExprNode::Const(pair_ax, vec![]));
        let p1 = g.intern_expr(ExprNode::App(pair_c, a4));
        let p2 = g.intern_expr(ExprNode::App(p1, a4));

        let root = add_thm(&mut g, "root", vec![], pc, p2);
        let roots: HashSet<u32> = [root].into_iter().collect();

        let (inlined, _) = pass4_inline(&mut g, &roots, &[root], None);
        assert_eq!(inlined, 1);
        assert!(!g.decls[helper as usize].alive);

        let cse = pass5_cse_and_hashcons(&mut g);
        assert!(cse >= 1);
        assert!(matches!(g.exprs[g.decls[root as usize].val.unwrap() as usize], ExprNode::LetE(_, _, _)));

        let lean_code = emit_lean(&g).unwrap();
        assert!(lean_code.contains("theorem root"));
        assert!(lean_code.contains("let _s0 :="));
    }

    #[test]
    fn test_sbir_roundtrip_and_ndjson_ingest() {
        let mut b = SbirBuilder::new();
        let z = b.add_level_zero();
        let prop = b.add_sort(z);
        let p_dep = b.add_dep(sbir_format::DEP_AXIOM, 0, 0, prop, sbir_format::NONE, &[], 0, 0, 0);
        let p_node = b.add_const(p_dep, &[]);
        let hp_dep = b.add_dep(sbir_format::DEP_AXIOM, 0, 0, p_node, sbir_format::NONE, &[], 0, 0, 0);
        let hp_node = b.add_const(hp_dep, &[]);
        let _dead_thm = b.add_dep(sbir_format::DEP_THM, 0, 0, p_node, hp_node, &[], 0, 0, 0);
        let root_thm = b.add_dep(sbir_format::DEP_THM, 0, 0, p_node, hp_node, &[], 0, 0, 0);
        let bytes = b.build();

        let mut g = SpineGraph::from_sbir(&bytes).unwrap();
        let root_name = format!("decl_{}", root_thm);
        let roots = resolve_roots(&g, &[root_name]).unwrap();
        let rep = run_all_passes(&mut g, &roots, None);
        assert_eq!(rep.pass1_dead_decls, 1);

        let out_bytes = g.to_sbir().unwrap();
        let view = SbirView::parse(&out_bytes).unwrap();
        assert_eq!(view.dep_count(), 3); // P, hp, root_thm

        // Test NDJSON ingest + refactor plan
        let ndjson = r#"{"meta":{"exporter":"lean4export","version":"3.1.0"}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"hp"}}
{"in":3,"str":{"pre":0,"str":"t1"}}
{"in":4,"str":{"pre":0,"str":"t2"}}
{"ie":1,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":1}}
{"ie":2,"const":{"name":1,"us":[]}}
{"axiom":{"name":2,"levelParams":[],"type":2}}
{"ie":3,"const":{"name":2,"us":[]}}
{"thm":{"name":3,"levelParams":[],"type":2,"value":3}}
{"thm":{"name":4,"levelParams":[],"type":2,"value":3}}"#;
        let ng = SpineGraph::from_ndjson(ndjson).unwrap();
        let nroots = resolve_roots(&ng, &["t1".to_string(), "t2".to_string()]).unwrap();
        let plan = analyze_refactor_plan(&ng, &nroots);
        assert_eq!(plan.semantic_dup_groups.len(), 1);
        let pjson = plan_to_json(&plan);
        assert!(pjson.contains("semantic_duplicate_groups"));
    }

    #[test]
    fn test_passes_regression_fixes() {
        // 1. pass2_canonical_dedup chooses lowest decl.id (canon.id < dup.id) and instantiates
        //    universe params in dup_orig_doms when building permutation adapters.
        let mut g = SpineGraph::new();
        let u0 = g.level_param(0);
        let u1 = g.level_succ(u0);
        let sort_u = g.intern_expr(ExprNode::Sort(u1));
        let p_ax = g.add_decl(Decl {
            id: 0,
            name: "P".to_string(),
            kind: DeclKind::Axiom,
            flags: 0,
            level_params: vec!["u".to_string()],
            ty: sort_u,
            val: None,
            spec: Vec::new(),
            aux: [0, 0, 0],
            alive: true,
        });
        let z = g.level_zero();
        let one = g.level_succ(z);
        let p_u = g.intern_expr(ExprNode::Const(p_ax, vec![u0]));
        let p_conc = g.intern_expr(ExprNode::Const(p_ax, vec![one]));
        let prop = g.intern_expr(ExprNode::Sort(z));

        // t1 (lower id, larger proof): ∀ (x : P.{u}) (y : P.{u}), P.{u}
        let b0 = g.intern_expr(ExprNode::BVar(0));
        let b1 = g.intern_expr(ExprNode::BVar(1));
        let p_u_to_p_u = g.intern_expr(ExprNode::ForallE(p_u, p_u));
        let f_ax = add_ax(&mut g, "f_id", p_u_to_p_u);
        let f_c = g.intern_expr(ExprNode::Const(f_ax, vec![]));
        let f_b1 = g.intern_expr(ExprNode::App(f_c, b1));
        let t1_ty = g.intern_expr(ExprNode::ForallE(p_u, p_u_to_p_u));
        let lam_f_b1 = g.intern_expr(ExprNode::Lam(p_u, f_b1));
        let t1_val = g.intern_expr(ExprNode::Lam(p_u, lam_f_b1));
        let t1 = add_thm(&mut g, "t1", vec!["u"], t1_ty, t1_val);

        // t2 (higher id, smaller proof): ∀ (y : P.{u}) (x : P.{u}), P.{u}
        let lam_b0 = g.intern_expr(ExprNode::Lam(p_u, b0));
        let t2_val = g.intern_expr(ExprNode::Lam(p_u, lam_b0));
        let t2 = add_thm(&mut g, "t2", vec!["u"], t1_ty, t2_val);

        // caller uses t2.{1}
        let t2_call = g.intern_expr(ExprNode::Const(t2, vec![one]));
        let p_conc_to_p_conc = g.intern_expr(ExprNode::ForallE(p_conc, p_conc));
        let caller_ty = g.intern_expr(ExprNode::ForallE(p_conc, p_conc_to_p_conc));
        let caller = add_thm(&mut g, "caller", vec![], caller_ty, t2_call);

        let roots: HashSet<u32> = [caller].into_iter().collect();
        let (_, merged) = pass2_canonical_dedup(&mut g, &roots);
        assert_eq!(merged, 1);
        // Lowest decl.id (t1) must survive; t2 must be merged.
        assert!(g.decls[t1 as usize].alive);
        assert!(!g.decls[t2 as usize].alive);

        // 2. pass4_inline must NOT kill a theorem referenced in a surviving decl's ty.
        let mut g4 = SpineGraph::new();
        let p4 = add_ax(&mut g4, "P4", prop);
        let p4c = g4.intern_expr(ExprNode::Const(p4, vec![]));
        let h4 = add_ax(&mut g4, "h4", p4c);
        let h4c = g4.intern_expr(ExprNode::Const(h4, vec![]));
        let ty_thm = add_thm(&mut g4, "ty_thm", vec![], p4c, h4c);
        let ty_thm_c = g4.intern_expr(ExprNode::Const(ty_thm, vec![]));
        let wrapper_ty = g4.intern_expr(ExprNode::ForallE(ty_thm_c, p4c));
        let root4_val = g4.intern_expr(ExprNode::Lam(ty_thm_c, h4c));
        let root4 = add_thm(&mut g4, "root4", vec![], wrapper_ty, root4_val);
        let roots4: HashSet<u32> = [root4].into_iter().collect();
        let (inlined4, _) = pass4_inline(&mut g4, &roots4, &[root4], None);
        assert_eq!(inlined4, 0);
        assert!(g4.decls[ty_thm as usize].alive, "theorem referenced in d.ty must stay alive");

        // 3. pass5_cse_and_hashcons must NOT fabricate Sort(0) when infer_approx_type is None.
        let mut g5 = SpineGraph::new();
        let op = add_ax(&mut g5, "op", prop); // non-ForallE type
        let opc = g5.intern_expr(ExprNode::Const(op, vec![]));
        let x5 = add_ax(&mut g5, "x5", prop);
        let x5c = g5.intern_expr(ExprNode::Const(x5, vec![]));
        let sub1 = g5.intern_expr(ExprNode::App(opc, x5c));
        let sub2 = g5.intern_expr(ExprNode::App(opc, sub1));
        let sub3 = g5.intern_expr(ExprNode::App(opc, sub2));
        let big = g5.intern_expr(ExprNode::App(sub3, sub3));
        let root5 = add_thm(&mut g5, "root5", vec![], prop, big);
        let cse5 = pass5_cse_and_hashcons(&mut g5);
        assert_eq!(cse5, 0, "must skip CSE hoisting when exact type cannot be inferred");
        assert!(!matches!(g5.exprs[g5.decls[root5 as usize].val.unwrap() as usize], ExprNode::LetE(_, _, _)));

        // 4. pass3_normalize skips Inductive/Ctor d.ty.
        let mut g3 = SpineGraph::new();
        let z3 = g3.level_zero();
        let prop3 = g3.intern_expr(ExprNode::Sort(z3));
        let b0_3 = g3.intern_expr(ExprNode::BVar(0));
        let lam3 = g3.intern_expr(ExprNode::Lam(prop3, b0_3));
        let redex_ty = g3.intern_expr(ExprNode::App(lam3, prop3));
        let ind3 = g3.add_decl(Decl {
            id: 0,
            name: "Ind3".to_string(),
            kind: DeclKind::Inductive,
            flags: 0,
            level_params: vec![],
            ty: redex_ty,
            val: None,
            spec: vec![],
            aux: [0, 0, 0],
            alive: true,
        });
        let rw3 = pass3_normalize(&mut g3);
        assert_eq!(rw3, 0);
        assert_eq!(g3.decls[ind3 as usize].ty, redex_ty);
    }

    #[test]
    fn test_emit_lean_regression_fixes() {
        // 1. LitBitString and LitDyadic return explicit Err(...)
        let mut g_err = SpineGraph::new();
        let prop = mk_prop(&mut g_err);
        let bs = g_err.intern_expr(ExprNode::LitBitString { bit_len: 8, words: vec![42] });
        add_thm(&mut g_err, "bad_bs", vec![], prop, bs);
        assert!(emit_lean(&g_err).is_err());

        let mut g_dy = SpineGraph::new();
        let prop_dy = mk_prop(&mut g_dy);
        let dy = g_dy.intern_expr(ExprNode::LitDyadic { m_sign: 0, m_words: vec![1], m_exp: 2, err_words: vec![], err_exp: 0 });
        add_thm(&mut g_dy, "bad_dy", vec![], prop_dy, dy);
        assert!(emit_lean(&g_dy).is_err());

        // 2. prec >= 2 parenthesization of Type 1 / Sort u, Opaque emitted as opaque,
        //    and ctor binder fresh naming avoids capture.
        let mut g = SpineGraph::new();
        let z = g.level_zero();
        let l1 = g.level_succ(z);
        let l2 = g.level_succ(l1);
        let prop = g.intern_expr(ExprNode::Sort(z));
        let type1 = g.intern_expr(ExprNode::Sort(l2));
        let f_ty = g.intern_expr(ExprNode::ForallE(type1, prop));
        let f = add_ax(&mut g, "F", f_ty);
        let fc = g.intern_expr(ExprNode::Const(f, vec![]));
        let app_type1 = g.intern_expr(ExprNode::App(fc, type1));
        g.add_decl(Decl {
            id: 0,
            name: "my_opaque".to_string(),
            kind: DeclKind::Opaque,
            flags: 0,
            level_params: vec![],
            ty: app_type1,
            val: None,
            spec: vec![],
            aux: [0, 0, 0],
            alive: true,
        });

        // Inductive with non-Sort param (named h0) and ctor with non-Sort binder (must be h1, not h0)
        let type0 = g.intern_expr(ExprNode::Sort(l1));
        let nat_ax = add_ax(&mut g, "MyNat", type0);
        let nat_c = g.intern_expr(ExprNode::Const(nat_ax, vec![]));
        let ind_ty = g.intern_expr(ExprNode::ForallE(nat_c, prop));
        let ind_id = g.add_decl(Decl {
            id: 0,
            name: "MyInd".to_string(),
            kind: DeclKind::Inductive,
            flags: 0,
            level_params: vec![],
            ty: ind_ty,
            val: None,
            spec: vec![],
            aux: [1, 0, 1],
            alive: true,
        });
        let ind_c = g.intern_expr(ExprNode::Const(ind_id, vec![]));
        let b0_ind = g.intern_expr(ExprNode::BVar(0));
        let ind_app = g.intern_expr(ExprNode::App(ind_c, b0_ind));
        let ctor_inner = g.intern_expr(ExprNode::ForallE(nat_c, ind_app));
        let ctor_ty = g.intern_expr(ExprNode::ForallE(nat_c, ctor_inner));
        let ctor_id = g.add_decl(Decl {
            id: 0,
            name: "MyInd.mk".to_string(),
            kind: DeclKind::Ctor,
            flags: 0,
            level_params: vec![],
            ty: ctor_ty,
            val: None,
            spec: vec![],
            aux: [ind_id, 0, 1],
            alive: true,
        });
        g.decls[ind_id as usize].spec.push(ctor_id);

        let lean = emit_lean(&g).unwrap();
        assert!(lean.contains("opaque my_opaque : @F (Type 1)"), "got:\n{}", lean);
        assert!(!lean.contains("axiom my_opaque"));
        assert!(lean.contains("∀ (h1 : @MyNat)"), "ctor binder must avoid capture with h0, got:\n{}", lean);
    }
}
