#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use sbir_cas::bench::run_benchmark;
use sbir_cas::cas::{compute_action_key, CasStore};
use sbir_cas::json::parse_json;
use sbir_cas::planner::{plan_build, BuildGraph, BuildState, ModuleNode, PlanDecision};
use sbir_cas::sbih::hash_lean_source;

fn temp_dir(label: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("sbir_cas_test_{}_{}_{}", label, std::process::id(), nanos));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn proof_body_edit_preserves_sbih_hash() {
    let src_v1 = r#"
import Init.Data.Nat.Basic

namespace Demo

@[simp]
theorem add_zero_thm (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- comment with := and theorem inside
    simp [Nat.add_succ, ih]

lemma direct_proof (n : Nat) : n = n :=
  rfl

theorem pattern_proof : ∀ n : Nat, n = n
  | 0 => rfl
  | n + 1 => rfl

end Demo
"#;

    let src_v2 = r#"
import Init.Data.Nat.Basic

namespace Demo

@[simp]
theorem add_zero_thm (n : Nat) : n + 0 = n := by
  /- nested /- comment with theorem foo : True := trivial -/ -/
  exact Nat.add_zero n

lemma direct_proof (n : Nat) : n = n := by
  omega

theorem pattern_proof : ∀ n : Nat, n = n := by
  intro n
  rfl

end Demo
"#;

    let r1 = hash_lean_source(src_v1);
    let r2 = hash_lean_source(src_v2);

    assert_ne!(r1.full_hash, r2.full_hash, "full_hash must change on proof edit");
    assert_eq!(r1.sbih_hash, r2.sbih_hash, "sbih_hash must be bit-identical on proof-only edit");
    assert_eq!(r1.stripped_theorems, 3);
    assert_eq!(r2.stripped_theorems, 3);
}

#[test]
fn theorem_type_edit_invalidates_sbih_hash() {
    let src_v1 = "theorem t1 (n : Nat) : n + 0 = n := by rfl\n";
    let src_v2 = "theorem t1 (n : Nat) : 0 + n = n := by simp\n";
    let src_v3 = "theorem t1 (n m : Nat) : n + 0 = n := by rfl\n";

    let r1 = hash_lean_source(src_v1);
    let r2 = hash_lean_source(src_v2);
    let r3 = hash_lean_source(src_v3);

    assert_ne!(r1.sbih_hash, r2.sbih_hash);
    assert_ne!(r1.sbih_hash, r3.sbih_hash);
}

#[test]
fn def_simp_and_instance_edits_invalidate_sbih_hash() {
    let base = r#"
@[simp]
theorem helper (n : Nat) : n + 0 = n := by rfl

def compute (x : Nat) : Nat := x + 1

instance : Inhabited Nat where
  default := 0
"#;

    let def_edited = r#"
@[simp]
theorem helper (n : Nat) : n + 0 = n := by rfl

def compute (x : Nat) : Nat := x + 2

instance : Inhabited Nat where
  default := 0
"#;

    let simp_removed = r#"
theorem helper (n : Nat) : n + 0 = n := by rfl

def compute (x : Nat) : Nat := x + 1

instance : Inhabited Nat where
  default := 0
"#;

    let instance_edited = r#"
@[simp]
theorem helper (n : Nat) : n + 0 = n := by rfl

def compute (x : Nat) : Nat := x + 1

instance : Inhabited Nat where
  default := 1
"#;

    let r_base = hash_lean_source(base);
    let r_def = hash_lean_source(def_edited);
    let r_simp = hash_lean_source(simp_removed);
    let r_inst = hash_lean_source(instance_edited);

    assert_ne!(r_base.sbih_hash, r_def.sbih_hash, "def body edit must invalidate sbih");
    assert_ne!(r_base.sbih_hash, r_simp.sbih_hash, "@[simp] edit must invalidate sbih");
    assert_ne!(r_base.sbih_hash, r_inst.sbih_hash, "instance edit must invalidate sbih");
}

#[test]
fn cas_put_get_and_corruption_check() {
    let dir = temp_dir("cas");
    let store = CasStore::new(&dir);

    let full_a = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let dep1 = "1111111111111111111111111111111111111111111111111111111111111111";
    let dep2 = "2222222222222222222222222222222222222222222222222222222222222222";
    let sbprof = "0000000000000000000000000000000000000000000000000000000000000000";

    let k1 = compute_action_key("ModA", full_a, &[dep1.into(), dep2.into()], sbprof, "lean4.34");
    let k2 = compute_action_key("ModA", full_a, &[dep2.into(), dep1.into()], sbprof, "lean4.34");
    let k3 = compute_action_key("ModB", full_a, &[dep1.into(), dep2.into()], sbprof, "lean4.34");
    assert_eq!(k1, k2, "dep_closure_hashes must be order-independent");
    assert_ne!(k1, k3, "different module_name must produce distinct action_key");

    let payload = b"SBIR-ARTIFACT-BYTES-v1";
    let meta = store.put(&k1, payload, Some(dep1)).expect("cas put");
    assert_eq!(meta.size_bytes, payload.len() as u64);
    assert!(store.contains(&k1).expect("contains"));

    let (got_bytes, got_meta) = store.get(&k1).expect("cas get");
    assert_eq!(got_bytes, payload);
    assert_eq!(got_meta, meta);

    // Corrupt blob on disk and verify get rejects it
    let blob_path = dir.join("objects").join(&k1[..2]).join(&k1).join("blob");
    fs::write(&blob_path, b"CORRUPTED-ARTIFACT-XYZ").expect("corrupt blob");
    let err = store.get(&k1).expect_err("corrupted blob must fail integrity check");
    assert!(err.contains("integrity failure"), "unexpected error: {}", err);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn early_cutoff_dag_planner() {
    let a_v1 = hash_lean_source("theorem a : True := by trivial\n");
    let b_v1 = hash_lean_source("theorem b : True := by trivial\n");
    let c_v1 = hash_lean_source("theorem c : True := by trivial\n");
    let d_v1 = hash_lean_source("theorem d : True := by trivial\n");

    let base_graph = BuildGraph {
        sbprof_hash: "00".repeat(32),
        toolchain_id: "lean4".to_string(),
        modules: vec![
            ModuleNode {
                name: "A".into(),
                source_hash: a_v1.full_hash.clone(),
                sbih_hash: a_v1.sbih_hash.clone(),
                deps: vec![],
            },
            ModuleNode {
                name: "B".into(),
                source_hash: b_v1.full_hash.clone(),
                sbih_hash: b_v1.sbih_hash.clone(),
                deps: vec!["A".into()],
            },
            ModuleNode {
                name: "C".into(),
                source_hash: c_v1.full_hash.clone(),
                sbih_hash: c_v1.sbih_hash.clone(),
                deps: vec!["A".into()],
            },
            ModuleNode {
                name: "D".into(),
                source_hash: d_v1.full_hash.clone(),
                sbih_hash: d_v1.sbih_hash.clone(),
                deps: vec!["B".into(), "C".into()],
            },
        ],
    };

    let prior = BuildState::from_graph(&base_graph);

    // 1. Unchanged -> all SKIP_CACHE_HIT
    let clean_plan = plan_build(&base_graph, &prior).expect("clean plan");
    assert_eq!(clean_plan.rebuild_count, 0);
    assert_eq!(clean_plan.skip_cache_hit_count, 4);
    assert_eq!(clean_plan.skip_early_cutoff_count, 0);

    // 2. Proof-only edit in A -> A REBUILD, B & C SKIP_EARLY_CUTOFF, D SKIP_CACHE_HIT
    let a_proof_edit = hash_lean_source("theorem a : True := by exact True.intro\n");
    assert_eq!(a_v1.sbih_hash, a_proof_edit.sbih_hash);

    let mut proof_graph = base_graph.clone();
    proof_graph.modules[0].source_hash = a_proof_edit.full_hash;
    proof_graph.modules[0].sbih_hash = a_proof_edit.sbih_hash;

    let proof_plan = plan_build(&proof_graph, &prior).expect("proof plan");
    assert_eq!(proof_plan.rebuild_count, 1);
    assert_eq!(proof_plan.naive_rebuild_count, 4);
    assert_eq!(proof_plan.skip_early_cutoff_count, 2);
    assert_eq!(proof_plan.skip_cache_hit_count, 1);
    assert_eq!(proof_plan.modules[0].decision, PlanDecision::Rebuild);
    assert_eq!(proof_plan.modules[1].decision, PlanDecision::SkipEarlyCutoff);
    assert_eq!(proof_plan.modules[2].decision, PlanDecision::SkipEarlyCutoff);
    assert_eq!(proof_plan.modules[3].decision, PlanDecision::SkipCacheHit);

    // 3. Signature edit in A -> A, B, C, D all REBUILD via transitive exported_closure_hash
    let a_sig_edit = hash_lean_source("theorem a : 1 = 1 := by rfl\n");
    assert_ne!(a_v1.sbih_hash, a_sig_edit.sbih_hash);

    let mut sig_graph = base_graph;
    sig_graph.modules[0].source_hash = a_sig_edit.full_hash;
    sig_graph.modules[0].sbih_hash = a_sig_edit.sbih_hash;

    let sig_plan = plan_build(&sig_graph, &prior).expect("sig plan");
    assert_eq!(sig_plan.rebuild_count, 4);
    assert_eq!(sig_plan.modules[0].decision, PlanDecision::Rebuild);
    assert_eq!(sig_plan.modules[1].decision, PlanDecision::Rebuild);
    assert_eq!(sig_plan.modules[2].decision, PlanDecision::Rebuild);
    assert_eq!(sig_plan.modules[3].decision, PlanDecision::Rebuild);
}

#[test]
fn json_rejects_floats() {
    let err = parse_json("{\"x\": 1.25}").expect_err("floats must be rejected");
    assert!(err.contains("floating-point"));
}

#[test]
fn bench_smoke_100_modules() {
    let report = run_benchmark(100, 5).expect("bench 100");
    assert_eq!(report.modules, 100);
    assert_eq!(report.proof_edit_scenario.early_cutoff_rebuilds, 5);
    assert!(report.proof_edit_scenario.naive_rebuilds > 5);
    assert!(report.proof_edit_scenario.speedup_bps > 10_000);
}

#[test]
fn hash_command_no_hang() {
    let src = "import CasApp\n#check app_cert\n#print sumUpTo_double\n#eval 1 + 1\n# 42\n";
    let res = hash_lean_source(src);
    assert!(res.interface_tokens > 0);
    assert_eq!(res.stripped_theorems, 0);
}

#[test]
fn double_brace_depth_balance_does_not_swallow_following_def() {
    let v1 = r#"
theorem t_sub {a : {x : Nat // x = x}} : True := by
  let _ := a
  trivial

def exported_after_double_brace : Nat := 1
"#;
    let v2 = r#"
theorem t_sub {a : {x : Nat // x = x}} : True := by
  let _ := a
  trivial

def exported_after_double_brace : Nat := 2
"#;
    let r1 = hash_lean_source(v1);
    let r2 = hash_lean_source(v2);
    assert_eq!(r1.stripped_theorems, 1);
    assert_eq!(r2.stripped_theorems, 1);
    assert_ne!(
        r1.sbih_hash, r2.sbih_hash,
        "double-brace must balance nested braces so following def is not swallowed"
    );
}

#[test]
fn transitive_export_invalidation_chain() {
    let a1 = hash_lean_source("def baseScale : Nat := 3\n");
    let b1 = hash_lean_source("def midVal : Nat := 10\n");
    let c1 = hash_lean_source("theorem top_ok : True := by trivial\n");

    let g1 = BuildGraph {
        sbprof_hash: "00".repeat(32),
        toolchain_id: "lean4".to_string(),
        modules: vec![
            ModuleNode {
                name: "A".into(),
                source_hash: a1.full_hash.clone(),
                sbih_hash: a1.sbih_hash.clone(),
                deps: vec![],
            },
            ModuleNode {
                name: "B".into(),
                source_hash: b1.full_hash.clone(),
                sbih_hash: b1.sbih_hash.clone(),
                deps: vec!["A".into()],
            },
            ModuleNode {
                name: "C".into(),
                source_hash: c1.full_hash.clone(),
                sbih_hash: c1.sbih_hash.clone(),
                deps: vec!["B".into()],
            },
        ],
    };
    let prior = BuildState::from_graph(&g1);

    let a2 = hash_lean_source("def baseScale : Nat := 7\n");
    let mut g2 = g1;
    g2.modules[0].source_hash = a2.full_hash;
    g2.modules[0].sbih_hash = a2.sbih_hash;

    let plan = plan_build(&g2, &prior).expect("transitive plan");
    assert_eq!(plan.rebuild_count, 3, "A -> B -> C must all rebuild on A def edit");
    assert_eq!(plan.skip_cache_hit_count, 0);
    assert_eq!(plan.skip_early_cutoff_count, 0);
}

#[test]
fn theorem_where_aux_def_invalidates_sbih() {
    let v1 = "theorem w2 : True := by\n  let _ := aux\n  trivial\nwhere aux : Nat := 1\n";
    let v2 = "theorem w2 : True := by\n  let _ := aux\n  trivial\nwhere aux : Nat := 2\n";
    let r1 = hash_lean_source(v1);
    let r2 = hash_lean_source(v2);
    assert_ne!(r1.sbih_hash, r2.sbih_hash, "where aux def edit must invalidate sbih");
}

#[test]
fn public_def_after_public_theorem_invalidates_sbih() {
    let v1 = "module\npublic theorem t : True := by trivial\npublic def after_pub : Nat := 1\n";
    let v2 = "module\npublic theorem t : True := by trivial\npublic def after_pub : Nat := 2\n";
    let r1 = hash_lean_source(v1);
    let r2 = hash_lean_source(v2);
    assert_ne!(
        r1.sbih_hash, r2.sbih_hash,
        "public def after public theorem must not be swallowed into proof"
    );
}

#[test]
fn match_pipe_in_theorem_type_invalidates_sbih() {
    let v1 = "theorem m1 (n : Nat) : match n with | 0 => True | _ => True := by cases n <;> trivial\n";
    let v2 = "theorem m1 (n : Nat) : match n with | 0 => False | _ => True := by cases n <;> trivial\n";
    let r1 = hash_lean_source(v1);
    let r2 = hash_lean_source(v2);
    assert_ne!(
        r1.sbih_hash, r2.sbih_hash,
        "| inside match ... with in theorem type must not trigger proof stripping"
    );
}
