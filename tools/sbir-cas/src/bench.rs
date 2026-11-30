//! 1,000-module layered DAG benchmark (chains + diamond fan-ins).
//!
//! Compares naive transitive rebuild vs Proof-Irrelevance Early-Cutoff rebuild
//! for `K` proof-body edits and `K` signature edits, using integer basis points
//! (no floating-point arithmetic anywhere).

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use crate::json::JsonValue;
use crate::planner::{plan_build, BuildGraph, BuildState, ModuleNode};
use crate::sbih::hash_lean_source;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScenarioMetrics {
    pub edits: usize,
    pub naive_rebuilds: usize,
    pub early_cutoff_rebuilds: usize,
    pub skip_cache_hit: usize,
    pub skip_early_cutoff: usize,
    pub speedup_bps: u64,
    pub elapsed_us: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BenchReport {
    pub modules: usize,
    pub edges: usize,
    pub layers: usize,
    pub edits: usize,
    pub proof_edit_scenario: ScenarioMetrics,
    pub sig_edit_scenario: ScenarioMetrics,
}

fn generate_lean_module(idx: usize, proof_variant: usize, sig_variant: usize) -> String {
    let rhs = if sig_variant == 0 {
        "n + 0 = n"
    } else {
        "n + 0 = n ∧ True"
    };
    let proof = match (sig_variant, proof_variant) {
        (0, 0) => "by rfl",
        (0, _) => "by simp [Nat.add_zero]",
        (_, 0) => "by exact ⟨rfl, trivial⟩",
        (_, _) => "by constructor <;> simp",
    };
    format!(
        "def helper_{idx} (x : Nat) : Nat := x + {idx}\n\ntheorem thm_{idx} (n : Nat) : {rhs} := {proof}\n",
        idx = idx,
        rhs = rhs,
        proof = proof
    )
}

/// Build a deterministic layered DAG with chains and diamond fan-ins.
pub fn build_layered_dag(num_modules: usize) -> (BuildGraph, usize, usize) {
    let layers = if num_modules <= 1 {
        1
    } else if num_modules < 20 {
        num_modules / 2 + 1
    } else {
        20
    };

    let mut layer_nodes: Vec<Vec<usize>> = vec![Vec::new(); layers];
    for i in 0..num_modules {
        let l = (i * layers) / num_modules.max(1);
        layer_nodes[l.min(layers - 1)].push(i);
    }

    let mut deps_by_idx: Vec<Vec<String>> = vec![Vec::new(); num_modules];
    let mut edge_count = 0usize;

    for l in 1..layers {
        let prev = &layer_nodes[l - 1];
        if prev.is_empty() {
            continue;
        }
        let curr = &layer_nodes[l];
        for (pos, &u) in curr.iter().enumerate() {
            let mut chosen = BTreeSet::new();
            // Chain edge
            chosen.insert(prev[pos % prev.len()]);
            // Diamond fan-in edge from adjacent node in previous layer
            chosen.insert(prev[(pos + 1) % prev.len()]);
            // Cross-layer diamond edge from l-2 if available
            if l >= 2 && !layer_nodes[l - 2].is_empty() {
                let prev2 = &layer_nodes[l - 2];
                chosen.insert(prev2[(pos * 3 + 1) % prev2.len()]);
            }
            for d in chosen {
                deps_by_idx[u].push(format!("Mod_{:04}", d));
                edge_count += 1;
            }
        }
    }

    let mut modules = Vec::with_capacity(num_modules);
    for (i, deps) in deps_by_idx.iter().enumerate().take(num_modules) {
        let src = generate_lean_module(i, 0, 0);
        let h = hash_lean_source(&src);
        modules.push(ModuleNode {
            name: format!("Mod_{:04}", i),
            source_hash: h.full_hash,
            sbih_hash: h.sbih_hash,
            deps: deps.clone(),
        });
    }

    let graph = BuildGraph {
        sbprof_hash: "0000000000000000000000000000000000000000000000000000000000000000".to_string(),
        toolchain_id: "lean4-sbir-bench-v1".to_string(),
        modules,
    };
    (graph, edge_count, layers)
}

fn select_edit_indices(num_modules: usize, edits: usize) -> Vec<usize> {
    if num_modules == 0 || edits == 0 {
        return Vec::new();
    }
    let count = edits.min(num_modules);
    let mut selected = BTreeSet::new();
    // Spread edits deterministically across the DAG (favoring lower/mid layers so fan-out is exercised)
    let span = (num_modules * 3 / 4).max(count);
    let mut step = 0usize;
    while selected.len() < count {
        let idx = (step * 7919 + 13) % span.min(num_modules);
        selected.insert(idx);
        step += 1;
        if step > num_modules * 4 {
            for i in 0..num_modules {
                if selected.len() >= count {
                    break;
                }
                selected.insert(i);
            }
        }
    }
    selected.into_iter().collect()
}

fn speedup_bps(naive: usize, early_cutoff: usize) -> u64 {
    let denom = early_cutoff.max(1) as u64;
    (naive as u64).saturating_mul(10_000) / denom
}

pub fn run_benchmark(num_modules: usize, edits: usize) -> Result<BenchReport, String> {
    let (base_graph, edges, layers) = build_layered_dag(num_modules);
    let prior = BuildState::from_graph(&base_graph);
    let edit_indices = select_edit_indices(num_modules, edits);

    // Scenario 1: Proof-body edits only
    let mut proof_graph = base_graph.clone();
    for &idx in &edit_indices {
        let new_src = generate_lean_module(idx, 1, 0);
        let h = hash_lean_source(&new_src);
        proof_graph.modules[idx].source_hash = h.full_hash;
        proof_graph.modules[idx].sbih_hash = h.sbih_hash;
    }

    let t0 = Instant::now();
    let proof_plan = plan_build(&proof_graph, &prior)?;
    let proof_us = t0.elapsed().as_micros() as u64;

    let proof_edit_scenario = ScenarioMetrics {
        edits: edit_indices.len(),
        naive_rebuilds: proof_plan.naive_rebuild_count,
        early_cutoff_rebuilds: proof_plan.rebuild_count,
        skip_cache_hit: proof_plan.skip_cache_hit_count,
        skip_early_cutoff: proof_plan.skip_early_cutoff_count,
        speedup_bps: speedup_bps(proof_plan.naive_rebuild_count, proof_plan.rebuild_count),
        elapsed_us: proof_us,
    };

    // Scenario 2: Signature edits
    let mut sig_graph = base_graph;
    for &idx in &edit_indices {
        let new_src = generate_lean_module(idx, 0, 1);
        let h = hash_lean_source(&new_src);
        sig_graph.modules[idx].source_hash = h.full_hash;
        sig_graph.modules[idx].sbih_hash = h.sbih_hash;
    }

    let t1 = Instant::now();
    let sig_plan = plan_build(&sig_graph, &prior)?;
    let sig_us = t1.elapsed().as_micros() as u64;

    let sig_edit_scenario = ScenarioMetrics {
        edits: edit_indices.len(),
        naive_rebuilds: sig_plan.naive_rebuild_count,
        early_cutoff_rebuilds: sig_plan.rebuild_count,
        skip_cache_hit: sig_plan.skip_cache_hit_count,
        skip_early_cutoff: sig_plan.skip_early_cutoff_count,
        speedup_bps: speedup_bps(sig_plan.naive_rebuild_count, sig_plan.rebuild_count),
        elapsed_us: sig_us,
    };

    Ok(BenchReport {
        modules: num_modules,
        edges,
        layers,
        edits: edit_indices.len(),
        proof_edit_scenario,
        sig_edit_scenario,
    })
}

impl ScenarioMetrics {
    pub fn to_json_value(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("edits".to_string(), JsonValue::Int(self.edits as i64));
        m.insert(
            "naive_rebuilds".to_string(),
            JsonValue::Int(self.naive_rebuilds as i64),
        );
        m.insert(
            "early_cutoff_rebuilds".to_string(),
            JsonValue::Int(self.early_cutoff_rebuilds as i64),
        );
        m.insert(
            "skip_cache_hit".to_string(),
            JsonValue::Int(self.skip_cache_hit as i64),
        );
        m.insert(
            "skip_early_cutoff".to_string(),
            JsonValue::Int(self.skip_early_cutoff as i64),
        );
        m.insert(
            "speedup_bps".to_string(),
            JsonValue::Int(self.speedup_bps as i64),
        );
        m.insert(
            "elapsed_us".to_string(),
            JsonValue::Int(self.elapsed_us as i64),
        );
        JsonValue::Object(m)
    }
}

impl BenchReport {
    pub fn to_json_value(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("modules".to_string(), JsonValue::Int(self.modules as i64));
        m.insert("edges".to_string(), JsonValue::Int(self.edges as i64));
        m.insert("layers".to_string(), JsonValue::Int(self.layers as i64));
        m.insert("edits".to_string(), JsonValue::Int(self.edits as i64));
        m.insert(
            "proof_edit_scenario".to_string(),
            self.proof_edit_scenario.to_json_value(),
        );
        m.insert(
            "sig_edit_scenario".to_string(),
            self.sig_edit_scenario.to_json_value(),
        );
        JsonValue::Object(m)
    }
}
