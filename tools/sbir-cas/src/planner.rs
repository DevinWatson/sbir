//! Incremental DAG Planner (`plan-build`) with Proof-Irrelevance Early Cutoff.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::cas::compute_action_key;
use crate::json::{parse_json, JsonValue};
use crate::sbih::to_hex;
use sbir_format::sha256::Sha256;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleNode {
    pub name: String,
    pub source_hash: String,
    pub sbih_hash: String,
    pub deps: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildGraph {
    pub sbprof_hash: String,
    pub toolchain_id: String,
    pub modules: Vec<ModuleNode>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PriorModuleState {
    pub name: String,
    pub source_hash: String,
    pub sbih_hash: String,
    pub action_key: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildState {
    pub modules: BTreeMap<String, PriorModuleState>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlanDecision {
    SkipCacheHit,
    SkipEarlyCutoff,
    Rebuild,
}

impl PlanDecision {
    pub fn as_str(self) -> &'static str {
        match self {
            PlanDecision::SkipCacheHit => "SKIP_CACHE_HIT",
            PlanDecision::SkipEarlyCutoff => "SKIP_EARLY_CUTOFF",
            PlanDecision::Rebuild => "REBUILD",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedModule {
    pub name: String,
    pub decision: PlanDecision,
    pub action_key: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildPlan {
    pub modules: Vec<PlannedModule>,
    pub rebuild_count: usize,
    pub skip_cache_hit_count: usize,
    pub skip_early_cutoff_count: usize,
    pub naive_rebuild_count: usize,
}

impl BuildGraph {
    pub fn from_json_str(s: &str) -> Result<Self, String> {
        let v = parse_json(s)?;
        let sbprof_hash = v
            .get("sbprof_hash")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .to_string();
        let toolchain_id = v
            .get("toolchain_id")
            .and_then(JsonValue::as_str)
            .unwrap_or("lean4-sbir-v1")
            .to_string();
        let arr = v
            .get("modules")
            .and_then(JsonValue::as_array)
            .ok_or("graph JSON missing 'modules' array")?;

        let mut modules = Vec::with_capacity(arr.len());
        for item in arr {
            let name = item
                .get("name")
                .and_then(JsonValue::as_str)
                .ok_or("module missing 'name'")?
                .to_string();
            let source_hash = item
                .get("source_hash")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| format!("module '{}' missing 'source_hash'", name))?
                .to_string();
            let sbih_hash = item
                .get("sbih_hash")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| format!("module '{}' missing 'sbih_hash'", name))?
                .to_string();
            let deps_arr = item
                .get("deps")
                .and_then(JsonValue::as_array)
                .ok_or_else(|| format!("module '{}' missing 'deps' array", name))?;
            let mut deps = Vec::with_capacity(deps_arr.len());
            for d in deps_arr {
                let ds = d
                    .as_str()
                    .ok_or_else(|| format!("module '{}' has non-string dep", name))?;
                deps.push(ds.to_string());
            }
            modules.push(ModuleNode {
                name,
                source_hash,
                sbih_hash,
                deps,
            });
        }

        Ok(BuildGraph {
            sbprof_hash,
            toolchain_id,
            modules,
        })
    }
}

impl BuildState {
    pub fn empty() -> Self {
        Self {
            modules: BTreeMap::new(),
        }
    }

    pub fn from_json_str(s: &str) -> Result<Self, String> {
        let v = parse_json(s)?;
        let mut modules = BTreeMap::new();
        if let Some(arr) = v.get("modules").and_then(JsonValue::as_array) {
            for item in arr {
                let name = item
                    .get("name")
                    .and_then(JsonValue::as_str)
                    .ok_or("state module missing 'name'")?
                    .to_string();
                let source_hash = item
                    .get("source_hash")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("")
                    .to_string();
                let sbih_hash = item
                    .get("sbih_hash")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("")
                    .to_string();
                let action_key = item
                    .get("action_key")
                    .and_then(JsonValue::as_str)
                    .ok_or_else(|| format!("state module '{}' missing 'action_key'", name))?
                    .to_string();
                modules.insert(
                    name.clone(),
                    PriorModuleState {
                        name,
                        source_hash,
                        sbih_hash,
                        action_key,
                    },
                );
            }
        }
        Ok(BuildState { modules })
    }

    pub fn from_graph(graph: &BuildGraph) -> Self {
        let order = topo_order(graph).unwrap_or_else(|_| (0..graph.modules.len()).collect());
        let mut closure_by_name: BTreeMap<&str, String> = BTreeMap::new();

        let mut modules = BTreeMap::new();
        for idx in order {
            let m = &graph.modules[idx];
            let dep_closures: Vec<String> = m
                .deps
                .iter()
                .filter_map(|d| closure_by_name.get(d.as_str()).cloned())
                .collect();
            let closure_hash = compute_exported_closure_hash(&m.sbih_hash, &dep_closures);
            closure_by_name.insert(m.name.as_str(), closure_hash);

            let action_key = compute_action_key(
                &m.name,
                &m.source_hash,
                &dep_closures,
                &graph.sbprof_hash,
                &graph.toolchain_id,
            );
            modules.insert(
                m.name.clone(),
                PriorModuleState {
                    name: m.name.clone(),
                    source_hash: m.source_hash.clone(),
                    sbih_hash: m.sbih_hash.clone(),
                    action_key,
                },
            );
        }
        BuildState { modules }
    }
}

/// Compute transitive exported interface hash for a module:
/// `SHA-256("SBIR-EXPORT-v1\0" || own_sbih_hash || sorted_direct_dep_exported_closure_hashes)`.
pub fn compute_exported_closure_hash(own_sbih_hash: &str, dep_closure_hashes: &[String]) -> String {
    let mut sorted = dep_closure_hashes.to_vec();
    sorted.sort();
    let mut h = Sha256::new();
    h.update(b"SBIR-EXPORT-v1\0");
    h.update_u32_le(own_sbih_hash.len() as u32);
    h.update(own_sbih_hash.as_bytes());
    h.update_u32_le(sorted.len() as u32);
    for dep in &sorted {
        h.update_u32_le(dep.len() as u32);
        h.update(dep.as_bytes());
    }
    to_hex(&h.finalize())
}

fn topo_order(graph: &BuildGraph) -> Result<Vec<usize>, String> {
    let n = graph.modules.len();
    let mut name_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, m) in graph.modules.iter().enumerate() {
        if name_to_idx.insert(m.name.as_str(), i).is_some() {
            return Err(format!("duplicate module name '{}'", m.name));
        }
    }

    let mut in_degree = vec![0usize; n];
    let mut rdeps = vec![Vec::new(); n];
    for (i, m) in graph.modules.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for d in &m.deps {
            let &di = name_to_idx
                .get(d.as_str())
                .ok_or_else(|| format!("module '{}' depends on unknown module '{}'", m.name, d))?;
            if seen.insert(di) {
                in_degree[i] += 1;
                rdeps[di].push(i);
            }
        }
    }

    let mut q = VecDeque::new();
    for (i, &deg) in in_degree.iter().enumerate() {
        if deg == 0 {
            q.push_back(i);
        }
    }

    let mut order = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        order.push(u);
        for &v in &rdeps[u] {
            in_degree[v] -= 1;
            if in_degree[v] == 0 {
                q.push_back(v);
            }
        }
    }

    if order.len() != n {
        return Err("dependency cycle detected in build graph".to_string());
    }
    Ok(order)
}

/// Plan incremental build with Proof-Irrelevance Early Cutoff, and also compute
/// the naive transitive rebuild count for comparison.
pub fn plan_build(graph: &BuildGraph, prior: &BuildState) -> Result<BuildPlan, String> {
    let order = topo_order(graph)?;
    let mut closure_by_name: BTreeMap<&str, String> = BTreeMap::new();

    let mut decision_by_name: BTreeMap<String, PlanDecision> = BTreeMap::new();
    let mut naive_rebuilt: BTreeSet<String> = BTreeSet::new();
    let mut planned = Vec::with_capacity(graph.modules.len());

    let mut rebuild_count = 0usize;
    let mut skip_cache_hit_count = 0usize;
    let mut skip_early_cutoff_count = 0usize;

    for idx in order {
        let m = &graph.modules[idx];
        let mut dep_closures = Vec::with_capacity(m.deps.len());
        let mut any_dep_rebuilt = false;
        let mut any_dep_naive_rebuilt = false;

        for d in &m.deps {
            if let Some(c) = closure_by_name.get(d.as_str()) {
                dep_closures.push(c.clone());
            }
            if decision_by_name.get(d.as_str()) == Some(&PlanDecision::Rebuild) {
                any_dep_rebuilt = true;
            }
            if naive_rebuilt.contains(d.as_str()) {
                any_dep_naive_rebuilt = true;
            }
        }

        let closure_hash = compute_exported_closure_hash(&m.sbih_hash, &dep_closures);
        closure_by_name.insert(m.name.as_str(), closure_hash);

        let action_key = compute_action_key(
            &m.name,
            &m.source_hash,
            &dep_closures,
            &graph.sbprof_hash,
            &graph.toolchain_id,
        );

        let prior_entry = prior.modules.get(&m.name);
        let own_source_changed = prior_entry
            .map(|p| p.source_hash != m.source_hash)
            .unwrap_or(true);

        if own_source_changed || any_dep_naive_rebuilt {
            naive_rebuilt.insert(m.name.clone());
        }

        let (decision, reason) = match prior_entry {
            None => (PlanDecision::Rebuild, "no prior state".to_string()),
            Some(p) if p.action_key != action_key => {
                if p.source_hash != m.source_hash {
                    (PlanDecision::Rebuild, "own source changed".to_string())
                } else {
                    (
                        PlanDecision::Rebuild,
                        "dependency interface (.sbih) or toolchain changed".to_string(),
                    )
                }
            }
            Some(_) if any_dep_rebuilt => (
                PlanDecision::SkipEarlyCutoff,
                "dependency rebuilt (proof-only edit), .sbih unchanged".to_string(),
            ),
            Some(_) => (PlanDecision::SkipCacheHit, "action_key cache hit".to_string()),
        };

        match decision {
            PlanDecision::Rebuild => rebuild_count += 1,
            PlanDecision::SkipCacheHit => skip_cache_hit_count += 1,
            PlanDecision::SkipEarlyCutoff => skip_early_cutoff_count += 1,
        }

        decision_by_name.insert(m.name.clone(), decision);
        planned.push(PlannedModule {
            name: m.name.clone(),
            decision,
            action_key,
            reason,
        });
    }

    Ok(BuildPlan {
        modules: planned,
        rebuild_count,
        skip_cache_hit_count,
        skip_early_cutoff_count,
        naive_rebuild_count: naive_rebuilt.len(),
    })
}

impl BuildPlan {
    pub fn to_json_value(&self) -> JsonValue {
        let mut root = BTreeMap::new();
        root.insert(
            "rebuild_count".to_string(),
            JsonValue::Int(self.rebuild_count as i64),
        );
        root.insert(
            "skip_cache_hit_count".to_string(),
            JsonValue::Int(self.skip_cache_hit_count as i64),
        );
        root.insert(
            "skip_early_cutoff_count".to_string(),
            JsonValue::Int(self.skip_early_cutoff_count as i64),
        );
        root.insert(
            "naive_rebuild_count".to_string(),
            JsonValue::Int(self.naive_rebuild_count as i64),
        );

        let mut mods = Vec::with_capacity(self.modules.len());
        for m in &self.modules {
            let mut obj = BTreeMap::new();
            obj.insert("name".to_string(), JsonValue::Str(m.name.clone()));
            obj.insert(
                "decision".to_string(),
                JsonValue::Str(m.decision.as_str().to_string()),
            );
            obj.insert("action_key".to_string(), JsonValue::Str(m.action_key.clone()));
            obj.insert("reason".to_string(), JsonValue::Str(m.reason.clone()));
            mods.push(JsonValue::Object(obj));
        }
        root.insert("modules".to_string(), JsonValue::Array(mods));
        JsonValue::Object(root)
    }
}
