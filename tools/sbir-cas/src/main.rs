#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::Path;
use std::process;

use sbir_cas::bench::run_benchmark;
use sbir_cas::cas::CasStore;
use sbir_cas::json::JsonValue;
use sbir_cas::planner::{plan_build, BuildGraph, BuildState};
use sbir_cas::sbih::hash_lean_source;

fn print_usage() {
    eprintln!(
        "sbir-cas - Content-Addressed Storage & Proof-Irrelevance Early Cutoff for Lean 4 + SBIR\n\
         \n\
         Usage:\n\
           sbir-cas hash-sbih <file.lean> [--out-json <path>]\n\
           sbir-cas put --store <dir> --key <hex> --artifact <file> [--sbih <hex>]\n\
           sbir-cas get --store <dir> --key <hex> --out <file>\n\
           sbir-cas plan-build --graph <graph.json> --state <state.json> [--out-json <path>]\n\
           sbir-cas bench --modules <N> --edits <K> [--out-json <path>]"
    );
}

fn write_optional_json(out_json: Option<&str>, val: &JsonValue) -> Result<(), String> {
    let text = val.to_pretty_string();
    if let Some(path) = out_json {
        if let Some(parent) = Path::new(path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create parent dir for {}: {}", path, e))?;
            }
        }
        fs::write(path, text.as_bytes())
            .map_err(|e| format!("failed to write {}: {}", path, e))?;
    } else {
        print!("{}", text);
    }
    Ok(())
}

fn next_arg<'a>(args: &'a [String], i: &mut usize, flag: &str) -> Result<&'a str, String> {
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .ok_or_else(|| format!("missing value for {}", flag))
}

fn cmd_hash_sbih(args: &[String]) -> Result<(), String> {
    let mut file_path: Option<&str> = None;
    let mut out_json: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-json" => out_json = Some(next_arg(args, &mut i, "--out-json")?),
            arg if !arg.starts_with('-') && file_path.is_none() => file_path = Some(arg),
            other => return Err(format!("unexpected argument: {}", other)),
        }
        i += 1;
    }

    let path = file_path.ok_or("hash-sbih requires <file.lean>")?;
    let src = fs::read_to_string(path).map_err(|e| format!("failed to read {}: {}", path, e))?;
    let res = hash_lean_source(&src);

    let mut obj = BTreeMap::new();
    obj.insert("file".to_string(), JsonValue::Str(path.to_string()));
    obj.insert("full_hash".to_string(), JsonValue::Str(res.full_hash));
    obj.insert("sbih_hash".to_string(), JsonValue::Str(res.sbih_hash));
    obj.insert(
        "interface_tokens".to_string(),
        JsonValue::Int(res.interface_tokens as i64),
    );
    obj.insert(
        "stripped_theorems".to_string(),
        JsonValue::Int(res.stripped_theorems as i64),
    );
    write_optional_json(out_json, &JsonValue::Object(obj))
}

fn cmd_put(args: &[String]) -> Result<(), String> {
    let mut store_dir: Option<&str> = None;
    let mut key: Option<&str> = None;
    let mut artifact: Option<&str> = None;
    let mut sbih: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--store" => store_dir = Some(next_arg(args, &mut i, "--store")?),
            "--key" => key = Some(next_arg(args, &mut i, "--key")?),
            "--artifact" => artifact = Some(next_arg(args, &mut i, "--artifact")?),
            "--sbih" => sbih = Some(next_arg(args, &mut i, "--sbih")?),
            other => return Err(format!("unexpected argument: {}", other)),
        }
        i += 1;
    }

    let store = CasStore::new(store_dir.ok_or("put requires --store <dir>")?);
    let key = key.ok_or("put requires --key <hex>")?;
    let artifact_path = artifact.ok_or("put requires --artifact <file>")?;
    let bytes =
        fs::read(artifact_path).map_err(|e| format!("failed to read {}: {}", artifact_path, e))?;
    let meta = store.put(key, &bytes, sbih)?;

    let mut obj = BTreeMap::new();
    obj.insert("status".to_string(), JsonValue::Str("ok".to_string()));
    obj.insert("key".to_string(), JsonValue::Str(meta.key));
    obj.insert("blob_sha256".to_string(), JsonValue::Str(meta.blob_sha256));
    obj.insert("size_bytes".to_string(), JsonValue::Int(meta.size_bytes as i64));
    if let Some(s) = meta.sbih_hash {
        obj.insert("sbih_hash".to_string(), JsonValue::Str(s));
    }
    print!("{}", JsonValue::Object(obj).to_pretty_string());
    Ok(())
}

fn cmd_get(args: &[String]) -> Result<(), String> {
    let mut store_dir: Option<&str> = None;
    let mut key: Option<&str> = None;
    let mut out_path: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--store" => store_dir = Some(next_arg(args, &mut i, "--store")?),
            "--key" => key = Some(next_arg(args, &mut i, "--key")?),
            "--out" => out_path = Some(next_arg(args, &mut i, "--out")?),
            other => return Err(format!("unexpected argument: {}", other)),
        }
        i += 1;
    }

    let store = CasStore::new(store_dir.ok_or("get requires --store <dir>")?);
    let key = key.ok_or("get requires --key <hex>")?;
    let out = out_path.ok_or("get requires --out <file>")?;

    let (bytes, meta) = store.get(key)?;
    if let Some(parent) = Path::new(out).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create parent dir for {}: {}", out, e))?;
        }
    }
    fs::write(out, &bytes).map_err(|e| format!("failed to write {}: {}", out, e))?;

    let mut obj = BTreeMap::new();
    obj.insert("status".to_string(), JsonValue::Str("ok".to_string()));
    obj.insert("key".to_string(), JsonValue::Str(meta.key));
    obj.insert("blob_sha256".to_string(), JsonValue::Str(meta.blob_sha256));
    obj.insert("size_bytes".to_string(), JsonValue::Int(meta.size_bytes as i64));
    obj.insert("out".to_string(), JsonValue::Str(out.to_string()));
    print!("{}", JsonValue::Object(obj).to_pretty_string());
    Ok(())
}

fn cmd_plan_build(args: &[String]) -> Result<(), String> {
    let mut graph_path: Option<&str> = None;
    let mut state_path: Option<&str> = None;
    let mut out_json: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--graph" => graph_path = Some(next_arg(args, &mut i, "--graph")?),
            "--state" => state_path = Some(next_arg(args, &mut i, "--state")?),
            "--out-json" => out_json = Some(next_arg(args, &mut i, "--out-json")?),
            other => return Err(format!("unexpected argument: {}", other)),
        }
        i += 1;
    }

    let gp = graph_path.ok_or("plan-build requires --graph <graph.json>")?;
    let sp = state_path.ok_or("plan-build requires --state <state.json>")?;
    let graph_str =
        fs::read_to_string(gp).map_err(|e| format!("failed to read {}: {}", gp, e))?;
    let state_str =
        fs::read_to_string(sp).map_err(|e| format!("failed to read {}: {}", sp, e))?;

    let graph = BuildGraph::from_json_str(&graph_str)?;
    let state = BuildState::from_json_str(&state_str)?;
    let plan = plan_build(&graph, &state)?;
    write_optional_json(out_json, &plan.to_json_value())
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut modules: Option<usize> = None;
    let mut edits: Option<usize> = None;
    let mut out_json: Option<&str> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--modules" => {
                let s = next_arg(args, &mut i, "--modules")?;
                modules = Some(
                    s.parse::<usize>()
                        .map_err(|e| format!("invalid --modules '{}': {}", s, e))?,
                );
            }
            "--edits" => {
                let s = next_arg(args, &mut i, "--edits")?;
                edits = Some(
                    s.parse::<usize>()
                        .map_err(|e| format!("invalid --edits '{}': {}", s, e))?,
                );
            }
            "--out-json" => out_json = Some(next_arg(args, &mut i, "--out-json")?),
            other => return Err(format!("unexpected argument: {}", other)),
        }
        i += 1;
    }

    let n = modules.unwrap_or(1000);
    let k = edits.unwrap_or(50);
    let report = run_benchmark(n, k)?;
    write_optional_json(out_json, &report.to_json_value())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        return Err("missing subcommand".to_string());
    }
    match args[1].as_str() {
        "hash-sbih" => cmd_hash_sbih(&args[2..]),
        "put" => cmd_put(&args[2..]),
        "get" => cmd_get(&args[2..]),
        "plan-build" => cmd_plan_build(&args[2..]),
        "bench" => cmd_bench(&args[2..]),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        other => {
            print_usage();
            Err(format!("unknown subcommand: {}", other))
        }
    }
}

fn main() {
    if let Err(e) = run() {
        eprintln!("error: {}", e);
        process::exit(1);
    }
}
