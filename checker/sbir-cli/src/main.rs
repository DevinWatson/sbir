#![forbid(unsafe_code)]

#[allow(dead_code)]
mod arena_compress;
mod arena_kernel;
mod arena_ndjson;
mod lrat;

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::process;

use sbir_core::{check_bytes, RejectReason, Verdict};
use sbir_format::*;

use arena_ndjson::{check_lean4export_ndjson_opts, parse_json, ArenaOptions};

fn hex32(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn lookup_view_hint(view_path: Option<&str>, loc: u32) -> Option<String> {
    let path = view_path?;
    let text = fs::read_to_string(path).ok()?;
    let j = parse_json(&text).ok()?;
    let key = loc.to_string();
    if let Some(step_hint) = j.get("steps").and_then(|s| s.get(&key)).and_then(|v| v.as_str()) {
        return Some(format!("step[{}]: {}", loc, step_hint));
    }
    if let Some(dep_name) = j.get("deps").and_then(|d| d.get(&key)).and_then(|v| v.as_str()) {
        return Some(format!("dep[{}]: {}", loc, dep_name));
    }
    None
}

fn print_receipt_json(v: &Verdict, view_path: Option<&str>, note: Option<&str>) {
    match v {
        Verdict::Accept(r) => {
            let mut assump_items: Vec<&str> = Vec::new();
            if r.uses_e_eval_v1 {
                assump_items.push("\"E_EVAL_V1\"");
            }
            if r.uses_builtins_v1 {
                assump_items.push("\"BUILTINS_V1\"");
            }
            if r.uses_axioms {
                assump_items.push("\"AXIOM_V1\"");
            }
            if r.uses_opaque {
                assump_items.push("\"OPAQUE_V1\"");
            }
            let assumptions = format!("[{}]", assump_items.join(","));
            let extra = match note {
                Some(n) => format!(",\"note\":\"{}\"", n.replace('"', "\\\"")),
                None => String::new(),
            };
            println!(
                "{{\"status\":\"ACCEPT\",\"arena_exit_code\":0,\"core_merkle_root\":\"{}\",\"decl_digest\":\"{}\",\"steps_checked\":{},\"inductives_checked\":{},\"eval_steps_checked\":{},\"assumptions\":{}{}}}",
                hex32(&r.core_merkle_root),
                hex32(&r.decl_digest),
                r.steps_checked,
                r.inductives_checked,
                r.eval_steps_checked,
                assumptions,
                extra
            );
        }
        Verdict::Reject { reason, loc } => {
            let diag = lookup_view_hint(view_path, *loc)
                .or_else(|| note.map(|s| s.to_string()))
                .map(|d| format!(",\"diagnostic_view\":\"{}\"", d.replace('"', "\\\"")))
                .unwrap_or_default();
            println!(
                "{{\"status\":\"REJECT\",\"arena_exit_code\":1,\"reason\":\"{:?}\",\"loc\":{}{}}}",
                reason, loc, diag
            );
        }
        Verdict::Inconclusive { reason, loc } => {
            let diag = lookup_view_hint(view_path, *loc)
                .or_else(|| note.map(|s| s.to_string()))
                .map(|d| format!(",\"diagnostic_view\":\"{}\"", d.replace('"', "\\\"")))
                .unwrap_or_default();
            println!(
                "{{\"status\":\"INCONCLUSIVE\",\"arena_exit_code\":2,\"reason\":\"{:?}\",\"loc\":{}{}}}",
                reason, loc, diag
            );
        }
    }
}

/// Emit canonical positive & negative `.sbir` test fixtures for independent cross-checker replay.
fn emit_fixtures(dir: &str) -> io::Result<()> {
    fs::create_dir_all(dir)?;

    // 1. Valid 256-bit BitString CLMUL + XOR + EQ certificate
    {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let bs_a = b.add_bitstring(256, &[0x57, 0, 0, 0, 0, 0, 0, 0]);
        let bs_b = b.add_bitstring(256, &[0x83, 0, 0, 0, 0, 0, 0, 0]);
        let bs_exp = b.add_bitstring(256, &[0x2b79, 0, 0, 0, 0, 0, 0, 0]);
        // Errata 2: E_EVAL's lhs is the same literal as its rhs (the VM result).
        let n_lhs = b.add_lit_nat_u64(1);
        let n_rhs_true = b.add_lit_nat_u64(1);

        b.add_vm_instr(VM_LOAD_BS, 0, bs_a, 0);
        b.add_vm_instr(VM_LOAD_BS, 1, bs_b, 0);
        b.add_vm_instr(VM_BV_CLMUL, 2, 0, 1);
        b.add_vm_instr(VM_LOAD_BS, 3, bs_exp, 0);
        b.add_vm_instr(VM_BV_EQ, 4, 2, 3);

        let e_step = b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_lhs, n_rhs_true, ENGINE_EXACT_VM_V1, 0, 5, 10, NONE, NONE],
        );
        b.add_step(
            KIND_CONV,
            C_EVAL,
            1,
            NONE,
            [n_lhs, n_rhs_true, e_step, NONE, NONE, NONE, NONE, NONE],
        );
        fs::write(format!("{}/accept_bitvec256_clmul.sbir", dir), b.build())?;
    }

    // 2. Valid DyadicBall sqrt(2) enclosure & strict positivity check
    {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let lo: u64 = 6_074_001_000;
        let mid: u64 = lo * 2 + 1;
        let dy_x = b.add_dyadic(0, &[mid as u32, (mid >> 32) as u32], -33, &[1], -33);
        let dy_lo_bound = b.add_dyadic(0, &[(2u32 << 28) - 1], -28, &[], 0);
        let dy_hi_bound = b.add_dyadic(0, &[(2u32 << 28) + 1], -28, &[], 0);
        let n_lhs = b.add_lit_nat_u64(1); // errata 2: lhs == rhs literal
        let n_true = b.add_lit_nat_u64(1);

        b.add_vm_instr(VM_LOAD_DYADIC, 0, dy_x, 0);
        b.add_vm_instr(VM_DY_SQR, 1, 0, 0);
        b.add_vm_instr(VM_LOAD_DYADIC, 2, dy_lo_bound, 0);
        b.add_vm_instr(VM_LOAD_DYADIC, 3, dy_hi_bound, 0);
        b.add_vm_instr(VM_DY_LT, 4, 2, 1);
        b.add_vm_instr(VM_DY_LT, 5, 1, 3);
        b.add_vm_instr(VM_BOOL_AND, 6, 4, 5);

        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_lhs, n_true, ENGINE_EXACT_VM_V1, 0, 7, 16, NONE, NONE],
        );
        fs::write(format!("{}/accept_dyadic_sqrt2.sbir", dir), b.build())?;
    }

    // 3. Reject: forged DyadicBall inequality
    {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let dy_x = b.add_dyadic(0, &[1], 0, &[1], -1);
        let dy_y = b.add_dyadic(0, &[5], -2, &[], 0);
        let n_lhs = b.add_lit_nat_u64(1); // errata 2: lhs == rhs literal
        let n_true = b.add_lit_nat_u64(1);
        b.add_vm_instr(VM_LOAD_DYADIC, 0, dy_x, 0);
        b.add_vm_instr(VM_LOAD_DYADIC, 1, dy_y, 0);
        b.add_vm_instr(VM_DY_LT, 2, 0, 1);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_lhs, n_true, ENGINE_EXACT_VM_V1, 0, 3, 10, NONE, NONE],
        );
        fs::write(format!("{}/reject_dyadic_overlap.sbir", dir), b.build())?;
    }

    // 4. Inconclusive: step budget exceeded by 1
    {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let (o1, l1) = b.add_nat_u64(2);
        let (o2, l2) = b.add_nat_u64(3);
        let n_lhs = b.add_lit_nat_u64(5); // errata 2: lhs == rhs literal
        let n_rhs = b.add_lit_nat_u64(5);
        b.add_vm_instr(VM_LOAD_NAT, 0, o1, l1);
        b.add_vm_instr(VM_LOAD_NAT, 1, o2, l2);
        b.add_vm_instr(VM_INT_ADD, 2, 0, 1);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_lhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 3, 2, NONE, NONE],
        );
        fs::write(format!("{}/inconclusive_budget.sbir", dir), b.build())?;
    }

    Ok(())
}

fn check_auto(buf: &[u8], opts: ArenaOptions) -> (Verdict, Option<String>) {
    if buf.len() >= 8 && buf[0..8] == MAGIC {
        (check_bytes(buf), None)
    } else if buf.len() >= arena_compress::SBIRC_MAGIC.len()
        && &buf[0..8] == arena_compress::SBIRC_MAGIC
    {
        match arena_compress::decode_binary(buf).and_then(|ir| arena_compress::write_ndjson(&ir)) {
            Ok((nd, _)) => {
                let (v, note) = check_lean4export_ndjson_opts(&nd, opts);
                (v, Some(note))
            }
            Err(e) => (
                Verdict::Reject {
                    reason: RejectReason::BadDecl,
                    loc: 0,
                },
                Some(format!("REJECTED .zfc decode: {}", e)),
            ),
        }
    } else if let Ok(text) = std::str::from_utf8(buf) {
        let trimmed = text.trim_start_matches('\u{feff}').trim_start();
        if trimmed.starts_with('{') {
            let (v, note) = check_lean4export_ndjson_opts(trimmed, opts);
            return (v, Some(note));
        }
        (check_bytes(buf), None)
    } else {
        (check_bytes(buf), None)
    }
}

fn cli_flag_val(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .cloned()
}

fn cli_parse_roots(s: &str) -> Vec<String> {
    s.split(',')
        .map(str::trim)
        .filter(|x| !x.is_empty())
        .map(ToString::to_string)
        .collect()
}

fn run_compress_cmd(args: &[String]) -> Result<(), String> {
    let input_path = args.get(2).ok_or("missing input .ndjson path")?;
    let label = cli_flag_val(args, "--label").unwrap_or_else(|| {
        Path::new(input_path)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(input_path)
            .to_string()
    });
    let roots = cli_flag_val(args, "--roots").map(|s| cli_parse_roots(&s));
    let out_dir = cli_flag_val(args, "--out-dir");
    let out_ndjson = cli_flag_val(args, "--out-ndjson");
    let out_bin = cli_flag_val(args, "--out-bin");
    let emit_lean_path = cli_flag_val(args, "--emit-lean");
    let base_import = cli_flag_val(args, "--base-import");
    let json_out = cli_flag_val(args, "--json-out");
    let md_out = cli_flag_val(args, "--md-out");
    let tamper_dir = cli_flag_val(args, "--tamper-dir");

    let text = fs::read_to_string(input_path).map_err(|e| format!("read {}: {}", input_path, e))?;
    let run = arena_compress::compress(&text, roots, arena_compress::P3Opts::default())?;
    if !run.roundtrip_identical {
        return Err("binary roundtrip did not reproduce canonical NDJSON".into());
    }
    for (stage, pres) in &run.preservation {
        if !pres.ok() {
            return Err(format!("preservation failed at {}: {:?}", stage, pres.mismatches));
        }
    }
    if let Some(dir) = &out_dir {
        fs::create_dir_all(dir).map_err(|e| format!("mkdir {}: {}", dir, e))?;
        for (name, nd) in &run.ndjson {
            let p = format!("{}/{}.ndjson", dir, name);
            fs::write(&p, nd).map_err(|e| format!("write {}: {}", p, e))?;
        }
        let bp = format!("{}/pass5.zfc", dir);
        fs::write(&bp, &run.binary).map_err(|e| format!("write {}: {}", bp, e))?;
    }
    if let Some(p) = &out_ndjson {
        if let Some((_, nd)) = run.ndjson.last() {
            fs::write(p, nd).map_err(|e| format!("write {}: {}", p, e))?;
        }
    }
    if let Some(p) = &out_bin {
        fs::write(p, &run.binary).map_err(|e| format!("write {}: {}", p, e))?;
    }
    if let Some(p) = &emit_lean_path {
        let ir5 = arena_compress::decode_binary(&run.binary)?;
        let lean_src = arena_compress::emit_lean(
            &ir5,
            &arena_compress::EmitLeanOpts {
                base_import,
                roots: run.roots.clone(),
                chunk_size: 400,
            },
        )?;
        fs::write(p, lean_src).map_err(|e| format!("write {}: {}", p, e))?;
    }
    if let Some(tdir) = &tamper_dir {
        fs::create_dir_all(tdir).map_err(|e| format!("mkdir {}: {}", tdir, e))?;
        let ir5 = arena_compress::decode_binary(&run.binary)?;
        for (name, tampered) in arena_compress::tamper_variants(&ir5)? {
            let (nd, _) = arena_compress::write_ndjson(&tampered)?;
            let p = format!("{}/{}.ndjson", tdir, name);
            fs::write(&p, nd).map_err(|e| format!("write {}: {}", p, e))?;
        }
    }
    if let Some(p) = &json_out {
        fs::write(p, run.telemetry_json(&label)).map_err(|e| format!("write {}: {}", p, e))?;
    }
    let tmd = run.telemetry_md(&label);
    if let Some(p) = &md_out {
        fs::write(p, &tmd).map_err(|e| format!("write {}: {}", p, e))?;
    }
    println!("{}", tmd);
    Ok(())
}

fn run_emit_lean_cmd(args: &[String]) -> Result<(), String> {
    let in_p = args.get(2).ok_or("missing input .ndjson or .zfc")?;
    let out_p = args.get(3).ok_or("missing output .lean")?;
    let roots = cli_flag_val(args, "--roots")
        .map(|s| cli_parse_roots(&s))
        .unwrap_or_default();
    let base_import = cli_flag_val(args, "--base-import");
    let bytes = fs::read(in_p).map_err(|e| format!("read {}: {}", in_p, e))?;
    let ir = if bytes.len() >= arena_compress::SBIRC_MAGIC.len()
        && &bytes[0..8] == arena_compress::SBIRC_MAGIC
    {
        arena_compress::decode_binary(&bytes)?
    } else {
        let text = String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8", in_p))?;
        arena_compress::parse_ndjson(&text)?
    };
    let lean_src = arena_compress::emit_lean(
        &ir,
        &arena_compress::EmitLeanOpts {
            base_import,
            roots,
            chunk_size: 400,
        },
    )?;
    let nbytes = lean_src.len();
    fs::write(out_p, lean_src).map_err(|e| format!("write {}: {}", out_p, e))?;
    println!(
        "Emitted {} ({} bytes, {} decls, {} exprs)",
        out_p,
        nbytes,
        ir.decls.len(),
        ir.exprs.len()
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  sbir-cli verify <file.sbir | file.zfc | file.ndjson | -> [--view <file.sbview>]\n  sbir-cli --arena [--enable-str-lit] < input\n  sbir-cli verify-lrat <formula.cnf> <proof.lrat> [--chunk-lines <N>]\n  sbir-cli verify-lrat-chunk --mode <start|mid|finish> [--cnf <formula.cnf>] [--in-snap <file>] [--out-snap <file>] <chunk.lrat>\n  sbir-cli verify-cubes <base.cnf> <cubes.txt> <cover.lrat> <leaf_dir>\n  sbir-cli verify-count <formula.cnf> <ddnnf_or_cpog> [--fwd-lrat <file>] [--rev-lrat <file>]\n  sbir-cli compress <in.ndjson> [--roots r1,r2] [--out-dir <dir>] [--out-ndjson <p>] [--out-bin <p>] [--emit-lean <p.lean>] [--base-import <Mod>] [--json-out <p>] [--md-out <p>] [--tamper-dir <dir>]\n  sbir-cli decode <in.zfc> <out.ndjson>\n  sbir-cli emit-lean <in.ndjson|in.zfc> <out.lean> [--roots r1,r2] [--base-import <Mod>]\n  sbir-cli emit-fixtures <out-dir>"
        );
        process::exit(2);
    }

    // Opt-in feature flags (default behaviour is unchanged without them).
    let opts = ArenaOptions {
        enable_str_lit: args.iter().skip(2).any(|a| a == "--enable-str-lit"),
        print_nat_prim_digests: args.iter().skip(2).any(|a| a == "--print-nat-prim-digests"),
    };

    match args[1].as_str() {
        "compress" => {
            let args_owned = args.clone();
            let handle = std::thread::Builder::new()
                .stack_size(256 * 1024 * 1024)
                .spawn(move || run_compress_cmd(&args_owned));
            match handle.map(|h| h.join()) {
                Ok(Ok(Ok(()))) => process::exit(0),
                Ok(Ok(Err(e))) => {
                    eprintln!("compress error: {}", e);
                    process::exit(1);
                }
                _ => {
                    eprintln!("internal error in compress thread");
                    process::exit(2);
                }
            }
        }
        "decode" => {
            let (in_p, out_p) = match (args.get(2), args.get(3)) {
                (Some(a), Some(b)) => (a, b),
                _ => {
                    eprintln!("Usage: sbir-cli decode <in.zfc> <out.ndjson>");
                    process::exit(2);
                }
            };
            let res = fs::read(in_p)
                .map_err(|e| format!("read {}: {}", in_p, e))
                .and_then(|b| arena_compress::decode_binary(&b))
                .and_then(|ir| arena_compress::write_ndjson(&ir))
                .and_then(|(nd, lines)| {
                    fs::write(out_p, &nd).map_err(|e| format!("write {}: {}", out_p, e))?;
                    println!("Decoded {} -> {} ({} lines, {} bytes)", in_p, out_p, lines, nd.len());
                    Ok(())
                });
            if let Err(e) = res {
                eprintln!("decode error: {}", e);
                process::exit(1);
            }
            process::exit(0);
        }
        "emit-lean" => {
            let args_owned = args.clone();
            let handle = std::thread::Builder::new()
                .stack_size(256 * 1024 * 1024)
                .spawn(move || run_emit_lean_cmd(&args_owned));
            match handle.map(|h| h.join()) {
                Ok(Ok(Ok(()))) => process::exit(0),
                Ok(Ok(Err(e))) => {
                    eprintln!("emit-lean error: {}", e);
                    process::exit(1);
                }
                _ => {
                    eprintln!("internal error in emit-lean thread");
                    process::exit(2);
                }
            }
        }
        "emit-fixtures" => {
            let dir = args.get(2).map(|s| s.as_str()).unwrap_or("fixtures");
            if let Err(e) = emit_fixtures(dir) {
                eprintln!("Failed to emit fixtures: {}", e);
                process::exit(1);
            }
            println!("Emitted fixtures to {}", dir);
            process::exit(0);
        }
        "--arena" => {
            let mut buf = Vec::new();
            if io::stdin().read_to_end(&mut buf).is_err() {
                process::exit(1);
            }
            // Deep (but legitimate) terms recurse; give the check a large stack.
            let handle = std::thread::Builder::new()
                .stack_size(1024 * 1024 * 1024)
                .spawn(move || check_auto(&buf, opts));
            let (verdict, note) = match handle.map(|h| h.join()) {
                Ok(Ok(r)) => r,
                _ => {
                    eprintln!("internal error in checker thread");
                    process::exit(2);
                }
            };
            // The arena protocol reads only the exit code; say why on stderr.
            let status = match verdict.arena_exit_code() {
                0 => "ACCEPT",
                1 => "REJECT",
                _ => "DECLINE",
            };
            match &verdict {
                Verdict::Reject { reason, .. } => eprintln!("{} ({:?})", status, reason),
                Verdict::Inconclusive { reason, .. } => eprintln!("{} ({:?})", status, reason),
                Verdict::Accept(_) => eprintln!("{}", status),
            }
            if let Some(n) = note {
                eprintln!("{}", n);
            }
            process::exit(verdict.arena_exit_code());
        }
        "verify-lrat" => {
            let cnf_path = match args.get(2) {
                Some(p) => p,
                None => {
                    eprintln!("Usage: sbir-cli verify-lrat <formula.cnf> <proof.lrat> [--chunk-lines <N>]");
                    process::exit(2);
                }
            };
            let lrat_path = match args.get(3) {
                Some(p) => p,
                None => {
                    eprintln!("Usage: sbir-cli verify-lrat <formula.cnf> <proof.lrat> [--chunk-lines <N>]");
                    process::exit(2);
                }
            };
            let chunk_lines: Option<usize> = match cli_flag_val(&args, "--chunk-lines") {
                Some(val) => match val.parse::<usize>() {
                    Ok(n) if n > 0 => Some(n),
                    _ => {
                        eprintln!("invalid --chunk-lines value: {}", val);
                        process::exit(2);
                    }
                },
                None => None,
            };
            let cnf_bytes = match fs::read(cnf_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read CNF error ({}): {}", cnf_path, e);
                    process::exit(1);
                }
            };
            let lrat_bytes = match fs::read(lrat_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read LRAT error ({}): {}", lrat_path, e);
                    process::exit(1);
                }
            };
            let verdict = match chunk_lines {
                Some(n) => lrat::verify_lrat_chunked(&cnf_bytes, &lrat_bytes, n),
                None => lrat::verify_lrat(&cnf_bytes, &lrat_bytes),
            };
            match verdict {
                lrat::LratVerdict::Accept(r) => {
                    println!(
                        "{{\"status\":\"ACCEPT\",\"exit_code\":0,\"formula_clauses\":{},\"clauses_added\":{},\"deletions_applied\":{},\"rat_steps\":{},\"empty_clause_id\":{},\"cnf_sha256\":\"{}\",\"lrat_sha256\":\"{}\"}}",
                        r.formula_clauses,
                        r.clauses_added,
                        r.deletions_applied,
                        r.rat_steps,
                        r.empty_clause_id,
                        hex32(&r.cnf_sha256),
                        hex32(&r.lrat_sha256),
                    );
                    process::exit(0);
                }
                lrat::LratVerdict::Reject { line, reason } => {
                    println!(
                        "{{\"status\":\"REJECT\",\"exit_code\":1,\"line\":{},\"reason\":\"{}\"}}",
                        line,
                        reason.replace('"', "\\\"")
                    );
                    process::exit(1);
                }
            }
        }
        "verify-lrat-chunk" => {
            let mode_str = match cli_flag_val(&args, "--mode") {
                Some(m) => m,
                None => {
                    eprintln!("Usage: sbir-cli verify-lrat-chunk --mode <start|mid|finish> [--cnf <formula.cnf>] [--in-snap <file>] [--out-snap <file>] <chunk.lrat>");
                    process::exit(2);
                }
            };
            let mode = match mode_str.as_str() {
                "start" => lrat::ChunkMode::Start,
                "mid" => lrat::ChunkMode::Mid,
                "finish" => lrat::ChunkMode::Finish,
                other => {
                    eprintln!("invalid --mode '{}' (expected start|mid|finish)", other);
                    process::exit(2);
                }
            };
            let cnf_path = cli_flag_val(&args, "--cnf");
            let in_snap_path = cli_flag_val(&args, "--in-snap");
            let out_snap_path = cli_flag_val(&args, "--out-snap");
            // Find positional chunk path (skipping flags and their values).
            let mut chunk_path: Option<&str> = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--mode" | "--cnf" | "--in-snap" | "--out-snap" => i += 2,
                    a if a.starts_with("--") => {
                        eprintln!("unknown flag: {}", a);
                        process::exit(2);
                    }
                    a => {
                        chunk_path = Some(a);
                        i += 1;
                    }
                }
            }
            let chunk_path = match chunk_path {
                Some(p) => p,
                None => {
                    eprintln!("missing <chunk.lrat> positional argument");
                    process::exit(2);
                }
            };
            let cnf_bytes = match cnf_path {
                Some(p) => match fs::read(&p) {
                    Ok(b) => Some(b),
                    Err(e) => {
                        eprintln!("read CNF error ({}): {}", p, e);
                        process::exit(1);
                    }
                },
                None => None,
            };
            let in_snap_bytes = match in_snap_path {
                Some(p) => match fs::read(&p) {
                    Ok(b) => Some(b),
                    Err(e) => {
                        eprintln!("read snapshot error ({}): {}", p, e);
                        process::exit(1);
                    }
                },
                None => None,
            };
            let chunk_bytes = match fs::read(chunk_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read LRAT chunk error ({}): {}", chunk_path, e);
                    process::exit(1);
                }
            };
            match lrat::verify_lrat_chunk(
                mode,
                cnf_bytes.as_deref(),
                in_snap_bytes.as_deref(),
                &chunk_bytes,
            ) {
                lrat::ChunkVerdict::Snapshot(snap) => {
                    if let Some(out_p) = out_snap_path {
                        if let Err(e) = fs::write(&out_p, snap.to_bytes()) {
                            eprintln!("write snapshot error ({}): {}", out_p, e);
                            process::exit(1);
                        }
                    }
                    println!(
                        "{{\"status\":\"SNAPSHOT\",\"exit_code\":0,\"chunk_index\":{},\"live_clauses\":{},\"clauses_added\":{},\"deletions_applied\":{},\"compactions\":{},\"state_sha256\":\"{}\"}}",
                        snap.chunk_index,
                        snap.live_clauses.len(),
                        snap.clauses_added,
                        snap.deletions_applied,
                        snap.compactions,
                        hex32(&snap.state_sha256),
                    );
                    process::exit(0);
                }
                lrat::ChunkVerdict::Accept(r) => {
                    println!(
                        "{{\"status\":\"ACCEPT\",\"exit_code\":0,\"formula_clauses\":{},\"clauses_added\":{},\"deletions_applied\":{},\"rat_steps\":{},\"empty_clause_id\":{},\"cnf_sha256\":\"{}\",\"lrat_sha256\":\"{}\"}}",
                        r.formula_clauses,
                        r.clauses_added,
                        r.deletions_applied,
                        r.rat_steps,
                        r.empty_clause_id,
                        hex32(&r.cnf_sha256),
                        hex32(&r.lrat_sha256),
                    );
                    process::exit(0);
                }
                lrat::ChunkVerdict::Reject { line, reason } => {
                    println!(
                        "{{\"status\":\"REJECT\",\"exit_code\":1,\"line\":{},\"reason\":\"{}\"}}",
                        line,
                        reason.replace('"', "\\\"")
                    );
                    process::exit(1);
                }
            }
        }
        "verify-cubes" => {
            let (base_cnf_path, cubes_path, cover_lrat_path, leaf_dir) =
                match (args.get(2), args.get(3), args.get(4), args.get(5)) {
                    (Some(a), Some(b), Some(c), Some(d)) => (a, b, c, d),
                    _ => {
                        eprintln!(
                            "Usage: sbir-cli verify-cubes <base.cnf> <cubes.txt> <cover.lrat> <leaf_dir>"
                        );
                        process::exit(2);
                    }
                };
            let base_cnf_bytes = match fs::read(base_cnf_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read base CNF error ({}): {}", base_cnf_path, e);
                    process::exit(1);
                }
            };
            let cubes_bytes = match fs::read(cubes_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read cubes error ({}): {}", cubes_path, e);
                    process::exit(1);
                }
            };
            let cover_lrat_bytes = match fs::read(cover_lrat_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read cover LRAT error ({}): {}", cover_lrat_path, e);
                    process::exit(1);
                }
            };
            let cubes_text = match std::str::from_utf8(&cubes_bytes) {
                Ok(s) => s,
                Err(_) => {
                    eprintln!("cubes file is not valid UTF-8");
                    process::exit(1);
                }
            };
            let cubes = match lrat::parse_cubes(cubes_text) {
                Ok(c) => c,
                Err(e) => {
                    println!(
                        "{{\"status\":\"REJECT\",\"exit_code\":1,\"stage\":\"cubes\",\"reason\":\"{}\"}}",
                        e.replace('"', "\\\"")
                    );
                    process::exit(1);
                }
            };
            let mut leaf_lrats: Vec<Vec<u8>> = Vec::with_capacity(cubes.len());
            for idx in 1..=cubes.len() {
                let primary = Path::new(leaf_dir).join(format!("leaf_{}.lrat", idx));
                let fallback = Path::new(leaf_dir).join(format!("{}.lrat", idx));
                let chosen = if primary.exists() { primary } else { fallback };
                match fs::read(&chosen) {
                    Ok(b) => leaf_lrats.push(b),
                    Err(e) => {
                        println!(
                            "{{\"status\":\"REJECT\",\"exit_code\":1,\"stage\":\"leaf_{}\",\"reason\":\"missing leaf proof {}: {}\"}}",
                            idx,
                            chosen.display(),
                            e.to_string().replace('"', "\\\"")
                        );
                        process::exit(1);
                    }
                }
            }
            match lrat::verify_cubes(&base_cnf_bytes, &cubes_bytes, &cover_lrat_bytes, &leaf_lrats)
            {
                lrat::CubesVerdict::Accept(r) => {
                    println!(
                        "{{\"status\":\"ACCEPT\",\"exit_code\":0,\"base_clauses\":{},\"cubes_checked\":{},\"cover_empty_clause_id\":{},\"base_cnf_sha256\":\"{}\",\"cubes_sha256\":\"{}\",\"cover_lrat_sha256\":\"{}\"}}",
                        r.base_clauses,
                        r.cubes_checked,
                        r.cover_empty_clause_id,
                        hex32(&r.base_cnf_sha256),
                        hex32(&r.cubes_sha256),
                        hex32(&r.cover_lrat_sha256),
                    );
                    process::exit(0);
                }
                lrat::CubesVerdict::Reject { stage, reason } => {
                    println!(
                        "{{\"status\":\"REJECT\",\"exit_code\":1,\"stage\":\"{}\",\"reason\":\"{}\"}}",
                        stage.replace('"', "\\\""),
                        reason.replace('"', "\\\"")
                    );
                    process::exit(1);
                }
            }
        }
        "verify-count" => {
            let (cnf_path, dag_path) = match (args.get(2), args.get(3)) {
                (Some(a), Some(b)) => (a, b),
                _ => {
                    eprintln!(
                        "Usage: sbir-cli verify-count <formula.cnf> <ddnnf_or_cpog> [--fwd-lrat <file>] [--rev-lrat <file>]"
                    );
                    process::exit(2);
                }
            };
            let fwd_path = cli_flag_val(&args, "--fwd-lrat");
            let rev_path = cli_flag_val(&args, "--rev-lrat");
            let cnf_bytes = match fs::read(cnf_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read CNF error ({}): {}", cnf_path, e);
                    process::exit(1);
                }
            };
            let dag_bytes = match fs::read(dag_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("read DAG error ({}): {}", dag_path, e);
                    process::exit(1);
                }
            };
            let fwd_bytes = match fwd_path {
                Some(p) => match fs::read(&p) {
                    Ok(b) => Some(b),
                    Err(e) => {
                        eprintln!("read fwd LRAT error ({}): {}", p, e);
                        process::exit(1);
                    }
                },
                None => None,
            };
            let rev_bytes = match rev_path {
                Some(p) => match fs::read(&p) {
                    Ok(b) => Some(b),
                    Err(e) => {
                        eprintln!("read rev LRAT error ({}): {}", p, e);
                        process::exit(1);
                    }
                },
                None => None,
            };
            match lrat::verify_count(
                &cnf_bytes,
                &dag_bytes,
                fwd_bytes.as_deref(),
                rev_bytes.as_deref(),
            ) {
                lrat::CountVerdict::Accept(r) => {
                    println!(
                        "{{\"status\":\"ACCEPT\",\"exit_code\":0,\"num_vars\":{},\"formula_clauses\":{},\"dag_nodes\":{},\"root_id\":{},\"model_count\":\"{}\",\"equiv_method\":\"{}\",\"cnf_sha256\":\"{}\",\"dag_sha256\":\"{}\"}}",
                        r.num_vars,
                        r.formula_clauses,
                        r.dag_nodes,
                        r.root_id,
                        r.model_count,
                        r.equiv_method,
                        hex32(&r.cnf_sha256),
                        hex32(&r.dag_sha256),
                    );
                    process::exit(0);
                }
                lrat::CountVerdict::Reject { line, reason } => {
                    println!(
                        "{{\"status\":\"REJECT\",\"exit_code\":1,\"line\":{},\"reason\":\"{}\"}}",
                        line,
                        reason.replace('"', "\\\"")
                    );
                    process::exit(1);
                }
            }
        }
        "verify" => {
            let path = match args.get(2) {
                Some(p) => p,
                None => {
                    eprintln!("Missing path");
                    process::exit(2);
                }
            };
            let mut view_path: Option<&str> = None;
            if let Some(i) = args.iter().position(|a| a == "--view") {
                view_path = args.get(i + 1).map(|s| s.as_str());
            }
            let buf = if path == "-" {
                let mut b = Vec::new();
                if let Err(e) = io::stdin().read_to_end(&mut b) {
                    eprintln!("stdin read error: {}", e);
                    process::exit(1);
                }
                b
            } else {
                match fs::read(path) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("read error ({}): {}", path, e);
                        process::exit(1);
                    }
                }
            };
            let (verdict, note) = check_auto(&buf, opts);
            print_receipt_json(&verdict, view_path, note.as_deref());
            process::exit(verdict.arena_exit_code());
        }
        other => {
            eprintln!("Unknown subcommand: {}", other);
            process::exit(2);
        }
    }
}
