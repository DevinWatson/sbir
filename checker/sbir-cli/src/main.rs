#![forbid(unsafe_code)]

mod arena_kernel;
mod arena_ndjson;

use std::env;
use std::fs;
use std::io::{self, Read};
use std::process;

use sbir_core::{check_bytes, Verdict};
use sbir_format::*;

use arena_ndjson::{check_lean4export_ndjson, parse_json};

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

fn check_auto(buf: &[u8]) -> (Verdict, Option<String>) {
    if buf.len() >= 8 && buf[0..8] == MAGIC {
        (check_bytes(buf), None)
    } else if let Ok(text) = std::str::from_utf8(buf) {
        let trimmed = text.trim_start_matches('\u{feff}').trim_start();
        if trimmed.starts_with('{') {
            let (v, note) = check_lean4export_ndjson(trimmed);
            return (v, Some(note));
        }
        (check_bytes(buf), None)
    } else {
        (check_bytes(buf), None)
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  sbir-cli verify <file.sbir | file.ndjson | -> [--view <file.sbview>]\n  sbir-cli --arena < input\n  sbir-cli emit-fixtures <out-dir>"
        );
        process::exit(2);
    }

    match args[1].as_str() {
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
                .stack_size(256 * 1024 * 1024)
                .spawn(move || check_auto(&buf));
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
        "verify" => {
            let path = match args.get(2) {
                Some(p) => p,
                None => {
                    eprintln!("Missing path");
                    process::exit(2);
                }
            };
            let mut view_path: Option<&str> = None;
            if args.len() >= 5 && args[3] == "--view" {
                view_path = Some(args[4].as_str());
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
            let (verdict, note) = check_auto(&buf);
            print_receipt_json(&verdict, view_path, note.as_deref());
            process::exit(verdict.arena_exit_code());
        }
        other => {
            eprintln!("Unknown subcommand: {}", other);
            process::exit(2);
        }
    }
}
