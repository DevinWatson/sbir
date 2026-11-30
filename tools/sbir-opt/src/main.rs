mod iface;
mod opt;

use std::env;
use std::fs;
use std::process::ExitCode;

use iface::{diff_ifaces, extract_iface, IfaceHeader};
use opt::optimize_sbir;

fn print_usage() {
    eprintln!(
        "Usage:\n  sbir-opt optimize <in.sbir> <out.sbir>\n  sbir-opt iface <in.sbir> <out.sbih.json>\n  sbir-opt iface-diff <old.sbih.json> <new.sbih.json>"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        print_usage();
        return ExitCode::from(2);
    }

    match args[1].as_str() {
        "optimize" => {
            let in_bytes = match fs::read(&args[2]) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error reading {}: {}", args[2], e);
                    return ExitCode::from(2);
                }
            };
            match optimize_sbir(&in_bytes) {
                Ok((out_bytes, stats)) => {
                    if let Err(e) = fs::write(&args[3], &out_bytes) {
                        eprintln!("error writing {}: {}", args[3], e);
                        return ExitCode::from(2);
                    }
                    println!("{}", stats.to_json());
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("optimize failed: {}", e);
                    ExitCode::from(1)
                }
            }
        }
        "iface" => {
            let in_bytes = match fs::read(&args[2]) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error reading {}: {}", args[2], e);
                    return ExitCode::from(2);
                }
            };
            match extract_iface(&in_bytes) {
                Ok(hdr) => {
                    if let Err(e) = fs::write(&args[3], hdr.to_json()) {
                        eprintln!("error writing {}: {}", args[3], e);
                        return ExitCode::from(2);
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("iface failed: {:?}", e);
                    ExitCode::from(1)
                }
            }
        }
        "iface-diff" => {
            let old_str = match fs::read_to_string(&args[2]) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error reading {}: {}", args[2], e);
                    return ExitCode::from(2);
                }
            };
            let new_str = match fs::read_to_string(&args[3]) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error reading {}: {}", args[3], e);
                    return ExitCode::from(2);
                }
            };
            let old_hdr = match IfaceHeader::from_json(&old_str) {
                Ok(h) => h,
                Err(e) => {
                    eprintln!("error parsing {}: {}", args[2], e);
                    return ExitCode::from(2);
                }
            };
            let new_hdr = match IfaceHeader::from_json(&new_str) {
                Ok(h) => h,
                Err(e) => {
                    eprintln!("error parsing {}: {}", args[3], e);
                    return ExitCode::from(2);
                }
            };
            let diff = diff_ifaces(&old_hdr, &new_hdr);
            println!("{}", diff.to_json());
            if diff.compatible {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        _ => {
            print_usage();
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sbir_format::{
        SbirBuilder, SbirView, C_REFL, C_TRANS, DEP_THM, D_DECL, KIND_CONV, KIND_DECL, KIND_TYPING,
        NONE, T_CONV, T_LAM, T_PI, T_SORT,
    };
    use std::path::PathBuf;
    use std::process::Command;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    #[test]
    fn optimize_synthetic_bloated_sbir() {
        let mut b = SbirBuilder::new();
        // Duplicate levels & dead levels
        let l0_a = b.add_level_zero();
        let l0_b = b.add_level_zero();
        let l1_a = b.add_level_succ(l0_a);
        let l1_b = b.add_level_succ(l0_b);
        let _dead_l2 = b.add_level_succ(l1_b);

        // Duplicate & dead nodes
        let s0_a = b.add_sort(l0_a);
        let s0_b = b.add_sort(l0_b);
        let s1_a = b.add_sort(l1_a);
        let s1_b = b.add_sort(l1_b);
        let _dead_nat = b.add_lit_nat_u64(123456789);
        let _dead_nat2 = b.add_lit_nat_u64(987654321);
        let _dead_bs = b.add_lit_bitstring(64, &[0xdeadbeef, 0xcafebabe]);

        // Prop -> Prop
        let pi_ty = b.add_pi(s0_a, s0_b);
        let bv0 = b.add_bvar(0);
        let lam_val = b.add_lam(s0_a, bv0);
        let dep_id = b.add_dep(DEP_THM, 0, 0, pi_ty, lam_val, &[], 0, 0, 0);

        let ctx_id = b.add_ctx(NONE, s0_a, NONE);
        let st_s0_a = b.add_step(KIND_TYPING, T_SORT, 1, NONE, [s0_a, s1_a, 0, 0, 0, 0, 0, 0]);
        let st_s0_b = b.add_step(KIND_TYPING, T_SORT, 1, ctx_id, [s0_b, s1_b, 0, 0, 0, 0, 0, 0]);
        let st_pi = b.add_step(
            KIND_TYPING,
            T_PI,
            2,
            NONE,
            [pi_ty, s1_a, st_s0_a, st_s0_b, 0, 0, 0, 0],
        );

        // Dead steps + redundant C_REFL / C_TRANS chain
        let _dead_refl = b.add_step(KIND_CONV, C_REFL, 1, NONE, [s1_b, s1_b, 0, 0, 0, 0, 0, 0]);
        let refl1 = b.add_step(KIND_CONV, C_REFL, 1, NONE, [pi_ty, pi_ty, 0, 0, 0, 0, 0, 0]);
        let refl2 = b.add_step(KIND_CONV, C_REFL, 2, NONE, [pi_ty, pi_ty, 0, 0, 0, 0, 0, 0]);
        let trans = b.add_step(
            KIND_CONV,
            C_TRANS,
            3,
            NONE,
            [pi_ty, pi_ty, refl1, refl2, 0, 0, 0, 0],
        );

        let bv0 = b.add_bvar(0);
        let st_bv = b.add_step(
            KIND_TYPING,
            2, // T_BVAR
            1,
            ctx_id,
            [bv0, s0_a, 0, 0, 0, 0, 0, 0],
        );
        let st_lam = b.add_step(
            KIND_TYPING,
            T_LAM,
            2,
            NONE,
            [lam_val, pi_ty, st_s0_a, st_bv, 0, 0, 0, 0],
        );
        let st_conv = b.add_step(
            KIND_TYPING,
            T_CONV,
            4,
            NONE,
            [lam_val, pi_ty, st_lam, st_pi, trans, 0, 0, 0],
        );
        let _st_decl = b.add_step(KIND_DECL, D_DECL, 5, NONE, [dep_id, st_pi, st_conv, 0, 0, 0, 0, 0]);

        let raw = b.build();
        let (opt_bytes, stats) = optimize_sbir(&raw).expect("optimize_sbir succeeds");
        assert!(stats.out_bytes < stats.in_bytes, "expected byte savings: {:?}", stats);
        assert!(stats.out_nodes < stats.in_nodes, "expected node reduction: {:?}", stats);
        assert!(stats.out_steps < stats.in_steps, "expected step reduction: {:?}", stats);

        let view = SbirView::parse(&opt_bytes).expect("optimized sbir parses cleanly");
        assert!(view.level_count() <= 2);
        assert_eq!(view.bitstring_count(), 0);
    }

    #[test]
    fn optimize_all_14_certs_and_cross_verify() {
        let root = repo_root();
        let exe_suffix = if cfg!(windows) { ".exe" } else { "" };
        let rust_cli = root.join(format!("checker/target/release/sbir-cli{}", exe_suffix));
        let py_ref = root.join("ref-checker/sbir_ref.py");
        let c99_cli = root.join(format!("checker/sbir-c99/build/sbir_micro_gcc{}", exe_suffix));

        let mut certs = Vec::new();
        for dir in ["fixtures", "lean_out", "lean_lower_out"] {
            let d = root.join(dir);
            if !d.is_dir() {
                // Fresh checkout before fixture generation: skip external corpus cross-check gracefully.
                return;
            }
            for entry in fs::read_dir(&d).expect("read dir") {
                let p = entry.unwrap().path();
                if p.extension().and_then(|e| e.to_str()) == Some("sbir") {
                    certs.push(p);
                }
            }
        }
        if !rust_cli.is_file() || !c99_cli.is_file() {
            return;
        }
        certs.sort();
        assert_eq!(certs.len(), 14, "expected 14 .sbir certs, found {:?}", certs);

        let tmp_dir = env::temp_dir().join("sbir_opt_test_certs");
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();

        for cert in &certs {
            let bytes = fs::read(cert).unwrap();
            let (opt_bytes, stats) = optimize_sbir(&bytes)
                .unwrap_or_else(|e| panic!("optimize failed on {:?}: {}", cert, e));
            assert!(
                stats.out_bytes <= stats.in_bytes,
                "optimized {:?} grew: {:?}",
                cert,
                stats
            );

            let out_path = tmp_dir.join(cert.file_name().unwrap());
            fs::write(&out_path, &opt_bytes).unwrap();

            // Compare verdicts on orig vs opt across Rust, Python, C99
            let orig_rust = Command::new(&rust_cli)
                .args(["verify", cert.to_str().unwrap()])
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            let opt_rust = Command::new(&rust_cli)
                .args(["verify", out_path.to_str().unwrap()])
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            assert_eq!(orig_rust, opt_rust, "Rust verdict mismatch on {:?}", cert);

            let orig_py = Command::new("python")
                .args([py_ref.to_str().unwrap(), cert.to_str().unwrap()])
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            let opt_py = Command::new("python")
                .args([py_ref.to_str().unwrap(), out_path.to_str().unwrap()])
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            assert_eq!(orig_py, opt_py, "Python verdict mismatch on {:?}", cert);

            let orig_c99 = Command::new(&c99_cli)
                .arg(cert.to_str().unwrap())
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            let opt_c99 = Command::new(&c99_cli)
                .arg(out_path.to_str().unwrap())
                .output()
                .unwrap()
                .status
                .code()
                .unwrap();
            assert_eq!(orig_c99, opt_c99, "C99 verdict mismatch on {:?}", cert);
        }

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn iface_alpha_invariance_and_diff() {
        let root = repo_root();
        let prop_a_path = root.join("lean_lower_out/propIdA.sbir");
        if !prop_a_path.is_file() {
            // Fresh checkout fallback: test iface round-trip & diff on synthetic certs.
            let b1 = sbir_format::SbirBuilder::new().build();
            let mut b2_builder = sbir_format::SbirBuilder::new();
            let lv0 = b2_builder.add_level_zero();
            let s0 = b2_builder.add_sort(lv0);
            b2_builder.add_dep(0, 0, 0, s0, s0, &[], 0, 0, 0);
            let b2 = b2_builder.build();
            let i1 = extract_iface(&b1).unwrap();
            let i2 = extract_iface(&b2).unwrap();
            assert_eq!(i1, IfaceHeader::from_json(&i1.to_json()).unwrap());
            assert!(diff_ifaces(&i1, &i1).compatible);
            assert!(!diff_ifaces(&i2, &i1).compatible);
            return;
        }
        let prop_a = fs::read(&prop_a_path).unwrap();
        let prop_b = fs::read(root.join("lean_lower_out/propIdB.sbir")).unwrap();
        let imp_a = fs::read(root.join("lean_lower_out/impTransA.sbir")).unwrap();

        let iface_a = extract_iface(&prop_a).unwrap();
        let iface_b = extract_iface(&prop_b).unwrap();
        let iface_imp = extract_iface(&imp_a).unwrap();

        // Round-trip JSON
        let rt_a = IfaceHeader::from_json(&iface_a.to_json()).unwrap();
        assert_eq!(iface_a, rt_a);

        // propIdA vs propIdB: alpha-invariant!
        let diff_ab = diff_ifaces(&iface_a, &iface_b);
        assert!(diff_ab.compatible, "propIdA vs propIdB should be compatible: {:?}", diff_ab);

        // propIdA vs impTransA: breaking signature change!
        let diff_ai = diff_ifaces(&iface_a, &iface_imp);
        assert!(!diff_ai.compatible, "propIdA vs impTransA should be incompatible");
        assert!(!diff_ai.missing.is_empty());
    }
}
