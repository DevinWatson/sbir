//! Comprehensive positive & adversarial test suite for SBIR v2 kernel rules.
//! Covers:
//! - Wire format v2 gating & strict v1 backward-compatibility isolation
//! - C_ETA_FUN (function eta-equivalence + untyped/unshifted adversarial cases)
//! - C_ETA_STRUCT (1-ctor non-Prop structure eta + Prop/2-ctor adversarial cases)
//! - W_DELTA_LOCAL (let-binding unfolding + lambda-bound var adversarial case)
//! - C_CONST_EQ (universe-level congruence + unequal universe adversarial case)
//! - BUILTIN_NAT inductive bridge (W_NAT_ZERO, W_NAT_SUCC, W_IOTA_NAT, Bool BEQ/BLE)
//! - Prop-structure W_PROJ_RED & C_CONG_PROJ under T_PROJ_PROOF (plus Exists Type leak block)

#[cfg(test)]
mod tests {
    use sbir_core::{check_bytes, RejectReason, Verdict};
    use sbir_format::*;

    fn assert_accept(bytes: &[u8], label: &str) {
        match check_bytes(bytes) {
            Verdict::Accept(_) => {}
            other => panic!("expected Accept for {}, got {:?}", label, other),
        }
    }

    fn assert_reject(bytes: &[u8], expected: RejectReason, label: &str) {
        match check_bytes(bytes) {
            Verdict::Reject { reason, .. } if reason == expected => {}
            other => panic!(
                "expected Reject({:?}) for {}, got {:?}",
                expected, label, other
            ),
        }
    }

    #[test]
    fn v2_version_isolation_rejects_v2_flags_builtins_and_rules_in_v1() {
        // 1. v2 flags in v1 header -> InvalidHeaderFlags
        let mut b_flags = SbirBuilder::new();
        b_flags.flags = HEADER_FLAG_HAS_V2_BUILTINS;
        assert_reject(
            &b_flags.build(),
            RejectReason::Format(FormatError::InvalidHeaderFlags),
            "v2 header flag in v1",
        );

        // 2. v2 builtins in v1 -> BadDecl
        let mut b_builtin = SbirBuilder::new();
        let l0 = b_builtin.add_level_zero();
        let l1 = b_builtin.add_level_succ(l0);
        let type1 = b_builtin.add_sort(l1);
        b_builtin.add_dep(
            DEP_AXIOM,
            DEP_FLAG_BUILTIN,
            0,
            type1,
            NONE,
            &[],
            BUILTIN_BOOL,
            0,
            0,
        );
        assert_reject(&b_builtin.build(), RejectReason::BadDecl, "v2 builtin in v1");

        // 3. v2 rules in v1 -> UnknownRule
        for &(kind, rule) in &[
            (KIND_CONV, C_ETA_FUN),
            (KIND_CONV, C_ETA_STRUCT),
            (KIND_CONV, C_CONST_EQ),
            (KIND_WHNF, W_NAT_ZERO),
            (KIND_WHNF, W_NAT_SUCC),
            (KIND_WHNF, W_IOTA_NAT),
            (KIND_WHNF, W_DELTA_LOCAL),
        ] {
            let mut b = SbirBuilder::new();
            let lv0 = b.add_level_zero();
            let s0 = b.add_sort(lv0);
            b.add_step(kind, rule, 0, NONE, [s0, s0, NONE, NONE, NONE, NONE, NONE, NONE]);
            assert_reject(&b.build(), RejectReason::UnknownRule, "v2 rule in v1");
        }
    }

    #[test]
    fn v2_c_eta_fun_positive_and_adversarial() {
        let build = |untyped: bool, unshifted: bool, symmetric: bool| {
            let mut b = SbirBuilder::new_v2();
            b.flags = HEADER_FLAG_HAS_V2_BUILTINS;
            let l0 = b.add_level_zero();
            let l1 = b.add_level_succ(l0);
            let type1 = b.add_sort(l1);

            let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, type1, NONE, &[], BUILTIN_NAT, 0, 0);
            let nat = b.add_const(dep_nat, &[]);
            let nat_to_nat = b.add_pi(nat, nat);
            let dep_f = b.add_dep(DEP_AXIOM, 0, 0, nat_to_nat, NONE, &[], 0, 0, 0);
            let f = b.add_const(dep_f, &[]);

            let ctx0 = b.add_ctx(NONE, nat, NONE);
            let ctx_g = b.add_ctx(NONE, nat_to_nat, NONE);
            let ctx_gx = b.add_ctx(ctx_g, nat, NONE);

            let bvar0 = b.add_bvar(0);
            let (fn_node, body_fn, eval_ctx, body_ctx) = if unshifted {
                (bvar0, bvar0, ctx_g, ctx_gx)
            } else {
                (f, f, NONE, ctx0)
            };
            let app_fb0 = b.add_app(body_fn, bvar0);
            let eta_lam = b.add_lam(nat, app_fb0);

            let t_fn = if unshifted {
                b.add_step(KIND_TYPING, T_BVAR, 0, eval_ctx, [fn_node, nat_to_nat, NONE, NONE, NONE, NONE, NONE, NONE])
            } else {
                b.add_step(KIND_TYPING, T_CONST, 0, eval_ctx, [fn_node, nat_to_nat, NONE, NONE, NONE, NONE, NONE, NONE])
            };
            let t_b0 = b.add_step(KIND_TYPING, T_BVAR, 0, body_ctx, [bvar0, nat, NONE, NONE, NONE, NONE, NONE, NONE]);
            let t_body_fn = if unshifted {
                b.add_step(KIND_TYPING, T_BVAR, 0, body_ctx, [body_fn, nat_to_nat, NONE, NONE, NONE, NONE, NONE, NONE])
            } else {
                b.add_step(KIND_TYPING, T_CONST, 0, body_ctx, [body_fn, nat_to_nat, NONE, NONE, NONE, NONE, NONE, NONE])
            };
            let t_app_sub = b.add_step(KIND_SUBST, S_INST, 0, body_ctx, [nat, bvar0, nat, NONE, NONE, NONE, NONE, NONE]);
            let t_app = b.add_step(KIND_TYPING, T_APP, 1, body_ctx, [app_fb0, nat, t_body_fn, t_b0, t_app_sub, NONE, NONE, NONE]);
            let t_nat = b.add_step(KIND_TYPING, T_CONST, 0, eval_ctx, [nat, type1, NONE, NONE, NONE, NONE, NONE, NONE]);
            let t_lam = b.add_step(KIND_TYPING, T_LAM, 2, eval_ctx, [eta_lam, nat_to_nat, t_nat, t_app, NONE, NONE, NONE, NONE]);

            let (lhs, rhs, tl, tr) = if symmetric {
                (fn_node, eta_lam, t_fn, t_lam)
            } else {
                (eta_lam, fn_node, t_lam, t_fn)
            };
            let tr_used = if untyped { NONE } else { tr };
            b.add_step(KIND_CONV, C_ETA_FUN, 3, eval_ctx, [lhs, rhs, tl, tr_used, NONE, NONE, NONE, NONE]);
            b.build()
        };

        assert_accept(&build(false, false, false), "C_ETA_FUN lam == f");
        assert_accept(&build(false, false, true), "C_ETA_FUN f == lam (symmetric)");
        assert_reject(&build(true, false, false), RejectReason::BadStratumOrder, "C_ETA_FUN untyped premise");
        assert_reject(&build(false, true, false), RejectReason::PremiseMismatch, "C_ETA_FUN unshifted BVar");
    }

    #[test]
    fn v2_c_eta_struct_positive_and_adversarial() {
        // Positive: 1-ctor non-Prop Pair structure (np=0, ni=0, nf=2)
        let mut b = SbirBuilder::new_v2();
        b.flags = HEADER_FLAG_HAS_INDUCTIVE | HEADER_FLAG_HAS_V2_BUILTINS;
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type1 = b.add_sort(l1);

        let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, type1, NONE, &[], BUILTIN_NAT, 0, 0);
        let nat = b.add_const(dep_nat, &[]);

        let ind_id = 1u32;
        let ctor_id = 2u32;
        b.add_dep(DEP_INDUCTIVE, 0, 0, type1, NONE, &[ctor_id], 0, 0, 1);
        let pair_ty = b.add_const(ind_id, &[]);

        let pi_nat_pair = b.add_pi(nat, pair_ty);
        let ctor_ty = b.add_pi(nat, pi_nat_pair);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], ind_id, 0, 2);

        let u0 = b.add_level_param(0);
        let su0 = b.add_sort(u0);
        let motive_ty = b.add_pi(pair_ty, su0);
        let bv0 = b.add_bvar(0);
        let bv1 = b.add_bvar(1);
        let bv2 = b.add_bvar(2);
        let c_ctor = b.add_const(ctor_id, &[]);
        let c_app1 = b.add_app(c_ctor, bv1);
        let c_app2 = b.add_app(c_app1, bv0);
        let m_app = b.add_app(bv2, c_app2);
        let minor_inner = b.add_pi(nat, m_app);
        let minor_ty = b.add_pi(nat, minor_inner);
        let major_app = b.add_app(bv2, bv0);
        let ret_pi = b.add_pi(pair_ty, major_app);
        let minor_ret_pi = b.add_pi(minor_ty, ret_pi);
        let rec_ty = b.add_pi(motive_ty, minor_ret_pi);
        b.add_dep(DEP_REC, 0, 1, rec_ty, NONE, &[1, 1], ind_id, 0, 0);

        let dep_s = b.add_dep(DEP_AXIOM, 0, 0, pair_ty, NONE, &[], 0, 0, 0);
        let s = b.add_const(dep_s, &[]);
        let p0 = b.add_proj(ind_id, 0, s);
        let p1 = b.add_proj(ind_id, 1, s);
        let app1 = b.add_app(c_ctor, p0);
        let ctor_app = b.add_app(app1, p1);

        let t_s = b.add_step(KIND_TYPING, T_CONST, 0, NONE, [s, pair_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        let t_p0 = b.add_step(KIND_TYPING, T_PROJ_TYPE, 1, NONE, [p0, nat, t_s, NONE, NONE, NONE, NONE, NONE]);
        let t_p1 = b.add_step(KIND_TYPING, T_PROJ_TYPE, 1, NONE, [p1, nat, t_s, NONE, NONE, NONE, NONE, NONE]);
        let t_ctor = b.add_step(KIND_TYPING, T_CONST, 0, NONE, [c_ctor, ctor_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        let sub1 = b.add_step(KIND_SUBST, S_INST, 0, NONE, [pi_nat_pair, p0, pi_nat_pair, NONE, NONE, NONE, NONE, NONE]);
        let sub2 = b.add_step(KIND_SUBST, S_INST, 0, NONE, [pair_ty, p1, pair_ty, NONE, NONE, NONE, NONE, NONE]);
        let t_app1 = b.add_step(KIND_TYPING, T_APP, 2, NONE, [app1, pi_nat_pair, t_ctor, t_p0, sub1, NONE, NONE, NONE]);
        let t_app2 = b.add_step(KIND_TYPING, T_APP, 3, NONE, [ctor_app, pair_ty, t_app1, t_p1, sub2, NONE, NONE, NONE]);

        b.add_step(KIND_CONV, C_ETA_STRUCT, 4, NONE, [ctor_app, s, t_app2, t_s, ind_id, NONE, NONE, NONE]);
        assert_accept(&b.build(), "C_ETA_STRUCT on 1-ctor non-Prop Pair");

        // Adversarial 1: C_ETA_STRUCT on Prop structure (And) -> PremiseMismatch
        let mut bp = SbirBuilder::new_v2();
        bp.flags = HEADER_FLAG_HAS_INDUCTIVE;
        let pl0 = bp.add_level_zero();
        let prop = bp.add_sort(pl0);
        bp.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, prop, NONE, &[1], 0, 0, 1);
        let and_ty = bp.add_const(0, &[]);
        bp.add_dep(DEP_CTOR, 0, 0, and_ty, NONE, &[], 0, 0, 0);
        let dep_h = bp.add_dep(DEP_AXIOM, 0, 0, and_ty, NONE, &[], 0, 0, 0);
        let h = bp.add_const(dep_h, &[]);
        let mk = bp.add_const(1, &[]);
        let th = bp.add_step(KIND_TYPING, T_CONST, 0, NONE, [h, and_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        let tmk = bp.add_step(KIND_TYPING, T_CONST, 0, NONE, [mk, and_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        bp.add_step(KIND_CONV, C_ETA_STRUCT, 1, NONE, [mk, h, tmk, th, 0, NONE, NONE, NONE]);
        assert_reject(&bp.build(), RejectReason::PremiseMismatch, "C_ETA_STRUCT on Prop structure");

        // Adversarial 2: C_ETA_STRUCT on 2-ctor inductive -> PremiseMismatch
        let mut b2 = SbirBuilder::new_v2();
        b2.flags = HEADER_FLAG_HAS_INDUCTIVE;
        let bl0 = b2.add_level_zero();
        let bl1 = b2.add_level_succ(bl0);
        let bt1 = b2.add_sort(bl1);
        b2.add_dep(DEP_INDUCTIVE, 0, 0, bt1, NONE, &[1, 2], 0, 0, 2);
        let bool_ty = b2.add_const(0, &[]);
        b2.add_dep(DEP_CTOR, 0, 0, bool_ty, NONE, &[], 0, 0, 0);
        b2.add_dep(DEP_CTOR, 0, 0, bool_ty, NONE, &[], 0, 1, 0);
        let bu0 = b2.add_level_param(0);
        let bsu0 = b2.add_sort(bu0);
        let bmotive_ty = b2.add_pi(bool_ty, bsu0);
        let bbv0 = b2.add_bvar(0);
        let bbv1 = b2.add_bvar(1);
        let bbv3 = b2.add_bvar(3);
        let bc0_const = b2.add_const(1, &[]);
        let bc1_const = b2.add_const(2, &[]);
        let bc0_app = b2.add_app(bbv0, bc0_const);
        let bc1_app = b2.add_app(bbv1, bc1_const);
        let bmaj_app = b2.add_app(bbv3, bbv0);
        let bret_pi = b2.add_pi(bool_ty, bmaj_app);
        let bmin1_pi = b2.add_pi(bc1_app, bret_pi);
        let bmin0_pi = b2.add_pi(bc0_app, bmin1_pi);
        let brec_ty = b2.add_pi(bmotive_ty, bmin0_pi);
        b2.add_dep(DEP_REC, 0, 1, brec_ty, NONE, &[2, 1], 0, 0, 0);
        let dep_bv = b2.add_dep(DEP_AXIOM, 0, 0, bool_ty, NONE, &[], 0, 0, 0);
        let bv = b2.add_const(dep_bv, &[]);
        let c0 = b2.add_const(1, &[]);
        let tbv = b2.add_step(KIND_TYPING, T_CONST, 0, NONE, [bv, bool_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        let tc0 = b2.add_step(KIND_TYPING, T_CONST, 0, NONE, [c0, bool_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        b2.add_step(KIND_CONV, C_ETA_STRUCT, 1, NONE, [c0, bv, tc0, tbv, 0, NONE, NONE, NONE]);
        assert_reject(&b2.build(), RejectReason::PremiseMismatch, "C_ETA_STRUCT on 2-ctor inductive");
    }

    #[test]
    fn v2_w_delta_local_positive_and_adversarial() {
        let mut b = SbirBuilder::new_v2();
        b.flags = HEADER_FLAG_HAS_V2_BUILTINS;
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type1 = b.add_sort(l1);
        let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, type1, NONE, &[], BUILTIN_NAT, 0, 0);
        let nat = b.add_const(dep_nat, &[]);
        let n42 = b.add_lit_nat_u64(42);

        let c0 = b.add_ctx(NONE, nat, NONE);
        let c1 = b.add_ctx(c0, nat, n42);
        let c2 = b.add_ctx(c1, nat, NONE);

        let bv1 = b.add_bvar(1);
        b.add_step(KIND_WHNF, W_DELTA_LOCAL, 0, c2, [bv1, n42, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_accept(&b.build(), "W_DELTA_LOCAL on let-bound context entry");

        let mut b_bad = SbirBuilder::new_v2();
        let bl0 = b_bad.add_level_zero();
        let bl1 = b_bad.add_level_succ(bl0);
        let bt1 = b_bad.add_sort(bl1);
        let dnat = b_bad.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bt1, NONE, &[], BUILTIN_NAT, 0, 0);
        let bnat = b_bad.add_const(dnat, &[]);
        let bn42 = b_bad.add_lit_nat_u64(42);
        let bc0 = b_bad.add_ctx(NONE, bnat, NONE);
        let bv0 = b_bad.add_bvar(0);
        b_bad.add_step(KIND_WHNF, W_DELTA_LOCAL, 0, bc0, [bv0, bn42, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b_bad.build(), RejectReason::PremiseMismatch, "W_DELTA_LOCAL on lambda-bound BVar");
    }

    #[test]
    fn v2_c_const_eq_positive_and_adversarial() {
        let mut b = SbirBuilder::new_v2();
        let u0 = b.add_level_param(0);
        let u1 = b.add_level_param(1);
        let im1 = b.add_level_imax(u0, u1);
        let im_inner = b.add_level_imax(u1, u0);
        let im2 = b.add_level_imax(im_inner, u1);

        let s0 = b.add_sort(u0);
        let dep_c = b.add_dep(DEP_AXIOM, 0, 2, s0, NONE, &[], 0, 0, 0);
        let c_a = b.add_const(dep_c, &[im1, u0]);
        let c_b = b.add_const(dep_c, &[im2, u0]);

        b.add_step(KIND_CONV, C_CONST_EQ, 0, NONE, [c_a, c_b, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_accept(&b.build(), "C_CONST_EQ with equivalent universe levels");

        let mut b_bad = SbirBuilder::new_v2();
        let bu0 = b_bad.add_level_param(0);
        let bu1 = b_bad.add_level_param(1);
        let bim1 = b_bad.add_level_imax(bu0, bu1);
        let bmx = b_bad.add_level_max(bu0, bu1);
        let bs0 = b_bad.add_sort(bu0);
        let bdep = b_bad.add_dep(DEP_AXIOM, 0, 2, bs0, NONE, &[], 0, 0, 0);
        let bc_a = b_bad.add_const(bdep, &[bim1, bu0]);
        let bc_bad = b_bad.add_const(bdep, &[bmx, bu0]);
        b_bad.add_step(KIND_CONV, C_CONST_EQ, 0, NONE, [bc_a, bc_bad, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b_bad.build(), RejectReason::LevelMismatch, "C_CONST_EQ with unequal universe levels");
    }

    #[test]
    fn v2_builtin_nat_bridge_and_bool_beq_ble() {
        let mut b = SbirBuilder::new_v2();
        b.flags = HEADER_FLAG_HAS_V2_BUILTINS;
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type1 = b.add_sort(l1);

        let d_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, type1, NONE, &[], BUILTIN_NAT, 0, 0);
        let nat = b.add_const(d_nat, &[]);
        let d_bool = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, type1, NONE, &[], BUILTIN_BOOL, 0, 0);
        let bool_ty = b.add_const(d_bool, &[]);
        let d_false = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bool_ty, NONE, &[], BUILTIN_BOOL_FALSE, 0, 0);
        let d_true = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bool_ty, NONE, &[], BUILTIN_BOOL_TRUE, 0, 0);
        let d_zero = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, nat, NONE, &[], BUILTIN_NAT_ZERO, 0, 0);
        let nat_to_nat = b.add_pi(nat, nat);
        let d_succ = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, nat_to_nat, NONE, &[], BUILTIN_NAT_SUCC, 0, 0);

        let nat_bool = b.add_pi(nat, bool_ty);
        let nat_nat_bool = b.add_pi(nat, nat_bool);
        let d_beq = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, nat_nat_bool, NONE, &[], BUILTIN_NAT_OP_BASE + NAT_OP_BEQ, 0, 0);
        let d_ble = b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, nat_nat_bool, NONE, &[], BUILTIN_NAT_OP_BASE + NAT_OP_BLE, 0, 0);

        let n0 = b.add_lit_nat_u64(0);
        let n41 = b.add_lit_nat_u64(41);
        let n42 = b.add_lit_nat_u64(42);
        let b_false = b.add_const(d_false, &[]);
        let b_true = b.add_const(d_true, &[]);
        let c_zero = b.add_const(d_zero, &[]);
        let c_succ = b.add_const(d_succ, &[]);
        let c_succ_41 = b.add_app(c_succ, n41);

        b.add_step(KIND_WHNF, W_NAT_ZERO, 0, NONE, [c_zero, n0, NONE, NONE, NONE, NONE, NONE, NONE]);
        b.add_step(KIND_WHNF, W_NAT_SUCC, 0, NONE, [c_succ_41, n42, NONE, NONE, NONE, NONE, NONE, NONE]);

        let c_beq = b.add_const(d_beq, &[]);
        let c_ble = b.add_const(d_ble, &[]);
        let beq1 = b.add_app(c_beq, n42);
        let beq_app = b.add_app(beq1, n42);
        let ble1 = b.add_app(c_ble, n42);
        let ble_app = b.add_app(ble1, n41);
        b.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [beq_app, b_true, NAT_OP_BEQ, NONE, NONE, NONE, NONE, NONE]);
        b.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [ble_app, b_false, NAT_OP_BLE, NONE, NONE, NONE, NONE, NONE]);

        assert_accept(&b.build(), "v2 BUILTIN_NAT bridge + Bool BEQ/BLE");

        let mut b_bad = SbirBuilder::new_v2();
        b_bad.flags = HEADER_FLAG_HAS_V2_BUILTINS;
        let bl0 = b_bad.add_level_zero();
        let bl1 = b_bad.add_level_succ(bl0);
        let bt1 = b_bad.add_sort(bl1);
        let bd_nat = b_bad.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bt1, NONE, &[], BUILTIN_NAT, 0, 0);
        let bnat = b_bad.add_const(bd_nat, &[]);
        let bd_bool = b_bad.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bt1, NONE, &[], BUILTIN_BOOL, 0, 0);
        let bbool = b_bad.add_const(bd_bool, &[]);
        let bn_bool = b_bad.add_pi(bnat, bbool);
        let bnn_bool = b_bad.add_pi(bnat, bn_bool);
        let bd_beq = b_bad.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bnn_bool, NONE, &[], BUILTIN_NAT_OP_BASE + NAT_OP_BEQ, 0, 0);
        let bn1 = b_bad.add_lit_nat_u64(1);
        let bc_beq = b_bad.add_const(bd_beq, &[]);
        let b_beq1 = b_bad.add_app(bc_beq, bn1);
        let b_beq_app = b_bad.add_app(b_beq1, bn1);
        b_bad.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [b_beq_app, bn1, NAT_OP_BEQ, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b_bad.build(), RejectReason::PremiseMismatch, "v2 BEQ returning LitNat(1)");
    }

    #[test]
    fn v2_prop_struct_proj_red_and_cong_proj() {
        let mut b = SbirBuilder::new_v2();
        b.flags = HEADER_FLAG_HAS_INDUCTIVE;
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);

        let dep_p = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let p = b.add_const(dep_p, &[]);

        let ind_id = 1u32;
        let ctor_id = 2u32;
        b.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, prop, NONE, &[ctor_id], 0, 0, 1);
        let box_ty = b.add_const(ind_id, &[]);
        let ctor_ty = b.add_pi(p, box_ty);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], ind_id, 0, 1);

        let dep_hp = b.add_dep(DEP_AXIOM, 0, 0, p, NONE, &[], 0, 0, 0);
        let hp = b.add_const(dep_hp, &[]);
        let c_ctor = b.add_const(ctor_id, &[]);
        let ctor_app = b.add_app(c_ctor, hp);
        let proj0 = b.add_proj(ind_id, 0, ctor_app);

        let t_p = b.add_step(KIND_TYPING, T_CONST, 0, NONE, [p, prop, NONE, NONE, NONE, NONE, NONE, NONE]);
        let t_hp = b.add_step(KIND_TYPING, T_CONST, 0, NONE, [hp, p, NONE, NONE, NONE, NONE, NONE, NONE]);
        let t_ctor = b.add_step(KIND_TYPING, T_CONST, 0, NONE, [c_ctor, ctor_ty, NONE, NONE, NONE, NONE, NONE, NONE]);
        let sub_box = b.add_step(KIND_SUBST, S_INST, 0, NONE, [box_ty, hp, box_ty, NONE, NONE, NONE, NONE, NONE]);
        let t_ctor_app = b.add_step(KIND_TYPING, T_APP, 1, NONE, [ctor_app, box_ty, t_ctor, t_hp, sub_box, NONE, NONE, NONE]);
        let t_proj = b.add_step(KIND_TYPING, T_PROJ_PROOF, 2, NONE, [proj0, p, t_ctor_app, t_p, 0, 0, NONE, NONE]);

        b.add_step(KIND_WHNF, W_PROJ_RED, 3, NONE, [proj0, hp, t_proj, NONE, NONE, NONE, NONE, NONE]);
        let c_refl = b.add_step(KIND_CONV, C_REFL, 0, NONE, [ctor_app, ctor_app, NONE, NONE, NONE, NONE, NONE, NONE]);
        b.add_step(KIND_CONV, C_CONG_PROJ, 3, NONE, [proj0, proj0, c_refl, t_proj, NONE, NONE, NONE, NONE]);
        assert_accept(&b.build(), "v2 Prop-struct W_PROJ_RED & C_CONG_PROJ with T_PROJ_PROOF");

        let mut b_leak = SbirBuilder::new_v2();
        b_leak.flags = HEADER_FLAG_HAS_INDUCTIVE;
        let bl0 = b_leak.add_level_zero();
        let bl1 = b_leak.add_level_succ(bl0);
        let bprop = b_leak.add_sort(bl0);
        let bt1 = b_leak.add_sort(bl1);
        let bd_nat = b_leak.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, bt1, NONE, &[], BUILTIN_NAT, 0, 0);
        let bnat = b_leak.add_const(bd_nat, &[]);
        b_leak.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, bprop, NONE, &[2], 0, 0, 1);
        let ex_ty = b_leak.add_const(1, &[]);
        let ex_ctor_ty = b_leak.add_pi(bnat, ex_ty);
        b_leak.add_dep(DEP_CTOR, 0, 0, ex_ctor_ty, NONE, &[], 1, 0, 1);
        let bn42 = b_leak.add_lit_nat_u64(42);
        let ex_ctor = b_leak.add_const(2, &[]);
        let ex_app = b_leak.add_app(ex_ctor, bn42);
        let ex_proj0 = b_leak.add_proj(1, 0, ex_app);
        b_leak.add_step(KIND_WHNF, W_PROJ_RED, 0, NONE, [ex_proj0, bn42, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b_leak.build(), RejectReason::PropProjectionLeak, "v2 Prop-struct W_PROJ_RED without T_PROJ_PROOF");
    }
}
