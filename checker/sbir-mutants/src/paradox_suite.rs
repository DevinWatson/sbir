//! Tier 4 Hostile Paradox, Soundness, Arithmetic Boundary, and Wire-Tampering Suite.
//! Covers 30+ distinct attack classes against `sbir-core`, `sbir-inductive`, and `sbir-format`.

#![forbid(unsafe_code)]

#[cfg(test)]
mod tests {
    use sbir_core::{check_bytes, InconclusiveReason, RejectReason, Verdict};
    use sbir_format::*;
    use sbir_inductive::IndError;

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

    fn assert_reject_any(bytes: &[u8], label: &str) {
        match check_bytes(bytes) {
            Verdict::Reject { .. } => {}
            other => panic!("expected Reject for {}, got {:?}", label, other),
        }
    }

    fn assert_inconclusive(bytes: &[u8], expected: InconclusiveReason, label: &str) {
        match check_bytes(bytes) {
            Verdict::Inconclusive { reason, .. } if reason == expected => {}
            other => panic!(
                "expected Inconclusive({:?}) for {}, got {:?}",
                expected, label, other
            ),
        }
    }

    // =========================================================================
    // A. Logical / Type-Theoretic Paradoxes & Historical Kernel Bugs
    // =========================================================================

    #[test]
    fn paradox_type_in_type_sort0_colon_sort0() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [prop, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b.build(), RejectReason::LevelMismatch, "Sort 0 : Sort 0");
    }

    #[test]
    fn paradox_type_in_type_sort1_colon_sort1() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [type0, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b.build(), RejectReason::LevelMismatch, "Sort 1 : Sort 1");
    }

    #[test]
    fn paradox_sort_param_self_typing() {
        let mut b = SbirBuilder::new();
        let u = b.add_level_param(0);
        let su = b.add_sort(u);
        b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [su, su, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::LevelMismatch,
            "Sort u : Sort u",
        );
    }

    #[test]
    fn paradox_sort_skipped_universe_level() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let l2 = b.add_level_succ(l1);
        let prop = b.add_sort(l0);
        let type1 = b.add_sort(l2);
        b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [prop, type1, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b.build(), RejectReason::LevelMismatch, "Sort 0 : Sort 2");
    }

    #[test]
    fn paradox_girard_hurkens_impredicative_type_pi_forgery() {
        // Attempt `(A : Type 0) -> A : Type 0` (must be `Type 1`, i.e., `imax 2 1 = 2`, NOT `1`)
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let l2 = b.add_level_succ(l1);
        let type0 = b.add_sort(l1);
        let type1 = b.add_sort(l2);
        let bv0 = b.add_bvar(0);
        let pi = b.add_pi(type0, bv0);

        let ctx_a = b.add_ctx(NONE, type0, NONE);
        let t_dom = b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [type0, type1, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_cod = b.add_step(
            KIND_TYPING,
            T_BVAR,
            0,
            ctx_a,
            [bv0, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        // Wait: T_PI checks `t_cod.r[1]` is a Sort, which here is `type0` (`Sort 1`),
        // and `t_dom.r[1]` is `type1` (`Sort 2`). Claiming `pi : type0` (`Sort 1`) fails `imax 2 1 == 1`!
        b.add_step(
            KIND_TYPING,
            T_PI,
            1,
            NONE,
            [pi, type0, t_dom, t_cod, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::LevelMismatch,
            "impredicative Type 0 forgery via T_PI",
        );
    }

    #[test]
    fn imax_u_zero_vs_u_rejected() {
        let mut b = SbirBuilder::new();
        let u = b.add_level_param(0);
        let z = b.add_level_zero();
        let im = b.add_level_imax(u, z);
        let s1 = b.add_sort(im);
        let s2 = b.add_sort(u);
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s1, s2, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        // imax u 0 == 0 != u
        assert_reject(&b.build(), RejectReason::LevelMismatch, "imax u 0 != u");
    }

    #[test]
    fn imax_succ_u_v_vs_succ_v_rejected() {
        let mut b = SbirBuilder::new();
        let u = b.add_level_param(0);
        let v = b.add_level_param(1);
        let su = b.add_level_succ(u);
        let sv = b.add_level_succ(v);
        let im = b.add_level_imax(su, v);
        let s1 = b.add_sort(im);
        let s2 = b.add_sort(sv);
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s1, s2, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::LevelMismatch,
            "imax (succ u) v != succ v",
        );
    }

    #[test]
    fn imax_non_commutative_and_param_mismatch_rejected() {
        let mut b = SbirBuilder::new();
        let u = b.add_level_param(0);
        let v = b.add_level_param(1);
        let uv = b.add_level_imax(u, v);
        let vu = b.add_level_imax(v, u);
        let s1 = b.add_sort(uv);
        let s2 = b.add_sort(vu);
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s1, s2, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b.build(), RejectReason::LevelMismatch, "imax u v != imax v u");

        // Non-equivalent level params
        let mut b2 = SbirBuilder::new();
        let p0 = b2.add_level_param(0);
        let p1 = b2.add_level_param(1);
        let sp0 = b2.add_sort(p0);
        let sp1 = b2.add_sort(p1);
        b2.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [sp0, sp1, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b2.build(), RejectReason::LevelMismatch, "param 0 != param 1");
    }

    #[test]
    fn imax_zero_u_eq_u_and_imax_u_succ_v_eq_max_accepted() {
        let mut b = SbirBuilder::new();
        let z = b.add_level_zero();
        let u = b.add_level_param(0);
        let v = b.add_level_param(1);
        let sv = b.add_level_succ(v);
        let im0 = b.add_level_imax(z, u);
        let ims = b.add_level_imax(u, sv);
        let mxs = b.add_level_max(u, sv);
        let s_im0 = b.add_sort(im0);
        let s_u = b.add_sort(u);
        let s_ims = b.add_sort(ims);
        let s_mxs = b.add_sort(mxs);
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s_im0, s_u, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s_ims, s_mxs, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_accept(&b.build(), "imax 0 u == u and imax u (succ v) == max u (succ v)");
    }

    #[test]
    fn inductive_cantor_double_negative_russell_rejected() {
        // `ind Bad : Type | mk : ((Bad -> Prop) -> Prop) -> Bad`
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        let dep_bad = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[1], 0, 0, 1);
        let n_bad = b.add_const(dep_bad, &[]);
        let bad_to_prop = b.add_pi(n_bad, prop);
        let double_neg = b.add_pi(bad_to_prop, prop);
        let ctor_ty = b.add_pi(double_neg, n_bad);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_bad, 0, 1);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::NonStrictlyPositiveField(1)),
            "Cantor double-negative inductive",
        );
    }

    #[test]
    fn inductive_positive_nat_and_w_type_accepted() {
        // Positive W-type: `ind W : Type | sup : (Type -> W) -> W` (or `(A -> W) -> W`)
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_a = b.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, type0, NONE, &[], 0, 0, 0);
        let n_a = b.add_const(dep_a, &[]);
        let dep_w = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[2], 0, 0, 1);
        let n_w = b.add_const(dep_w, &[]);
        let a_to_w = b.add_pi(n_a, n_w);
        let ctor_ty = b.add_pi(a_to_w, n_w);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_w, 0, 1);
        assert_accept(&b.build(), "strictly positive W-type");
    }

    #[test]
    fn inductive_lean_14576_nested_in_pi_codomain_rejected() {
        // `ind Bad : Type | mk : (A -> Wrap Bad) -> Bad`
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let pi_tt = b.add_pi(type0, type0);
        let dep_wrap = b.add_dep(DEP_AXIOM, 0, 0, pi_tt, NONE, &[], 0, 0, 0);
        let n_wrap = b.add_const(dep_wrap, &[]);
        let dep_a = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let n_a = b.add_const(dep_a, &[]);
        let dep_bad = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[3], 0, 0, 1);
        let n_bad = b.add_const(dep_bad, &[]);
        let wrap_bad = b.add_app(n_wrap, n_bad);
        let fn_field = b.add_pi(n_a, wrap_bad);
        let ctor_ty = b.add_pi(fn_field, n_bad);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_bad, 0, 1);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::NestedPhantomParamViolation(3)),
            "Lean #14576 nested Wrap Bad inside Pi codomain",
        );
    }

    #[test]
    fn inductive_prop_nonzero_sort_and_exists_large_elim_rejected() {
        // 1. Prop inductive claiming Sort 1 -> PropInductiveNonZeroSort
        let mut b1 = SbirBuilder::new();
        let l0 = b1.add_level_zero();
        let l1 = b1.add_level_succ(l0);
        let type0 = b1.add_sort(l1);
        b1.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND,
            0,
            type0,
            NONE,
            &[],
            0,
            0,
            0,
        );
        assert_reject(
            &b1.build(),
            RejectReason::Inductive(IndError::PropInductiveNonZeroSort(0)),
            "Prop inductive in Sort 1",
        );

        // 2. Exists-like 1-ctor Prop inductive with data field claiming large elim -> InvalidLargeElimOnProp
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let l1 = b2.add_level_succ(l0);
        let prop = b2.add_sort(l0);
        let type0 = b2.add_sort(l1);
        let dep_nat = b2.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b2.add_const(dep_nat, &[]);
        let dep_nonempty = b2.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND | DEP_FLAG_ALLOWS_LARGE_ELIM,
            0,
            prop,
            NONE,
            &[2],
            0,
            0,
            1,
        );
        let n_ne = b2.add_const(dep_nonempty, &[]);
        let ctor_ty = b2.add_pi(n_nat, n_ne);
        // ctor has 1 field (`Nat : Type`) and does NOT have DEP_FLAG_IS_PROP_IND
        b2.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_nonempty, 0, 1);
        assert_reject(
            &b2.build(),
            RejectReason::Inductive(IndError::InvalidLargeElimOnProp(1)),
            "Nonempty/Exists large elimination out of Prop",
        );
    }

    #[test]
    fn iota_idx_on_non_indexed_recursor_rejected() {
        // Use W_IOTA_IDX on a non-indexed (ni = 0) Bool-like inductive -> IndexedIotaRequiresIdxRule
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_bool = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[1], 0, 0, 1);
        let n_bool = b.add_const(dep_bool, &[]);
        let dep_tt = b.add_dep(DEP_CTOR, 0, 0, n_bool, NONE, &[], dep_bool, 0, 0);
        let lp0 = b.add_level_param(0);
        let sort_u = b.add_sort(lp0);
        let bv0 = b.add_bvar(0);
        let bv2 = b.add_bvar(2);
        let c_tt_0 = b.add_const(dep_tt, &[]);
        let motive_ty = b.add_pi(n_bool, sort_u);
        let minor_ty = b.add_app(bv0, c_tt_0);
        let maj_ret = b.add_app(bv2, bv0);
        let major_pi = b.add_pi(n_bool, maj_ret);
        let rec_p1 = b.add_pi(minor_ty, major_pi);
        let rec_ty = b.add_pi(motive_ty, rec_p1);
        let dep_rec = b.add_dep(
            DEP_REC,
            0,
            1,
            rec_ty,
            NONE,
            &[1, 1],
            dep_bool,
            0,
            0, // ni = 0
        );
        let c_rec = b.add_const(dep_rec, &[l0]);
        let c_tt = b.add_const(dep_tt, &[]);
        let s1 = b.add_app(c_rec, type0); // motive
        let s2 = b.add_app(s1, c_tt); // minor
        let lhs = b.add_app(s2, c_tt); // major
        b.add_step(
            KIND_WHNF,
            W_IOTA_IDX,
            0,
            NONE,
            [lhs, c_tt, 0, dep_tt, n_bool, 0, 0, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::IndexedIotaRequiresIdxRule,
            "W_IOTA_IDX on non-indexed recursor",
        );
    }

    #[test]
    fn iota_plain_level_and_ctor_mismatch_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        // Inductive with 1 uparam
        let u0 = b.add_level_param(0);
        let su0 = b.add_level_succ(u0);
        let sort_u = b.add_sort(su0);
        let dep_box = b.add_dep(DEP_INDUCTIVE, 0, 1, sort_u, NONE, &[1], 0, 0, 1);
        let c_box_u = b.add_const(dep_box, &[u0]);
        let dep_mk = b.add_dep(DEP_CTOR, 0, 1, c_box_u, NONE, &[], dep_box, 0, 0);
        let u1 = b.add_level_param(1);
        let sort_u0 = b.add_sort(u0);
        let c_box_v = b.add_const(dep_box, &[u1]);
        let c_mk_v = b.add_const(dep_mk, &[u1]);
        let bv0 = b.add_bvar(0);
        let bv2 = b.add_bvar(2);
        let motive_ty = b.add_pi(c_box_v, sort_u0);
        let minor_ty = b.add_app(bv0, c_mk_v);
        let maj_ret = b.add_app(bv2, bv0);
        let major_pi = b.add_pi(c_box_v, maj_ret);
        let rec_p1 = b.add_pi(minor_ty, major_pi);
        let rec_ty = b.add_pi(motive_ty, rec_p1);
        let dep_rec = b.add_dep(DEP_REC, 0, 2, rec_ty, NONE, &[1, 1], dep_box, 0, 0);

        // Recursor instantiated at [l0, l1] while ctor instantiated at [l0] -> LevelMismatch!
        let c_rec = b.add_const(dep_rec, &[l0, l1]);
        let c_mk = b.add_const(dep_mk, &[l0]);
        let s1 = b.add_app(c_rec, type0);
        let s2 = b.add_app(s1, c_mk);
        let lhs = b.add_app(s2, c_mk);
        b.add_step(
            KIND_WHNF,
            W_IOTA_PLAIN,
            0,
            NONE,
            [lhs, c_mk, 0, dep_mk, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::LevelMismatch,
            "W_IOTA_PLAIN recursor vs ctor universe mismatch",
        );
    }

    #[test]
    fn proj_red_and_cong_proj_on_prop_struct_rejected() {
        // Prop structure `AndProp` with W_PROJ_RED or C_CONG_PROJ -> PropProjectionLeak
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        let dep_p = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_p = b.add_const(dep_p, &[]);
        let dep_and = b.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, prop, NONE, &[2], 0, 0, 1);
        let n_and = b.add_const(dep_and, &[]);
        let ctor_ty = b.add_pi(n_p, n_and);
        let dep_mk = b.add_dep(DEP_CTOR, DEP_FLAG_IS_PROP_IND, 0, ctor_ty, NONE, &[], dep_and, 0, 1);
        let dep_hp = b.add_dep(DEP_AXIOM, 0, 0, n_p, NONE, &[], 0, 0, 0);
        let n_hp = b.add_const(dep_hp, &[]);
        let c_mk = b.add_const(dep_mk, &[]);
        let s = b.add_app(c_mk, n_hp);
        let proj = b.add_proj(dep_and, 0, s);

        // W_PROJ_RED on Prop struct
        let mut b1 = b.clone();
        b1.add_step(
            KIND_WHNF,
            W_PROJ_RED,
            0,
            NONE,
            [proj, n_hp, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b1.build(),
            RejectReason::PropProjectionLeak,
            "W_PROJ_RED on Prop struct",
        );

        // C_CONG_PROJ on Prop struct
        let mut b2 = b.clone();
        let cr = b2.add_step(
            KIND_CONV,
            C_REFL,
            0,
            NONE,
            [s, s, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b2.add_step(
            KIND_CONV,
            C_CONG_PROJ,
            1,
            NONE,
            [proj, proj, cr, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::PropProjectionLeak,
            "C_CONG_PROJ on Prop struct",
        );
    }

    #[test]
    fn subst_forgery_and_unbound_bvar_escape_rejected() {
        // 1. S_INST forging `(BVar 0)[42] = 99`
        let mut b1 = SbirBuilder::new();
        let bv0 = b1.add_bvar(0);
        let n42 = b1.add_lit_nat_u64(42);
        let n99 = b1.add_lit_nat_u64(99);
        b1.add_step(
            KIND_SUBST,
            S_INST,
            0,
            NONE,
            [bv0, n42, n99, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b1.build(), RejectReason::PremiseMismatch, "forged S_INST");

        // 2. T_BVAR with ctx_id == NONE (unbound BVar escape!)
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let prop = b2.add_sort(l0);
        let bv0 = b2.add_bvar(0);
        b2.add_step(
            KIND_TYPING,
            T_BVAR,
            0,
            NONE,
            [bv0, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::PremiseMismatch,
            "unbound BVar escape at empty context",
        );

        // 3. T_BVAR with index 1 in depth-1 context
        let mut b3 = SbirBuilder::new();
        let l0 = b3.add_level_zero();
        let prop = b3.add_sort(l0);
        let ctx0 = b3.add_ctx(NONE, prop, NONE);
        let bv1 = b3.add_bvar(1);
        b3.add_step(
            KIND_TYPING,
            T_BVAR,
            0,
            ctx0,
            [bv1, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b3.build(),
            RejectReason::PremiseMismatch,
            "BVar(1) out of bounds in depth-1 context",
        );
    }

    #[test]
    fn s_level_inst_forgery_rejected() {
        let mut b = SbirBuilder::new();
        let u0 = b.add_level_param(0);
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let s_u0 = b.add_sort(u0);
        let s_l1 = b.add_sort(l1);
        let (off, len) = b.add_list(&[l0]);
        // Claim Sort(param 0)[0 := zero] == Sort(1) -> PremiseMismatch
        b.add_step(
            KIND_SUBST,
            S_LEVEL_INST,
            0,
            NONE,
            [s_u0, off, len, s_l1, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "forged S_LEVEL_INST",
        );
    }

    #[test]
    fn w_nat_op_div_zero_sub_underflow_and_wrong_witness_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_op = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let c_op = b.add_const(dep_op, &[]);
        let n42 = b.add_lit_nat_u64(42);
        let n0 = b.add_lit_nat_u64(0);
        let n1 = b.add_lit_nat_u64(1);
        let n3 = b.add_lit_nat_u64(3);
        let n10 = b.add_lit_nat_u64(10);

        // A: 42 / 0 = 1 (forged, Lean total div by 0 is 0)
        let mut b_div = b.clone();
        let d1 = b_div.add_app(c_op, n42);
        let d2 = b_div.add_app(d1, n0);
        b_div.add_step(
            KIND_WHNF,
            W_NAT_OP,
            0,
            NONE,
            [d2, n1, NAT_OP_DIV, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b_div.build(), RejectReason::PremiseMismatch, "42 / 0 = 1 forged");

        // B: 3 - 10 = 1 (forged, Nat truncating sub is 0)
        let mut b_sub = b.clone();
        let s1 = b_sub.add_app(c_op, n3);
        let s2 = b_sub.add_app(s1, n10);
        b_sub.add_step(
            KIND_WHNF,
            W_NAT_OP,
            0,
            NONE,
            [s2, n1, NAT_OP_SUB, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b_sub.build(), RejectReason::PremiseMismatch, "3 - 10 = 1 forged");

        // C: 42 % 0 = 0 (forged, Lean total 42 % 0 == 42)
        let mut b_mod = b.clone();
        let m1 = b_mod.add_app(c_op, n42);
        let m2 = b_mod.add_app(m1, n0);
        b_mod.add_step(
            KIND_WHNF,
            W_NAT_OP,
            0,
            NONE,
            [m2, n0, NAT_OP_MOD, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b_mod.build(), RejectReason::PremiseMismatch, "42 % 0 = 0 forged");
    }

    // =========================================================================
    // B. Arithmetic & Pure-Silicon Boundary Attacks
    // =========================================================================

    #[test]
    fn dyadic_tight_touching_intervals_lt_rejected_le_accepted() {
        // [1, 2] = 3/2 ± 1/2 = 3*2^-1 ± 1*2^-1
        // [2, 3] = 5/2 ± 1/2 = 5*2^-1 ± 1*2^-1
        // They touch at 2, so [1, 2] < [2, 3] is FALSE, while [1, 2] <= [2, 3] is TRUE.
        let mut base = SbirBuilder::new();
        base.flags = HEADER_FLAG_HAS_E_EVAL;
        base.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let d_a = base.add_dyadic(0, &[3], -1, &[1], -1);
        let d_b = base.add_dyadic(0, &[5], -1, &[1], -1);
        let n_true = base.add_lit_nat_u64(1);
        base.add_vm_instr(VM_LOAD_DYADIC, 0, d_a, 0);
        base.add_vm_instr(VM_LOAD_DYADIC, 1, d_b, 0);

        let mut b_lt = base.clone();
        b_lt.add_vm_instr(VM_DY_LT, 2, 0, 1);
        b_lt.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        assert_reject(
            &b_lt.build(),
            RejectReason::VmValueMismatch,
            "[1,2] < [2,3] touching intervals must not certify strict <",
        );

        let mut b_le = base.clone();
        b_le.add_vm_instr(VM_DY_LE, 2, 0, 1);
        b_le.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        assert_accept(&b_le.build(), "[1,2] <= [2,3] touching intervals");
    }

    #[test]
    fn dyadic_overlapping_zero_contains_zero_accepted_strict_pos_rejected() {
        // [-1, 1] = 0 ± 1
        let mut base = SbirBuilder::new();
        base.flags = HEADER_FLAG_HAS_E_EVAL;
        base.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let d = base.add_dyadic(0, &[], 0, &[1], 0);
        let n_true = base.add_lit_nat_u64(1);
        base.add_vm_instr(VM_LOAD_DYADIC, 0, d, 0);

        let mut b_pos = base.clone();
        b_pos.add_vm_instr(VM_DY_STRICT_POS, 1, 0, 0);
        b_pos.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 2, 16, NONE, NONE],
        );
        assert_reject(
            &b_pos.build(),
            RejectReason::VmValueMismatch,
            "[-1, 1] > 0 must reject",
        );

        let mut b_cz = base.clone();
        b_cz.add_vm_instr(VM_DY_CONTAINS_ZERO, 1, 0, 0);
        b_cz.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 2, 16, NONE, NONE],
        );
        assert_accept(&b_cz.build(), "[-1, 1] contains zero");
    }

    #[test]
    fn dyadic_malformed_sign_and_neg_zero_rejected() {
        let mut b = SbirBuilder::new();
        b.dyadics.push(DyadicRec {
            m_sign: 2, // invalid sign!
            m_limb_off: 0,
            m_limb_len: 0,
            m_exp: 0,
            err_limb_off: 0,
            err_limb_len: 0,
            err_exp: 0,
        });
        assert_reject(
            &b.build(),
            RejectReason::Format(FormatError::BadDyadic(0)),
            "dyadic m_sign=2",
        );

        // Negative zero: m_sign=1 with m_limb_len=0
        let mut b2 = SbirBuilder::new();
        b2.dyadics.push(DyadicRec {
            m_sign: 1,
            m_limb_off: 0,
            m_limb_len: 0,
            m_exp: 0,
            err_limb_off: 0,
            err_limb_len: 0,
            err_exp: 0,
        });
        assert_reject(
            &b2.build(),
            RejectReason::Format(FormatError::BadDyadic(0)),
            "dyadic negative zero",
        );
    }

    #[test]
    fn dyadic_extreme_exponent_overflow_returns_inconclusive() {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.max_limbs = 4;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        // m_exp = 1_000_000, err_exp = -1_000_000 -> shift exceeds max_limbs * 32 -> LimbOverflow!
        let d = b.add_dyadic(0, &[1], 1_000_000, &[1], -1_000_000);
        let n_true = b.add_lit_nat_u64(1);
        b.add_vm_instr(VM_LOAD_DYADIC, 0, d, 0);
        b.add_vm_instr(VM_DY_STRICT_POS, 1, 0, 0);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 2, 16, NONE, NONE],
        );
        assert_inconclusive(
            &b.build(),
            InconclusiveReason::LimbOverflow,
            "extreme dyadic exponent difference -> LimbOverflow",
        );
    }

    #[test]
    fn bitstring_width_mismatch_clmul_and_xor_rejected() {
        let mut base = SbirBuilder::new();
        base.flags = HEADER_FLAG_HAS_E_EVAL;
        base.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let bs8 = base.add_bitstring(8, &[0xAB]);
        let bs16 = base.add_bitstring(16, &[0xABCD]);
        let n_rhs = base.add_lit_nat_u64(0);
        base.add_vm_instr(VM_LOAD_BS, 0, bs8, 0);
        base.add_vm_instr(VM_LOAD_BS, 1, bs16, 0);

        let mut b_clmul = base.clone();
        b_clmul.add_vm_instr(VM_BV_CLMUL, 2, 0, 1);
        b_clmul.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_rhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        assert_reject(
            &b_clmul.build(),
            RejectReason::VmTypeMismatch,
            "CLMUL bit-width mismatch 8 vs 16",
        );

        let mut b_xor = base.clone();
        b_xor.add_vm_instr(VM_BV_XOR, 2, 0, 1);
        b_xor.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_rhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        assert_reject(
            &b_xor.build(),
            RejectReason::VmTypeMismatch,
            "XOR bit-width mismatch 8 vs 16",
        );
    }

    #[test]
    fn eval_vm_step_budget_exhaustion_returns_inconclusive() {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let (o, l) = b.add_nat_u64(1);
        let n_rhs = b.add_lit_nat_u64(3);
        b.add_vm_instr(VM_LOAD_NAT, 0, o, l);
        b.add_vm_instr(VM_LOAD_NAT, 1, o, l);
        b.add_vm_instr(VM_INT_ADD, 2, 0, 1);
        b.add_vm_instr(VM_INT_ADD, 3, 2, 0);
        // pc_len = 4, step_limit = 2 -> StepBudgetExceeded!
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_rhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 4, 2, NONE, NONE],
        );
        assert_inconclusive(
            &b.build(),
            InconclusiveReason::StepBudgetExceeded,
            "VM step budget exhaustion",
        );
    }

    #[test]
    fn eval_vm_bad_register_and_unknown_opcode_and_float_engine_rejected() {
        // A. Bad register reference (src0 = 5 when only 1 reg exists) -> VmBadProgram
        let mut b1 = SbirBuilder::new();
        b1.flags = HEADER_FLAG_HAS_E_EVAL;
        b1.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let (o, l) = b1.add_nat_u64(1);
        let n_rhs = b1.add_lit_nat_u64(1);
        b1.add_vm_instr(VM_LOAD_NAT, 0, o, l);
        b1.add_vm_instr(VM_INT_ADD, 1, 5, 0);
        b1.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_rhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 2, 16, NONE, NONE],
        );
        assert_reject(
            &b1.build(),
            RejectReason::VmBadProgram,
            "VM register out of bounds",
        );

        // B. Unknown opcode 0xDEAD -> VmBadProgram when executed via E_EVAL
        let mut b2 = SbirBuilder::new();
        b2.flags = HEADER_FLAG_HAS_E_EVAL;
        b2.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let n1 = b2.add_lit_nat_u64(1);
        b2.add_vm_instr(0xDEAD, 0, 0, 0);
        b2.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n1, n1, ENGINE_EXACT_VM_V1, 0, 1, 16, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::VmBadProgram,
            "unknown VM opcode 0xDEAD",
        );

        // C. Float engine tag (exact_integer = 0) -> ForbiddenEngine(0)
        let mut b3 = SbirBuilder::new();
        b3.flags = HEADER_FLAG_HAS_E_EVAL;
        b3.add_engine(ENGINE_EXACT_VM_V1, 0, 16);
        assert_reject(
            &b3.build(),
            RejectReason::Format(FormatError::ForbiddenEngine(0)),
            "float engine exact_integer=0",
        );
    }

    #[test]
    fn eval_vm_open_term_rejected() {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let (o, l) = b.add_nat_u64(1);
        let bv0 = b.add_bvar(0); // lbv = 1 (open term!)
        let n1 = b.add_lit_nat_u64(1);
        b.add_vm_instr(VM_LOAD_NAT, 0, o, l);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [bv0, n1, ENGINE_EXACT_VM_V1, 0, 1, 16, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "E_EVAL on open term with lbv > 0",
        );
    }

    // =========================================================================
    // C. Binary Wire & Cryptographic Tampering Attacks
    // =========================================================================

    #[test]
    fn wire_truncated_bad_magic_and_wrong_version_rejected() {
        let valid = SbirBuilder::new().build();

        // Truncated
        assert_reject(
            &valid[..100],
            RejectReason::Format(FormatError::Truncated),
            "truncated header",
        );

        // Bad magic
        let mut bad_magic = valid.clone();
        bad_magic[0] = b'X';
        assert_reject(
            &bad_magic,
            RejectReason::Format(FormatError::BadMagic),
            "bad magic",
        );

        // Wrong version
        let mut bad_ver = valid.clone();
        bad_ver[8] = 99;
        assert_reject(
            &bad_ver,
            RejectReason::Format(FormatError::UnsupportedVersion),
            "wrong version",
        );
    }

    #[test]
    fn wire_invalid_flags_and_budget_out_of_range_rejected() {
        let mut b = SbirBuilder::new();
        b.flags = 0x8000_0000;
        assert_reject(
            &b.build(),
            RejectReason::Format(FormatError::InvalidHeaderFlags),
            "invalid header flags",
        );

        let mut b2 = SbirBuilder::new();
        b2.step_budget = 0;
        assert_reject(
            &b2.build(),
            RejectReason::Format(FormatError::BudgetOutOfRange),
            "step_budget = 0",
        );

        let mut b3 = SbirBuilder::new();
        b3.max_limbs = MAX_LIMBS_CAP + 1;
        assert_reject(
            &b3.build(),
            RejectReason::Format(FormatError::BudgetOutOfRange),
            "max_limbs > MAX_LIMBS_CAP",
        );
    }

    #[test]
    fn wire_section_order_alignment_and_bounds_tampering_rejected() {
        let valid = SbirBuilder::new().build();

        // Section 0 kind swapped to 1 -> BadSectionOrder(1)
        let mut bad_order = valid.clone();
        bad_order[HEADER_SIZE] = 1;
        assert_reject(
            &bad_order,
            RejectReason::Format(FormatError::BadSectionOrder(1)),
            "section 0 kind swapped",
        );

        // Section 0 offset misaligned -> BadSectionAlignment(0)
        let mut bad_align = valid.clone();
        let misaligned = (DIR_END + 1) as u64;
        bad_align[HEADER_SIZE + 16..HEADER_SIZE + 24].copy_from_slice(&misaligned.to_le_bytes());
        assert_reject(
            &bad_align,
            RejectReason::Format(FormatError::BadSectionAlignment(0)),
            "misaligned section 0 offset",
        );

        // Section 0 byte_len overflow -> BadSectionBounds(0)
        let mut bad_bounds = valid.clone();
        let huge_len = 0x0000_FFFF_FFFF_FFF0u64;
        bad_bounds[HEADER_SIZE + 24..HEADER_SIZE + 32].copy_from_slice(&huge_len.to_le_bytes());
        assert_reject(
            &bad_bounds,
            RejectReason::Format(FormatError::BadSectionBounds(0)),
            "section 0 byte_len overflow",
        );
    }

    #[test]
    fn wire_single_bit_flip_in_core_sections_caught_by_sha256_merkle() {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let l0 = b.add_level_zero();
        let s0 = b.add_sort(l0);
        let d0 = b.add_dyadic(0, &[1], 0, &[1], -10);
        b.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, s0, NONE, &[], 0, 0, 0);
        let (o, l) = b.add_nat_u64(7);
        b.add_vm_instr(VM_LOAD_NAT, 0, o, l);
        let n7 = b.add_lit_nat_u64(7);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n7, n7, ENGINE_EXACT_VM_V1, 0, 1, 16, NONE, NONE],
        );
        let _ = d0;
        let bytes = b.build();

        // Parse section offsets/lengths from directory
        for sec_idx in [
            SEC_LEVELS,
            SEC_DYADICS,
            SEC_NODES,
            SEC_DEPS,
            SEC_VM_CODE,
            SEC_STEPS,
        ] {
            let dir_off = HEADER_SIZE + (sec_idx as usize) * SECTION_ENTRY_SIZE;
            let sec_off = u64::from_le_bytes(bytes[dir_off + 16..dir_off + 24].try_into().unwrap())
                as usize;
            let sec_len = u64::from_le_bytes(bytes[dir_off + 24..dir_off + 32].try_into().unwrap())
                as usize;
            assert!(sec_len > 0, "section {} must be non-empty", sec_idx);

            let mut flipped = bytes.clone();
            flipped[sec_off] ^= 0x01;
            assert_reject(
                &flipped,
                RejectReason::Format(FormatError::SectionHashMismatch(sec_idx)),
                &format!("bit flip in section {}", sec_idx),
            );
        }

        // Flip a bit in header core_merkle_root -> MerkleRootMismatch
        let mut flipped_root = bytes.clone();
        flipped_root[40] ^= 0x01;
        assert_reject(
            &flipped_root,
            RejectReason::Format(FormatError::MerkleRootMismatch),
            "bit flip in core_merkle_root",
        );
    }

    #[test]
    fn wire_forward_step_ref_and_cyclic_dag_node_rejected() {
        // 1. Forward step reference: step 0 references step 1
        let mut b1 = SbirBuilder::new();
        let l0 = b1.add_level_zero();
        let s0 = b1.add_sort(l0);
        b1.add_step(
            KIND_CONV,
            C_SYM,
            1,
            NONE,
            [s0, s0, 1, NONE, NONE, NONE, NONE, NONE],
        );
        b1.add_step(
            KIND_CONV,
            C_REFL,
            0,
            NONE,
            [s0, s0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b1.build(),
            RejectReason::BadStratumOrder,
            "forward step reference 0 -> 1",
        );

        // 2. Cyclic DAG node: node 0 is App(0, 0)
        let mut b2 = SbirBuilder::new();
        b2.nodes.push(NodeRec {
            tag: NODE_APP,
            flags: 0,
            a: 0,
            b: 0,
            c: 0,
            lbv: 0,
            hash_lo: 0,
            hash_hi: 0,
        });
        assert_reject(
            &b2.build(),
            RejectReason::Format(FormatError::BadNode(0)),
            "cyclic DAG node 0",
        );
    }

    #[test]
    fn d_decl_bad_type_not_sort_and_val_type_mismatch_rejected() {
        // D_DECL where ty_node is not proven to have type Sort _ -> BadDecl
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_nat = b.add_builtin(BUILTIN_NAT, type0);
        let n_nat = b.add_const(dep_nat, &[]);
        let n42 = b.add_lit_nat_u64(42);
        let dep_bad = b.add_dep(DEP_DEF, 0, 0, n_nat, n42, &[], 0, 0, 0);
        // Give t_lit_nat (42 : Nat) as the "type of ty_node" -> BadDecl!
        let t_lit = b.add_step(
            KIND_TYPING,
            T_LIT_NAT,
            0,
            NONE,
            [n42, n_nat, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_DECL,
            D_DECL,
            1,
            NONE,
            [dep_bad, t_lit, t_lit, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b.build(), RejectReason::BadDecl, "D_DECL with non-Sort ty_node");
    }

    #[test]
    fn forbidden_axioms_and_bad_quot_rejected() {
        // Forbidden axiom flag
        let mut b1 = SbirBuilder::new();
        let l0 = b1.add_level_zero();
        let prop = b1.add_sort(l0);
        b1.add_dep(
            DEP_AXIOM,
            DEP_FLAG_FORBIDDEN_AXIOM,
            0,
            prop,
            NONE,
            &[],
            0,
            0,
            0,
        );
        assert_reject(&b1.build(), RejectReason::ForbiddenAxiom, "forbidden axiom");

        // Bad Quot declaration (wrong uparam count for Quot.lift)
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let prop = b2.add_sort(l0);
        b2.add_dep(DEP_QUOT, 0, 1, prop, NONE, &[], 2, 0, 0); // Quot.lift requires 2 uparams
        assert_reject_any(&b2.build(), "bad Quot.lift declaration");
    }

    #[test]
    fn wire_non_canonical_trailing_zero_limbs_rejected() {
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        // Push [1, 0] manually so trailing limb is 0 (non-canonical!)
        let off = b.limbs.len() as u32;
        b.limbs.push(1);
        b.limbs.push(0);
        let n1 = b.add_lit_nat_u64(1);
        b.add_vm_instr(VM_LOAD_NAT, 0, off, 2);
        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n1, n1, ENGINE_EXACT_VM_V1, 0, 1, 16, NONE, NONE],
        );
        assert_reject_any(&b.build(), "non-canonical trailing zero limb in VM_LOAD_NAT");
    }

    #[test]
    fn wire_cyclic_level_and_bad_ctx_rejected() {
        let mut b1 = SbirBuilder::new();
        b1.levels.push(LevelRec {
            tag: LVL_SUCC,
            a: 0,
            b: 0,
            depth: 1,
        });
        assert_reject(
            &b1.build(),
            RejectReason::Format(FormatError::BadLevel(0)),
            "cyclic level 0",
        );

        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let prop = b2.add_sort(l0);
        b2.contexts.push(CtxRec {
            parent: 0, // self-parent cycle!
            ty_node: prop,
            val_node: NONE,
            depth: 1,
        });
        assert_reject(
            &b2.build(),
            RejectReason::Format(FormatError::BadContext(0)),
            "cyclic context 0",
        );
    }

    #[test]
    fn wire_bad_dep_digest_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        b.deps[0].stmt_digest[0] ^= 0xFF;
        assert_reject(
            &b.build(),
            RejectReason::Format(FormatError::DepDigestMismatch(0)),
            "tampered dep stmt_digest",
        );
    }

    #[test]
    fn wire_trailing_bytes_and_nonzero_reserved_rejected() {
        let valid = SbirBuilder::new().build();
        let mut trailing = valid.clone();
        trailing.push(0x00);
        assert_reject(
            &trailing,
            RejectReason::Format(FormatError::TrailingBytes),
            "trailing byte",
        );

        let mut reserved = valid.clone();
        reserved[36] = 1;
        assert_reject(
            &reserved,
            RejectReason::Format(FormatError::NonZeroReserved),
            "nonzero reserved header field",
        );
    }

    #[test]
    fn c_proof_irrel_mismatched_prop_types_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        let dep_p = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let dep_q = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_p = b.add_const(dep_p, &[]);
        let n_q = b.add_const(dep_q, &[]);
        let dep_hp = b.add_dep(DEP_AXIOM, 0, 0, n_p, NONE, &[], 0, 0, 0);
        let dep_hq = b.add_dep(DEP_AXIOM, 0, 0, n_q, NONE, &[], 0, 0, 0);
        let hp = b.add_const(dep_hp, &[]);
        let hq = b.add_const(dep_hq, &[]);
        let thp = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [hp, n_p, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let thq = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [hq, n_q, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let tp = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_p, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_CONV,
            C_PROOF_IRREL,
            1,
            NONE,
            [hp, hq, thp, thq, tp, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "C_PROOF_IRREL across distinct propositions P and Q",
        );
    }

    #[test]
    fn t_proj_proof_on_non_prop_and_oob_field_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_pair = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[1], 0, 0, 1);
        let n_pair = b.add_const(dep_pair, &[]);
        let ctor_ty = b.add_pi(type0, n_pair);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_pair, 0, 1);
        let dep_s = b.add_dep(DEP_AXIOM, 0, 0, n_pair, NONE, &[], 0, 0, 0);
        let n_s = b.add_const(dep_s, &[]);
        let proj0 = b.add_proj(dep_pair, 0, n_s);
        let ts = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_s, n_pair, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let l2 = b.add_level_succ(l1);
        let type1 = b.add_sort(l2);
        let t_type0 = b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [type0, type1, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_TYPING,
            T_PROJ_PROOF,
            1,
            NONE,
            [proj0, type0, ts, t_type0, 0, 0, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PropProjectionLeak,
            "T_PROJ_PROOF on Type structure",
        );
    }

    #[test]
    fn eval_vm_int_div_by_zero_and_unknown_nat_op_rejected() {
        let mut b1 = SbirBuilder::new();
        b1.flags = HEADER_FLAG_HAS_E_EVAL;
        b1.add_engine(ENGINE_EXACT_VM_V1, 1, 16);
        let (o5, l5) = b1.add_nat_u64(5);
        let (o0, l0) = b1.add_nat_u64(0);
        let n1 = b1.add_lit_nat_u64(1);
        b1.add_vm_instr(VM_LOAD_NAT, 0, o5, l5);
        b1.add_vm_instr(VM_LOAD_NAT, 1, o0, l0);
        b1.add_vm_instr(VM_INT_DIV, 2, 0, 1);
        b1.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n1, n1, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        // Lean total int div by 0 returns 0, so claiming 1 must reject with VmValueMismatch
        assert_reject(
            &b1.build(),
            RejectReason::VmValueMismatch,
            "VM_INT_DIV 5 / 0 = 1 forged",
        );

        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let prop = b2.add_sort(l0);
        let dep_op = b2.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let c_op = b2.add_const(dep_op, &[]);
        let n0 = b2.add_lit_nat_u64(0);
        let app0 = b2.add_app(c_op, n0);
        let lhs = b2.add_app(app0, n0);
        b2.add_step(
            KIND_WHNF,
            W_NAT_OP,
            0,
            NONE,
            [lhs, n0, 999, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::UnknownRule,
            "W_NAT_OP unknown opcode 999",
        );
    }

    #[test]
    fn t_app_domain_mismatch_and_t_lam_domain_mismatch_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        let dep_a = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let dep_b = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let n_a = b.add_const(dep_a, &[]);
        let n_b = b.add_const(dep_b, &[]);
        let a_to_b = b.add_pi(n_a, n_b);
        let dep_f = b.add_dep(DEP_AXIOM, 0, 0, a_to_b, NONE, &[], 0, 0, 0);
        let dep_xb = b.add_dep(DEP_AXIOM, 0, 0, n_b, NONE, &[], 0, 0, 0);
        let n_f = b.add_const(dep_f, &[]);
        let n_xb = b.add_const(dep_xb, &[]);
        let bad_app = b.add_app(n_f, n_xb); // f : A -> B applied to xb : B!

        let tf = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_f, a_to_b, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let txb = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_xb, n_b, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let sub = b.add_step(
            KIND_SUBST,
            S_INST,
            0,
            NONE,
            [n_b, n_xb, n_b, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_TYPING,
            T_APP,
            1,
            NONE,
            [bad_app, n_b, tf, txb, sub, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "T_APP domain mismatch A vs B",
        );

        let _ = prop;
    }

    #[test]
    fn exploit_1_t_proj_type_and_t_proj_proof_fake_field_type_rejected() {
        // 1a. T_PROJ_TYPE claiming False on a Type structure
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        let dep_false = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_false = b.add_const(dep_false, &[]);
        let dep_box = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[2], 0, 0, 1);
        let n_box = b.add_const(dep_box, &[]);
        let ctor_ty = b.add_pi(type0, n_box);
        let _dep_mk = b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_box, 0, 1);
        let dep_s = b.add_dep(DEP_AXIOM, 0, 0, n_box, NONE, &[], 0, 0, 0);
        let n_s = b.add_const(dep_s, &[]);
        let proj0 = b.add_proj(dep_box, 0, n_s);
        let ts = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_s, n_box, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_TYPING,
            T_PROJ_TYPE,
            1,
            NONE,
            [proj0, n_false, ts, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "T_PROJ_TYPE claiming False on Type struct",
        );

        // 1b. T_PROJ_PROOF using `True : Sort 0` as dep_proof_list entry for `Exists` data field
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let l1 = b2.add_level_succ(l0);
        let prop = b2.add_sort(l0);
        let type0 = b2.add_sort(l1);
        let dep_true = b2.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_true = b2.add_const(dep_true, &[]);
        let bv0 = b2.add_bvar(0);
        let p_ty = b2.add_pi(type0, prop);
        let dep_p = b2.add_dep(DEP_AXIOM, 0, 0, p_ty, NONE, &[], 0, 0, 0);
        let n_p = b2.add_const(dep_p, &[]);
        let dep_ex = b2.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND,
            0,
            prop,
            NONE,
            &[3],
            0,
            0,
            1,
        );
        let n_ex = b2.add_const(dep_ex, &[]);
        let p_bv0 = b2.add_app(n_p, bv0);
        let ex_ctor_inner = b2.add_pi(p_bv0, n_ex);
        let ex_ctor_ty = b2.add_pi(type0, ex_ctor_inner);
        let _dep_ex_mk = b2.add_dep(
            DEP_CTOR,
            DEP_FLAG_IS_PROP_IND,
            0,
            ex_ctor_ty,
            NONE,
            &[],
            dep_ex,
            0,
            2,
        );
        let dep_w = b2.add_dep(DEP_AXIOM, 0, 0, n_ex, NONE, &[], 0, 0, 0);
        let n_w = b2.add_const(dep_w, &[]);
        let w_proj0 = b2.add_proj(dep_ex, 0, n_w);
        let w_proj1 = b2.add_proj(dep_ex, 1, n_w);
        let p_w0 = b2.add_app(n_p, w_proj0);
        let tw = b2.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_w, n_ex, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let tp_true = b2.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_true, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let _ = p_w0;
        let (dl_off, dl_len) = b2.add_list(&[tp_true]);
        b2.add_step(
            KIND_TYPING,
            T_PROJ_PROOF,
            1,
            NONE,
            [w_proj1, n_true, tw, tp_true, dl_off, dl_len, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::PropProjectionLeak,
            "T_PROJ_PROOF with fake True dep_proof_list",
        );
    }

    #[test]
    fn exploit_2_unbound_lvl_param_in_deps_rejected() {
        let mut b = SbirBuilder::new();
        let lp0 = b.add_level_param(0);
        let sort_p0 = b.add_sort(lp0);
        // 0-uparam def referencing LVL_PARAM(0)
        b.add_dep(DEP_DEF, 0, 0, sort_p0, sort_p0, &[], 0, 0, 0);
        assert_reject(
            &b.build(),
            RejectReason::Format(FormatError::BadDep(0)),
            "unbound LVL_PARAM(0) in 0-uparam DEP",
        );
    }

    #[test]
    fn exploit_3_w_iota_missing_recursive_ih_rejected() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let lp0 = b.add_level_param(0);
        let sort_u = b.add_sort(lp0);

        let dep_nat = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[1, 2], 0, 0, 2);
        let n_nat = b.add_const(dep_nat, &[]);
        let dep_zero = b.add_dep(DEP_CTOR, 0, 0, n_nat, NONE, &[], dep_nat, 0, 0);
        let succ_ty = b.add_pi(n_nat, n_nat);
        let dep_succ = b.add_dep(DEP_CTOR, 0, 0, succ_ty, NONE, &[], dep_nat, 1, 1);

        // Nat.rec.{u} : (C : Nat -> Sort u) -> C zero -> ((n : Nat) -> C n -> C (succ n)) -> (n : Nat) -> C n
        let bv0 = b.add_bvar(0);
        let bv1 = b.add_bvar(1);
        let bv2 = b.add_bvar(2);
        let bv3 = b.add_bvar(3);
        let c_zero = b.add_const(dep_zero, &[]);
        let c_succ = b.add_const(dep_succ, &[]);
        let motive_ty = b.add_pi(n_nat, sort_u);
        let minor0_ty = b.add_app(bv0, c_zero);
        let ih_ty = b.add_app(bv2, bv0);
        let succ_bv1 = b.add_app(c_succ, bv1);
        let minor1_ret = b.add_app(bv3, succ_bv1);
        let minor1_inner = b.add_pi(ih_ty, minor1_ret);
        let minor1_ty = b.add_pi(n_nat, minor1_inner);
        let maj_ret = b.add_app(bv3, bv0);
        let maj_pi = b.add_pi(n_nat, maj_ret);
        let rec_p2 = b.add_pi(minor1_ty, maj_pi);
        let rec_p1 = b.add_pi(minor0_ty, rec_p2);
        let rec_ty = b.add_pi(motive_ty, rec_p1);
        let dep_rec = b.add_dep(DEP_REC, 0, 1, rec_ty, NONE, &[2, 1], dep_nat, 0, 0);

        let c_rec = b.add_const(dep_rec, &[l0]);
        let s1 = b.add_app(c_rec, type0);
        let s2 = b.add_app(s1, c_zero); // minor0
        let s3 = b.add_app(s2, c_succ); // minor1 (placeholder node)
        let maj = b.add_app(c_succ, c_zero);
        let lhs = b.add_app(s3, maj);
        // Hostile rhs: `minor1 c_zero` omitting the recursive IH!
        let bad_rhs = b.add_app(c_succ, c_zero);
        b.add_step(
            KIND_WHNF,
            W_IOTA_PLAIN,
            0,
            NONE,
            [lhs, bad_rhs, 1, dep_succ, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::PremiseMismatch,
            "W_IOTA_PLAIN omitting recursive IH",
        );
    }

    #[test]
    fn exploit_4_rec_true_minor_and_bad_quot_rejected() {
        // 4a. Recursor with `True` minor premise instead of `C zero`
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        let lp0 = b.add_level_param(0);
        let sort_u = b.add_sort(lp0);
        let dep_true = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_true = b.add_const(dep_true, &[]);
        let dep_box = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[2], 0, 0, 1);
        let n_box = b.add_const(dep_box, &[]);
        let _dep_mk = b.add_dep(DEP_CTOR, 0, 0, n_box, NONE, &[], dep_box, 0, 0);
        let bv0 = b.add_bvar(0);
        let bv2 = b.add_bvar(2);
        let motive_ty = b.add_pi(n_box, sort_u);
        let maj_ret = b.add_app(bv2, bv0);
        let maj_pi = b.add_pi(n_box, maj_ret);
        let rec_p1 = b.add_pi(n_true, maj_pi); // arbitrary True minor!
        let rec_ty = b.add_pi(motive_ty, rec_p1);
        b.add_dep(DEP_REC, 0, 1, rec_ty, NONE, &[1, 1], dep_box, 0, 0);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::RecBadTelescope(3)),
            "Recursor with arbitrary True minor premise",
        );

        // 4b. Quot.ind with `True -> True` induction premise
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let prop = b2.add_sort(l0);
        let lp0 = b2.add_level_param(0);
        let sort_u = b2.add_sort(lp0);
        let bv0 = b2.add_bvar(0);
        let bv1 = b2.add_bvar(1);
        let bv2 = b2.add_bvar(2);
        let bv3 = b2.add_bvar(3);
        let rel_inner = b2.add_pi(bv1, prop);
        let rel_ty = b2.add_pi(bv0, rel_inner);
        let quot_ty_inner = b2.add_pi(rel_ty, sort_u);
        let quot_ty = b2.add_pi(sort_u, quot_ty_inner);
        let dep_quot = b2.add_dep(
            DEP_QUOT,
            0,
            1,
            quot_ty,
            NONE,
            &[],
            0,
            0,
            0,
        );
        let c_quot = b2.add_const(dep_quot, &[lp0]);
        let q_10_a = b2.add_app(c_quot, bv1);
        let q_10 = b2.add_app(q_10_a, bv0);
        let q_32_a = b2.add_app(c_quot, bv3);
        let q_32 = b2.add_app(q_32_a, bv2);
        let m_pi = b2.add_pi(q_10, prop);
        let fake_h = b2.add_pi(prop, prop); // not ∀ a, β (Quot.mk r a)!
        let ret = b2.add_app(bv2, bv0);
        let q_pi = b2.add_pi(q_32, ret);
        let ind_p2 = b2.add_pi(fake_h, q_pi);
        let ind_p1 = b2.add_pi(m_pi, ind_p2);
        let ind_p0 = b2.add_pi(rel_ty, ind_p1);
        let ind_ty = b2.add_pi(sort_u, ind_p0);
        b2.add_dep(DEP_QUOT, 0, 1, ind_ty, NONE, &[], 3, 0, 0);
        assert_reject(
            &b2.build(),
            RejectReason::Inductive(IndError::BadQuotDecl(1)),
            "Quot.ind with fake Pi premise",
        );
    }

    #[test]
    fn exploit_5_prop_ind_missing_flag_and_subsingleton_type_field_rejected() {
        // 5a. Sort 0 inductive omitting DEP_FLAG_IS_PROP_IND
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        b.add_dep(DEP_INDUCTIVE, 0, 0, prop, NONE, &[], 0, 0, 0);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::PropInductiveNonZeroSort(0)),
            "Sort 0 inductive missing DEP_FLAG_IS_PROP_IND",
        );

        // 5b. 1-ctor Prop large-elim inductive with concrete Type (Nat) field
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let l1 = b2.add_level_succ(l0);
        let prop = b2.add_sort(l0);
        let type0 = b2.add_sort(l1);
        let dep_nat = b2.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b2.add_const(dep_nat, &[]);
        let dep_wrap = b2.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND | DEP_FLAG_ALLOWS_LARGE_ELIM,
            0,
            prop,
            NONE,
            &[2],
            0,
            0,
            1,
        );
        let n_wrap = b2.add_const(dep_wrap, &[]);
        let ctor_ty = b2.add_pi(n_nat, n_wrap);
        b2.add_dep(
            DEP_CTOR,
            DEP_FLAG_IS_PROP_IND,
            0,
            ctor_ty,
            NONE,
            &[],
            dep_wrap,
            0,
            1,
        );
        assert_reject(
            &b2.build(),
            RejectReason::Inductive(IndError::InvalidLargeElimOnProp(1)),
            "1-ctor Prop large-elim with concrete Type field",
        );
    }

    #[test]
    fn exploit_6_non_positive_via_dep_def_and_bad_rec_args_rejected() {
        // Note: With DAG ordering, `def F := Bad -> False` cannot be before `Bad` if it
        // references `Bad`, UNLESS `F` is a `DEP_DEF` with `Bad`? No, `F` referencing `Bad`
        // before `Bad` is already blocked by DAG ordering! What if `def F := (X : Type) -> (X -> False)`
        // and `Bad` is passed to `F`? That's `NestedPhantomParamViolation` in `NODE_APP`.
        // What if `Bad` has a `DEP_DEF` `Id := λ X, X`? No, let's test `Const(ind_id, us)` with
        // wrong uniform param BVar in recursive field!
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let _bv0 = b.add_bvar(0);
        let bv1 = b.add_bvar(1);
        let dep_nat = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b.add_const(dep_nat, &[]);
        let ind_ty = b.add_pi(type0, type0);
        let dep_box = b.add_dep(DEP_INDUCTIVE, 0, 0, ind_ty, NONE, &[2], 1, 0, 1);
        let c_box = b.add_const(dep_box, &[]);
        // Field has `Box Nat` instead of `Box A` (non-uniform param!)
        let bad_rec_field = b.add_app(c_box, n_nat);
        let ret = b.add_app(c_box, bv1);
        let ctor_inner = b.add_pi(bad_rec_field, ret);
        let ctor_ty = b.add_pi(type0, ctor_inner);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_box, 0, 1);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::CtorBadReturnParam(2)),
            "non-uniform param on recursive Const(ind_id)",
        );
    }

    #[test]
    fn exploit_7_deps_dag_order_and_mandatory_d_decl_and_val_node_none() {
        // 7a. DEPS non-DAG: dep 0 references dep 1
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        let c1 = b.add_const(1, &[]);
        b.add_dep(DEP_AXIOM, 0, 0, c1, NONE, &[], 0, 0, 0);
        b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        assert_reject(
            &b.build(),
            RejectReason::Format(FormatError::BadDep(0)),
            "DEPS forward reference dep 0 -> dep 1",
        );

        // 7b. DEP_DEF with val_node == NONE in D_DECL
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let l1 = b2.add_level_succ(l0);
        let type0 = b2.add_sort(l1);
        let prop = b2.add_sort(l0);
        let dep_def = b2.add_dep(DEP_DEF, 0, 0, prop, NONE, &[], 0, 0, 0);
        let t_ty = b2.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [prop, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b2.add_step(
            KIND_DECL,
            D_DECL,
            1,
            NONE,
            [dep_def, t_ty, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b2.build(),
            RejectReason::BadDecl,
            "DEP_DEF with val_node == NONE in D_DECL",
        );

        // 7c. T_CONST on DEP_DEF with body without prior D_DECL
        let mut b3 = SbirBuilder::new();
        let l0 = b3.add_level_zero();
        let l1 = b3.add_level_succ(l0);
        let prop = b3.add_sort(l0);
        let type0 = b3.add_sort(l1);
        let dep_def = b3.add_dep(DEP_DEF, 0, 0, type0, prop, &[], 0, 0, 0);
        let c_def = b3.add_const(dep_def, &[]);
        b3.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [c_def, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b3.build(),
            RejectReason::BadDecl,
            "T_CONST on DEP_DEF with body without prior D_DECL",
        );
    }

    #[test]
    fn decl_digest_merkle_forgery_and_s_level_inst_overflow_rejected() {
        // Forging header.decl_digest (bytes[72..104]) must fail Merkle verification
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        b.add_step(
            KIND_TYPING,
            T_SORT,
            0,
            NONE,
            [prop, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let mut bytes = b.build();
        bytes[72] ^= 0xff;
        assert_reject(
            &bytes,
            RejectReason::Format(FormatError::MerkleRootMismatch),
            "tampered header.decl_digest caught by Merkle leaf 0",
        );

        // S_LEVEL_INST overflow on list_off + ls.a
        let mut b2 = SbirBuilder::new();
        let lp_big = b2.add_level_param(u32::MAX);
        let sort_big = b2.add_sort(lp_big);
        let l0 = b2.add_level_zero();
        let sort0 = b2.add_sort(l0);
        let (off, _) = b2.add_list(&[l0]);
        let _ = off;
        // list_off = 1, list_len = u32::MAX (or list_off + ls.a wraps)
        b2.add_step(
            KIND_SUBST,
            S_LEVEL_INST,
            0,
            NONE,
            [sort_big, 1, u32::MAX, sort0, NONE, NONE, NONE, NONE],
        );
        // S_LEVEL_INST checks list_off + list_len <= list_count first, or check_level_inst_node
        assert_reject(
            &b2.build(),
            RejectReason::PremiseMismatch,
            "S_LEVEL_INST list_off + list_len overflow",
        );
    }
}
