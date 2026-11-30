//! Hostile mutant & soundness regression corpus for `sbir-core` + `sbir-inductive`.
//! Covers every historical soundness class baked into the clean-room SBIR v1 design:
//! - Wire/Merkle/crypto tampering & floating-point engine bans
//! - Canonical universe-level equivalence (incl. `implies_congr` & rule-P edge pairs)
//! - Indexed recursor soundness (`KM-S5` class: `W_IOTA_IDX` vs `W_IOTA_PLAIN`)
//! - `Prop`-structure projection soundness (`Exists` data-leak class: `T_PROJ_PROOF`)
//! - Inductive strict positivity & nested phantom-parameter guard (Lean #14576 class)
//! - Exact `BitString` (`CLMUL`) & `DyadicBall` outward-rounding soundness + budget/overflow `INCONCLUSIVE`

#![forbid(unsafe_code)]

mod paradox_suite;
mod v2_suite;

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

    fn assert_inconclusive(bytes: &[u8], expected: InconclusiveReason, label: &str) {
        match check_bytes(bytes) {
            Verdict::Inconclusive { reason, .. } if reason == expected => {}
            other => panic!(
                "expected Inconclusive({:?}) for {}, got {:?}",
                expected, label, other
            ),
        }
    }

    // -------------------------------------------------------------------------
    // 1. Universe-level equivalence (including `implies_congr` & rule-P misses)
    // -------------------------------------------------------------------------
    #[test]
    fn levels_implies_congr_and_rule_p_edge_cases() {
        // Test A: implies_congr pair: imax(u0, u1) + 1 == max(u1 + 1, imax(u0 + 1, u1))
        let mut b = SbirBuilder::new();
        let u0 = b.add_level_param(0);
        let u1 = b.add_level_param(1);
        let im1 = b.add_level_imax(u0, u1);
        let lhs_lv = b.add_level_succ(im1);
        let su0 = b.add_level_succ(u0);
        let su1 = b.add_level_succ(u1);
        let im2 = b.add_level_imax(su0, u1);
        let rhs_lv = b.add_level_max(su1, im2);
        let s_lhs = b.add_sort(lhs_lv);
        let s_rhs = b.add_sort(rhs_lv);
        b.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s_lhs, s_rhs, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_accept(&b.build(), "implies_congr level equality");

        // Test B: pair single-pass rule P missed: imax(p1, p2) == imax(imax(p2, p1), p2)
        let mut b2 = SbirBuilder::new();
        let p1 = b2.add_level_param(1);
        let p2 = b2.add_level_param(2);
        let lhs2 = b2.add_level_imax(p1, p2);
        let inner = b2.add_level_imax(p2, p1);
        let rhs2 = b2.add_level_imax(inner, p2);
        let s1 = b2.add_sort(lhs2);
        let s2 = b2.add_sort(rhs2);
        b2.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [s1, s2, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_accept(&b2.build(), "nested imax equality");

        // Test C (Negative): imax(p1, p2) != max(p1, p2)
        let mut b3 = SbirBuilder::new();
        let q1 = b3.add_level_param(1);
        let q2 = b3.add_level_param(2);
        let l_im = b3.add_level_imax(q1, q2);
        let l_mx = b3.add_level_max(q1, q2);
        let sn1 = b3.add_sort(l_im);
        let sn2 = b3.add_sort(l_mx);
        b3.add_step(
            KIND_CONV,
            C_SORT_EQ,
            0,
            NONE,
            [sn1, sn2, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(&b3.build(), RejectReason::LevelMismatch, "imax != max");
    }

    // -------------------------------------------------------------------------
    // 2. KM-S5 Indexed Recursor Soundness (`W_IOTA_IDX` vs `W_IOTA_PLAIN`)
    // -------------------------------------------------------------------------
    /// Build an indexed `Eq`-like family:
    ///   ind Fam (A : Type) (a : A) : A -> Prop   (np=2, ni=1, nc=1)
    ///   ctor refl (A : Type) (a : A) : Fam A a a (np=2, nf=0)
    ///   rec Fam.rec (A a motive minor idx major)
    fn build_indexed_iota_fixture(
        use_idx_rule: bool,
        forge_spine_index: bool,
        forge_spine_param: bool,
    ) -> Vec<u8> {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);

        // Dep 0: Nat-like base type `A_ty : Type`
        let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b.add_const(dep_nat, &[]);
        // Dep 1: Ind `Fam : (A : Type) -> (a : A) -> (b : A) -> Prop` (spec = [2], ctor is dep 2)
        // Build ty_node: Pi(Type, Pi(BVar 0, Pi(BVar 1, Prop)))
        let bv0 = b.add_bvar(0);
        let bv1 = b.add_bvar(1);
        let pi_idx = b.add_pi(bv1, prop);
        let pi_a = b.add_pi(bv0, pi_idx);
        let ind_ty = b.add_pi(type0, pi_a);
        let dep_ind = b.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND | DEP_FLAG_ALLOWS_LARGE_ELIM,
            0,
            ind_ty,
            NONE,
            &[2], // ctor at dep 2
            2,    // np = 2
            1,    // ni = 1
            1,    // num_ctors = 1
        );

        // Dep 2: Ctor `refl : (A : Type) -> (a : A) -> Fam A a a` (np=2, nf=0)
        // Inside binders (A=BVar 1, a=BVar 0): App(App(App(Const(dep_ind), BVar 1), BVar 0), BVar 0)
        let c_ind = b.add_const(dep_ind, &[]);
        let f_a = b.add_app(c_ind, bv1);
        let f_aa = b.add_app(f_a, bv0);
        let f_aaa = b.add_app(f_aa, bv0);
        let ctor_body_a = b.add_pi(bv0, f_aaa);
        let ctor_ty = b.add_pi(type0, ctor_body_a);
        let dep_ctor = b.add_dep(
            DEP_CTOR,
            DEP_FLAG_IS_PROP_IND,
            0,
            ctor_ty,
            NONE,
            &[],
            dep_ind,
            0, // ctor_idx
            0, // nf = 0
        );

        // Dep 3: Rec `Fam.rec.{u}` (1 uparam for large elim)
        // (A : Type) -> (a : A) -> (C : (b : A) -> Fam A a b -> Sort u)
        //   -> (C a (refl A a)) -> (b : A) -> (t : Fam A a b) -> C b t
        let lp0 = b.add_level_param(0);
        let sort_u = b.add_sort(lp0);
        let bv2 = b.add_bvar(2);
        let bv3 = b.add_bvar(3);
        let bv4 = b.add_bvar(4);
        let fam_motive_1 = b.add_app(c_ind, bv2);
        let fam_motive_2 = b.add_app(fam_motive_1, bv1);
        let fam_motive_arg = b.add_app(fam_motive_2, bv0);
        let motive_cod = b.add_pi(fam_motive_arg, sort_u);
        let motive_ty = b.add_pi(bv1, motive_cod);
        let c_ctor_0 = b.add_const(dep_ctor, &[]);
        let refl_1 = b.add_app(c_ctor_0, bv2);
        let refl_aa = b.add_app(refl_1, bv1);
        let minor_1 = b.add_app(bv0, bv1);
        let minor_ty = b.add_app(minor_1, refl_aa);
        let fam_maj_1 = b.add_app(c_ind, bv4);
        let fam_maj_2 = b.add_app(fam_maj_1, bv3);
        let fam_maj = b.add_app(fam_maj_2, bv0);
        let rec_ret_1 = b.add_app(bv3, bv1);
        let rec_ret = b.add_app(rec_ret_1, bv0);
        let maj_pi = b.add_pi(fam_maj, rec_ret);
        let idx_pi = b.add_pi(bv3, maj_pi);
        let rec_p3 = b.add_pi(minor_ty, idx_pi);
        let rec_p2 = b.add_pi(motive_ty, rec_p3);
        let rec_p1 = b.add_pi(bv0, rec_p2);
        let rec_ty = b.add_pi(type0, rec_p1);
        let dep_rec = b.add_dep(
            DEP_REC,
            0,
            1,
            rec_ty,
            NONE,
            &[1, 1], // num_minors=1, num_motives=1
            dep_ind,
            2, // np = 2
            1, // ni = 1
        );

        // Concrete terms: a = 0, bad_idx = 7, motive = n_nat, minor = n_nat
        let lit0 = b.add_lit_nat_u64(0);
        let lit7 = b.add_lit_nat_u64(7);
        let c_rec = b.add_const(dep_rec, &[l0]);
        let c_ctor = b.add_const(dep_ctor, &[]);

        // Major = refl Nat 0
        let maj_1 = b.add_app(c_ctor, n_nat);
        let major = b.add_app(maj_1, lit0);

        // Spine = Fam.rec Nat (0 or 7 if forge_param) motive minor (0 or 7 if forge_idx) major
        let spine_p1 = if forge_spine_param { lit7 } else { lit0 };
        let spine_idx = if forge_spine_index { lit7 } else { lit0 };
        let s1 = b.add_app(c_rec, n_nat);
        let s2 = b.add_app(s1, spine_p1);
        let s3 = b.add_app(s2, n_nat); // motive
        let s4 = b.add_app(s3, n_nat); // minor
        let s5 = b.add_app(s4, spine_idx);
        let lhs = b.add_app(s5, major);
        let rhs = n_nat; // minor applied to 0 fields

        if !use_idx_rule {
            // Hostile attempt: try plain W_IOTA_PLAIN on an indexed recursor!
            b.add_step(
                KIND_WHNF,
                W_IOTA_PLAIN,
                0,
                NONE,
                [lhs, rhs, 0, dep_ctor, NONE, NONE, NONE, NONE],
            );
            return b.build();
        }

        // Honest instantiation chain for ctor_ty:
        // Step 0: subst0(ctor_body_a, n_nat) -> Pi(n_nat, Fam n_nat BVar0 BVar0)
        let f_nat = b.add_app(c_ind, n_nat);
        let f_nat_0 = b.add_app(f_nat, bv0);
        let f_nat_0_0 = b.add_app(f_nat_0, bv0);
        let mid_pi = b.add_pi(n_nat, f_nat_0_0);
        let sub0 = b.add_step(
            KIND_SUBST,
            S_INST,
            0,
            NONE,
            [ctor_body_a, n_nat, mid_pi, NONE, NONE, NONE, NONE, NONE],
        );

        // Step 1: subst0(f_nat_0_0, lit0) -> Fam n_nat 0 0
        let f_nat_lit0 = b.add_app(f_nat, lit0);
        let inst_ret = b.add_app(f_nat_lit0, lit0);
        let sub1 = b.add_step(
            KIND_SUBST,
            S_INST,
            0,
            NONE,
            [f_nat_0_0, lit0, inst_ret, NONE, NONE, NONE, NONE, NONE],
        );

        let (chain_off, chain_len) = b.add_list(&[sub0, sub1]);
        b.add_step(
            KIND_WHNF,
            W_IOTA_IDX,
            1,
            NONE,
            [lhs, rhs, 0, dep_ctor, inst_ret, chain_off, chain_len, NONE],
        );
        b.build()
    }

    #[test]
    fn km_s5_indexed_recursor_class() {
        assert_accept(
            &build_indexed_iota_fixture(true, false, false),
            "honest W_IOTA_IDX",
        );
        assert_reject(
            &build_indexed_iota_fixture(false, false, false),
            RejectReason::PlainIotaOnIndexedRecursor,
            "plain W_IOTA on indexed recursor",
        );
        assert_reject(
            &build_indexed_iota_fixture(true, true, false),
            RejectReason::PremiseMismatch,
            "KM-S5 forged index 7 vs 0",
        );
        assert_reject(
            &build_indexed_iota_fixture(true, false, true),
            RejectReason::PremiseMismatch,
            "KM-S5 forged parameter",
        );
    }

    // -------------------------------------------------------------------------
    // 3. Prop-Structure Projection Soundness (`Exists` data-leak class)
    // -------------------------------------------------------------------------
    #[test]
    fn prop_structure_projection_and_exists_leak_blocked() {
        // Structure `ExistsLike : Prop` with 1 ctor:
        //   ctor mk (x : Nat) (h : P x) : ExistsLike  (field 0 is DATA in Type, field 1 depends on field 0!)
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);

        let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b.add_const(dep_nat, &[]);
        let pi_nat_prop = b.add_pi(n_nat, prop);
        let dep_p = b.add_dep(DEP_AXIOM, 0, 0, pi_nat_prop, NONE, &[], 0, 0, 0);
        let n_p = b.add_const(dep_p, &[]);

        // Dep 2: Ind `ExistsLike : Prop` (np=0, ni=0, nc=1, NO large elim)
        let dep_ex = b.add_dep(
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
        let n_ex = b.add_const(dep_ex, &[]);
        // Dep 3: Ctor `mk : (x : Nat) -> (h : P x) -> ExistsLike`
        let bv0 = b.add_bvar(0);
        let p_x = b.add_app(n_p, bv0);
        let pi_h = b.add_pi(p_x, n_ex);
        let ctor_ty = b.add_pi(n_nat, pi_h);
        let dep_mk = b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_ex, 0, 2);
        let _ = dep_mk;

        // Axiom `w : ExistsLike`
        let dep_w = b.add_dep(DEP_AXIOM, 0, 0, n_ex, NONE, &[], 0, 0, 0);
        let n_w = b.add_const(dep_w, &[]);
        let proj0 = b.add_proj(dep_ex, 0, n_w); // Attempt to extract Nat witness!
        let proj1 = b.add_proj(dep_ex, 1, n_w); // Attempt to extract P (proj0 w)!

        // Attack A: T_PROJ_TYPE on Prop structure -> REJECT PropProjectionLeak
        let mut b_a = b.clone();
        let tw = b_a.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_w, n_ex, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b_a.add_step(
            KIND_TYPING,
            T_PROJ_TYPE,
            1,
            NONE,
            [proj0, n_nat, tw, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b_a.build(),
            RejectReason::PropProjectionLeak,
            "T_PROJ_TYPE on Exists Prop struct",
        );

        // Attack B: T_PROJ_PROOF extracting field 0 (Nat : Type, not Prop!) -> REJECT PropProjectionLeak
        let mut b_b = b.clone();
        let tw = b_b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_w, n_ex, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_nat_type = b_b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_nat, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b_b.add_step(
            KIND_TYPING,
            T_PROJ_PROOF,
            1,
            NONE,
            [proj0, n_nat, tw, t_nat_type, 0, 0, NONE, NONE],
        );
        assert_reject(
            &b_b.build(),
            RejectReason::PropProjectionLeak,
            "T_PROJ_PROOF on data field 0",
        );

        // Attack C: T_PROJ_PROOF extracting field 1 (`P (proj0 w) : Prop`) WITHOUT proving field 0 is Prop!
        // Because field 0 is referenced by field 1 (`pi_h.lbv > 0`), dep_needed == 1, so list_len == 0 MUST fail!
        let mut b_c = b.clone();
        let p_proj0 = b_c.add_app(n_p, proj0);
        let dep_p0_ty = b_c.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let _ = dep_p0_ty;
        let tw = b_c.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_w, n_ex, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_p_prop = b_c.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_p, pi_nat_prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        // Supply list_len = 0 when field 0 is depended upon -> REJECT!
        b_c.add_step(
            KIND_TYPING,
            T_PROJ_PROOF,
            1,
            NONE,
            [proj1, p_proj0, tw, t_p_prop, 0, 0, NONE, NONE],
        );
        assert_reject(
            &b_c.build(),
            RejectReason::PropProjectionLeak,
            "T_PROJ_PROOF on dependent Exists proof field",
        );
    }

    // -------------------------------------------------------------------------
    // 4. Inductive Strict Positivity & Lean #14576 Phantom-Parameter Guard
    // -------------------------------------------------------------------------
    #[test]
    fn inductive_positivity_and_phantom_param_guard() {
        // Negative occurrence: `ind Bad : Type | mk : (Bad -> Bad) -> Bad`
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_bad = b.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[1], 0, 0, 1);
        let n_bad = b.add_const(dep_bad, &[]);
        let neg_fn = b.add_pi(n_bad, n_bad);
        let ctor_ty = b.add_pi(neg_fn, n_bad);
        b.add_dep(DEP_CTOR, 0, 0, ctor_ty, NONE, &[], dep_bad, 0, 1);
        assert_reject(
            &b.build(),
            RejectReason::Inductive(IndError::NonStrictlyPositiveField(1)),
            "negative occurrence (Bad -> Bad) -> Bad",
        );

        // Nested phantom-parameter attack (Lean #14576 class): `mk : Wrap Bad -> Bad`
        let mut b2 = SbirBuilder::new();
        let l0 = b2.add_level_zero();
        let l1 = b2.add_level_succ(l0);
        let type0 = b2.add_sort(l1);
        let pi_tt = b2.add_pi(type0, type0);
        let dep_wrap = b2.add_dep(DEP_AXIOM, 0, 0, pi_tt, NONE, &[], 0, 0, 0);
        let n_wrap = b2.add_const(dep_wrap, &[]);
        let dep_ind = b2.add_dep(DEP_INDUCTIVE, 0, 0, type0, NONE, &[2], 0, 0, 1);
        let n_ind = b2.add_const(dep_ind, &[]);
        let wrap_ind = b2.add_app(n_wrap, n_ind);
        let ctor_ty2 = b2.add_pi(wrap_ind, n_ind);
        b2.add_dep(DEP_CTOR, 0, 0, ctor_ty2, NONE, &[], dep_ind, 0, 1);
        assert_reject(
            &b2.build(),
            RejectReason::Inductive(IndError::NestedPhantomParamViolation(2)),
            "Lean #14576 nested phantom-param attack",
        );

        // Prop inductive with 2 constructors claiming large elimination -> REJECT
        let mut b3 = SbirBuilder::new();
        let l0 = b3.add_level_zero();
        let prop = b3.add_sort(l0);
        let dep_or = b3.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND | DEP_FLAG_ALLOWS_LARGE_ELIM,
            0,
            prop,
            NONE,
            &[1, 2],
            0,
            0,
            2,
        );
        let n_or = b3.add_const(dep_or, &[]);
        b3.add_dep(DEP_CTOR, DEP_FLAG_IS_PROP_IND, 0, n_or, NONE, &[], dep_or, 0, 0);
        b3.add_dep(DEP_CTOR, DEP_FLAG_IS_PROP_IND, 0, n_or, NONE, &[], dep_or, 1, 0);
        assert_reject(
            &b3.build(),
            RejectReason::Inductive(IndError::InvalidLargeElimOnProp(0)),
            "2-ctor Prop inductive large elimination",
        );
    }

    // -------------------------------------------------------------------------
    // 5. Pure-Silicon Exact Binary / Dyadic VM + Overflow/Budget Inconclusive
    // -------------------------------------------------------------------------
    #[test]
    fn exact_vm_bitstring_dyadic_pdshift_and_inconclusive_guards() {
        // Test A: 2x2 matrix PD-shift positivity certificate in DyadicBall:
        //   A = [[4, 1], [1, 3]] with ± 2^-20 error balls on every entry.
        //   Check A_00 > 0 AND (A_00 * A_11 - A_01^2) > 0 strictly!
        let mut b = SbirBuilder::new();
        b.flags = HEADER_FLAG_HAS_E_EVAL;
        b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let a00 = b.add_dyadic(0, &[4], 0, &[1], -20);
        let a01 = b.add_dyadic(0, &[1], 0, &[1], -20);
        let a11 = b.add_dyadic(0, &[3], 0, &[1], -20);
        let n_true = b.add_lit_nat_u64(1);

        b.add_vm_instr(VM_LOAD_DYADIC, 0, a00, 0);
        b.add_vm_instr(VM_LOAD_DYADIC, 1, a01, 0);
        b.add_vm_instr(VM_LOAD_DYADIC, 2, a11, 0);
        b.add_vm_instr(VM_DY_STRICT_POS, 3, 0, 0); // a00 > 0
        b.add_vm_instr(VM_DY_MUL, 4, 0, 2); // a00 * a11
        b.add_vm_instr(VM_DY_SQR, 5, 1, 0); // a01^2
        b.add_vm_instr(VM_DY_SUB, 6, 4, 5); // det = a00*a11 - a01^2
        b.add_vm_instr(VM_DY_STRICT_POS, 7, 6, 0); // det > 0
        b.add_vm_instr(VM_BOOL_AND, 8, 3, 7);

        b.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_true, n_true, ENGINE_EXACT_VM_V1, 0, 9, 16, NONE, NONE],
        );
        assert_accept(&b.build(), "DyadicBall 2x2 Sylvester PD certificate");

        // Test B: Limb overflow MUST return Inconclusive(LimbOverflow), NEVER Accept!
        let mut b2 = SbirBuilder::new();
        b2.flags = HEADER_FLAG_HAS_E_EVAL;
        b2.max_limbs = 4; // 128-bit cap
        b2.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
        let (o2, l2) = b2.add_nat_u64(2);
        let (oe, le) = b2.add_nat_u64(200); // 2^200 > 128 bits -> LimbOverflow!
        let n_rhs2 = b2.add_lit_nat_u64(0);
        b2.add_vm_instr(VM_LOAD_NAT, 0, o2, l2);
        b2.add_vm_instr(VM_LOAD_NAT, 1, oe, le);
        b2.add_vm_instr(VM_INT_POW, 2, 0, 1);
        b2.add_step(
            KIND_EVAL,
            E_EVAL,
            0,
            NONE,
            [n_rhs2, n_rhs2, ENGINE_EXACT_VM_V1, 0, 3, 16, NONE, NONE],
        );
        assert_inconclusive(
            &b2.build(),
            InconclusiveReason::LimbOverflow,
            "2^200 exceeds max_limbs=4",
        );

        // Test C: Forbidden axiom (ofReduceBool flag) -> REJECT
        let mut b3 = SbirBuilder::new();
        let l0 = b3.add_level_zero();
        let prop = b3.add_sort(l0);
        b3.add_dep(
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
        assert_reject(
            &b3.build(),
            RejectReason::ForbiddenAxiom,
            "ofReduceBool forbidden axiom",
        );
    }

    // -------------------------------------------------------------------------
    // 6. Stratum Order Violation
    // -------------------------------------------------------------------------
    #[test]
    fn rejects_stratum_level_violation() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let s0 = b.add_sort(l0);
        let c0 = b.add_step(
            KIND_CONV,
            C_REFL,
            1,
            NONE,
            [s0, s0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        // Same stratum level (1 <= 1) MUST be rejected for lockstep GPU soundness!
        b.add_step(
            KIND_CONV,
            C_SYM,
            1,
            NONE,
            [s0, s0, c0, NONE, NONE, NONE, NONE, NONE],
        );
        assert_reject(
            &b.build(),
            RejectReason::BadStratumOrder,
            "same-stratum premise reference",
        );
    }

    // -------------------------------------------------------------------------
    // 7. Full Typing + Beta + Conv + D_DECL + W_NAT_OP + C_PROOF_IRREL + Honest T_PROJ_PROOF
    // -------------------------------------------------------------------------
    #[test]
    fn end_to_end_typing_beta_natop_proof_irrel_and_honest_proj_proof() {
        // A. End-to-end polymorphic identity `def id : (A : Type) -> A -> A := fun A x => x`
        //    plus beta reduction `(fun (x : Nat) => x) 42 ~> 42` + W_NAT_OP (6 * 7 = 42, 42 / 0 = 0)
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let l2 = b.add_level_succ(l1);
        let prop = b.add_sort(l0);
        let type0 = b.add_sort(l1);
        let type1 = b.add_sort(l2);

        let dep_nat = b.add_dep(DEP_AXIOM, DEP_FLAG_IS_STD_AXIOM, 0, type0, NONE, &[], 0, 0, 0);
        let n_nat = b.add_const(dep_nat, &[]);
        let bv0 = b.add_bvar(0);
        let id_nat_ty = b.add_pi(n_nat, n_nat);
        let id_nat_val = b.add_lam(n_nat, bv0);

        let dep_id = b.add_dep(DEP_DEF, 0, 0, id_nat_ty, id_nat_val, &[], 0, 0, 0);
        let _ = dep_id;

        let ctx_x = b.add_ctx(NONE, n_nat, NONE);
        let t_nat = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_nat, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_nat_in_ctx = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            ctx_x,
            [n_nat, type0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_pi = b.add_step(
            KIND_TYPING,
            T_PI,
            1,
            NONE,
            [id_nat_ty, type0, t_nat, t_nat_in_ctx, NONE, NONE, NONE, NONE],
        );
        let t_bv0 = b.add_step(
            KIND_TYPING,
            T_BVAR,
            0,
            ctx_x,
            [bv0, n_nat, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_lam = b.add_step(
            KIND_TYPING,
            T_LAM,
            1,
            NONE,
            [id_nat_val, id_nat_ty, t_nat, t_bv0, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_DECL,
            D_DECL,
            2,
            NONE,
            [dep_id, t_pi, t_lam, NONE, NONE, NONE, NONE, NONE],
        );

        // Beta reduction: (fun x : Nat => x) 42 ~> 42
        let n42 = b.add_lit_nat_u64(42);
        let app42 = b.add_app(id_nat_val, n42);
        let s_beta = b.add_step(
            KIND_SUBST,
            S_INST,
            0,
            NONE,
            [bv0, n42, n42, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_WHNF,
            W_BETA,
            1,
            NONE,
            [app42, n42, s_beta, NONE, NONE, NONE, NONE, NONE],
        );

        // (W_NAT_OP steps moved to `w_nat_op_is_disabled`: the rule never
        //  accepts since 2026-11-27, so it cannot sit inside an Accept test.)

        // Honest `And.left` Prop projection via T_PROJ_PROOF:
        // ind AndProp : Prop | mk : (h1 : P) -> (h2 : Q) -> AndProp (neither field depended on!)
        let dep_p = b.add_dep(DEP_AXIOM, 0, 0, prop, NONE, &[], 0, 0, 0);
        let n_p = b.add_const(dep_p, &[]);
        let dep_and = b.add_dep(
            DEP_INDUCTIVE,
            DEP_FLAG_IS_PROP_IND,
            0,
            prop,
            NONE,
            &[dep_p + 2],
            0,
            0,
            1,
        );
        let n_and = b.add_const(dep_and, &[]);
        let and_inner = b.add_pi(n_p, n_and);
        let and_ctor_ty = b.add_pi(n_p, and_inner);
        let _dep_and_mk = b.add_dep(
            DEP_CTOR,
            DEP_FLAG_IS_PROP_IND,
            0,
            and_ctor_ty,
            NONE,
            &[],
            dep_and,
            0,
            2,
        );
        let dep_h = b.add_dep(DEP_AXIOM, 0, 0, n_and, NONE, &[], 0, 0, 0);
        let n_h = b.add_const(dep_h, &[]);
        let proj_left = b.add_proj(dep_and, 0, n_h);
        let t_h = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_h, n_and, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_p_prop = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_p, prop, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_TYPING,
            T_PROJ_PROOF,
            1,
            NONE,
            [proj_left, n_p, t_h, t_p_prop, 0, 0, NONE, NONE],
        );

        // Honest C_PROOF_IRREL on Prop
        let dep_hp1 = b.add_dep(DEP_AXIOM, 0, 0, n_p, NONE, &[], 0, 0, 0);
        let dep_hp2 = b.add_dep(DEP_AXIOM, 0, 0, n_p, NONE, &[], 0, 0, 0);
        let n_hp1 = b.add_const(dep_hp1, &[]);
        let n_hp2 = b.add_const(dep_hp2, &[]);
        let t_hp1 = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_hp1, n_p, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let t_hp2 = b.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [n_hp2, n_p, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b.add_step(
            KIND_CONV,
            C_PROOF_IRREL,
            1,
            NONE,
            [n_hp1, n_hp2, t_hp1, t_hp2, t_p_prop, NONE, NONE, NONE],
        );

        let _ = type1;
        assert_accept(&b.build(), "end-to-end typing+beta+natop+proj_proof+proof_irrel");

        // Negative: C_PROOF_IRREL on Type (`Nat : Type`) MUST be rejected!
        let mut b_bad = SbirBuilder::new();
        let bl0 = b_bad.add_level_zero();
        let bl1 = b_bad.add_level_succ(bl0);
        let btype0 = b_bad.add_sort(bl1);
        let bdep_nat = b_bad.add_builtin(BUILTIN_NAT, btype0);
        let bn_nat = b_bad.add_const(bdep_nat, &[]);
        let bn1 = b_bad.add_lit_nat_u64(1);
        let bn2 = b_bad.add_lit_nat_u64(2);
        let bt1 = b_bad.add_step(
            KIND_TYPING,
            T_LIT_NAT,
            0,
            NONE,
            [bn1, bn_nat, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let bt2 = b_bad.add_step(
            KIND_TYPING,
            T_LIT_NAT,
            0,
            NONE,
            [bn2, bn_nat, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        let btnat = b_bad.add_step(
            KIND_TYPING,
            T_CONST,
            0,
            NONE,
            [bn_nat, btype0, NONE, NONE, NONE, NONE, NONE, NONE],
        );
        b_bad.add_step(
            KIND_CONV,
            C_PROOF_IRREL,
            1,
            NONE,
            [bn1, bn2, bt1, bt2, btnat, NONE, NONE, NONE],
        );
        assert_reject(
            &b_bad.build(),
            RejectReason::PremiseMismatch,
            "C_PROOF_IRREL on Type (1 = 2 in Nat)",
        );
    }

    /// Errata 1 (spec §2a): `W_NAT_OP` and `T_LIT_*` bind to builtins.
    /// Builds `Nat : Type` and `mul : Nat → Nat → Nat` as builtins.
    fn nat_and_mul(b: &mut SbirBuilder, mul_id: u32) -> (u32, u32, u32) {
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_nat = b.add_builtin(BUILTIN_NAT, type0);
        let nat = b.add_const(dep_nat, &[]);
        let nat_to_nat = b.add_pi(nat, nat);
        let bin = b.add_pi(nat, nat_to_nat);
        let dep_mul = b.add_builtin(mul_id, bin);
        let mul = b.add_const(dep_mul, &[]);
        (type0, nat, mul)
    }

    #[test]
    fn w_nat_op_binds_to_builtin_head() {
        let build = |claimed: u64, op: u32, head_id: u32| {
            let mut b = SbirBuilder::new();
            let (_t, _nat, mul) = nat_and_mul(&mut b, head_id);
            let n6 = b.add_lit_nat_u64(6);
            let n7 = b.add_lit_nat_u64(7);
            let rhs = b.add_lit_nat_u64(claimed);
            let m6 = b.add_app(mul, n6);
            let lhs = b.add_app(m6, n7);
            b.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [lhs, rhs, op, NONE, NONE, NONE, NONE, NONE]);
            b.build()
        };
        let mul_id = BUILTIN_NAT_OP_BASE + NAT_OP_MUL;
        assert_accept(&build(42, NAT_OP_MUL, mul_id), "builtin mul 6 7 ~> 42");
        assert_reject(&build(43, NAT_OP_MUL, mul_id), RejectReason::PremiseMismatch, "builtin mul 6 7 ~> 43");
        // The builtin designated MUL cannot be used as ADD.
        assert_reject(&build(13, NAT_OP_ADD, mul_id), RejectReason::PremiseMismatch, "mul used as add");
        // Receipt reports the builtin assumption.
        match check_bytes(&build(42, NAT_OP_MUL, mul_id)) {
            Verdict::Accept(r) => assert!(r.uses_builtins_v1),
            other => panic!("expected Accept, got {:?}", other),
        }
    }

    #[test]
    fn t_lit_nat_requires_builtin_nat() {
        // `LitNat 5 : False` was accepted before errata 1.
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        let dep_false = b.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, prop, NONE, &[], 0, 0, 0);
        let c_false = b.add_const(dep_false, &[]);
        let n5 = b.add_lit_nat_u64(5);
        b.add_step(KIND_TYPING, T_LIT_NAT, 0, NONE, [n5, c_false, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b.build(), RejectReason::PremiseMismatch, "LitNat 5 : False");

        let mut b = SbirBuilder::new();
        let (_t, nat, _mul) = nat_and_mul(&mut b, BUILTIN_NAT_OP_BASE + NAT_OP_MUL);
        let n5 = b.add_lit_nat_u64(5);
        b.add_step(KIND_TYPING, T_LIT_NAT, 0, NONE, [n5, nat, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_accept(&b.build(), "LitNat 5 : builtin Nat");
    }

    #[test]
    fn t_lit_dyadic_and_bitstring_require_builtins() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let prop = b.add_sort(l0);
        let dep_false = b.add_dep(DEP_INDUCTIVE, DEP_FLAG_IS_PROP_IND, 0, prop, NONE, &[], 0, 0, 0);
        let c_false = b.add_const(dep_false, &[]);
        let d = b.add_lit_dyadic(0, &[1], 0, &[], 0);
        b.add_step(KIND_TYPING, T_LIT_DYADIC, 0, NONE, [d, c_false, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_reject(&b.build(), RejectReason::PremiseMismatch, "LitDyadic : False");

        let mut b = SbirBuilder::new();
        let (type0, nat, _mul) = nat_and_mul(&mut b, BUILTIN_NAT_OP_BASE + NAT_OP_MUL);
        let dep_dy = b.add_builtin(BUILTIN_DYADIC, type0);
        let dy = b.add_const(dep_dy, &[]);
        let bs_ty = b.add_pi(nat, type0);
        let dep_bs = b.add_builtin(BUILTIN_BITSTRING, bs_ty);
        let bs = b.add_const(dep_bs, &[]);
        let d = b.add_lit_dyadic(0, &[1], 0, &[], 0);
        let n8 = b.add_lit_nat_u64(8);
        let bs8 = b.add_app(bs, n8);
        let lit = b.add_lit_bitstring(8, &[0x57]);
        b.add_step(KIND_TYPING, T_LIT_DYADIC, 0, NONE, [d, dy, NONE, NONE, NONE, NONE, NONE, NONE]);
        b.add_step(KIND_TYPING, T_LIT_BITSTRING, 0, NONE, [lit, bs8, NONE, NONE, NONE, NONE, NONE, NONE]);
        assert_accept(&b.build(), "LitDyadic : builtin Dyadic, LitBitString : builtin BitString 8");
    }

    #[test]
    fn malformed_builtins_rejected() {
        let mk = |f: &dyn Fn(&mut SbirBuilder, u32, u32)| {
            let mut b = SbirBuilder::new();
            let l0 = b.add_level_zero();
            let l1 = b.add_level_succ(l0);
            let type0 = b.add_sort(l1);
            let prop = b.add_sort(l0);
            f(&mut b, type0, prop);
            b.build()
        };
        type Case<'a> = (&'a str, &'a dyn Fn(&mut SbirBuilder, u32, u32));
        let cases: [Case; 7] = [
            ("Nat : Prop", &|b, _t, p| { b.add_builtin(BUILTIN_NAT, p); }),
            ("duplicate Nat", &|b, t, _p| { b.add_builtin(BUILTIN_NAT, t); b.add_builtin(BUILTIN_NAT, t); }),
            ("unknown id", &|b, t, _p| { b.add_builtin(99, t); }),
            ("op without Nat", &|b, t, _p| { b.add_builtin(BUILTIN_NAT_OP_BASE + NAT_OP_ADD, t); }),
            ("builtin with a value", &|b, t, _p| {
                let v = b.add_lit_nat_u64(1);
                b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN, 0, t, v, &[], BUILTIN_NAT, 0, 0);
            }),
            ("builtin with extra flag", &|b, t, _p| {
                b.add_dep(DEP_AXIOM, DEP_FLAG_BUILTIN | DEP_FLAG_IS_STD_AXIOM, 0, t, NONE, &[], BUILTIN_NAT, 0, 0);
            }),
            ("op with wrong type", &|b, t, _p| {
                let dn = b.add_builtin(BUILTIN_NAT, t);
                let nat = b.add_const(dn, &[]);
                let wrong = b.add_pi(nat, nat); // binary op needs Nat → Nat → Nat
                b.add_builtin(BUILTIN_NAT_OP_BASE + NAT_OP_ADD, wrong);
            }),
        ];
        for (label, f) in cases.iter() {
            assert_reject(&mk(*f), RejectReason::BadDecl, label);
        }
    }

    /// Regression for the unsoundness found 2026-11-27: with `W_NAT_OP`
    /// accepting on arithmetic alone, one opaque axiom `c` could be claimed to
    /// reduce `c 6 7` to 42 (MUL) and to 13 (ADD); C_WHNF + C_SYM + C_TRANS
    /// then gave `42 ≡ 13`, and the checker ACCEPTED it. With errata 1 the
    /// head must be a builtin, so this certificate is rejected.
    #[test]
    fn regression_w_nat_op_head_unbound_42_eq_13() {
        let mut b = SbirBuilder::new();
        let l0 = b.add_level_zero();
        let l1 = b.add_level_succ(l0);
        let type0 = b.add_sort(l1);
        let dep_c = b.add_dep(DEP_AXIOM, 0, 0, type0, NONE, &[], 0, 0, 0);
        let c = b.add_const(dep_c, &[]);
        let n6 = b.add_lit_nat_u64(6);
        let n7 = b.add_lit_nat_u64(7);
        let n42 = b.add_lit_nat_u64(42);
        let n13 = b.add_lit_nat_u64(13);
        let c6 = b.add_app(c, n6);
        let lhs = b.add_app(c6, n7);
        let s0 = b.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [lhs, n42, NAT_OP_MUL, NONE, NONE, NONE, NONE, NONE]);
        let s1 = b.add_step(KIND_WHNF, W_NAT_OP, 0, NONE, [lhs, n13, NAT_OP_ADD, NONE, NONE, NONE, NONE, NONE]);
        let s2 = b.add_step(KIND_CONV, C_WHNF, 1, NONE, [lhs, n42, s0, NONE, NONE, NONE, NONE, NONE]);
        let s3 = b.add_step(KIND_CONV, C_WHNF, 1, NONE, [lhs, n13, s1, NONE, NONE, NONE, NONE, NONE]);
        let s4 = b.add_step(KIND_CONV, C_SYM, 2, NONE, [n42, lhs, s2, NONE, NONE, NONE, NONE, NONE]);
        b.add_step(KIND_CONV, C_TRANS, 3, NONE, [n42, n13, s4, s3, NONE, NONE, NONE, NONE]);
        let bytes = b.build();
        if let Verdict::Accept(_) = check_bytes(&bytes) {
            panic!("checker accepted 42 ≡ 13 derived from an unbound W_NAT_OP head");
        }
    }

    /// Errata 2 (spec §3.5): E_EVAL's lhs must be the same literal as its rhs.
    /// The old shipped fixture asserted, via C_EVAL, LitBitString(0x57) ≡
    /// LitNat(1) for a CLMUL program that evaluates to `true`; that is rejected.
    #[test]
    fn regression_e_eval_lhs_unbound() {
        let build = |honest: bool| {
            let mut b = SbirBuilder::new();
            b.flags = HEADER_FLAG_HAS_E_EVAL;
            b.add_engine(ENGINE_EXACT_VM_V1, 1, 64);
            let bs_a = b.add_bitstring(256, &[0x57, 0, 0, 0, 0, 0, 0, 0]);
            let bs_b = b.add_bitstring(256, &[0x83, 0, 0, 0, 0, 0, 0, 0]);
            let bs_exp = b.add_bitstring(256, &[0x2b79, 0, 0, 0, 0, 0, 0, 0]);
            let n_lhs = if honest {
                b.add_lit_nat_u64(1)
            } else {
                b.add_lit_bitstring(256, &[0x57, 0, 0, 0, 0, 0, 0, 0])
            };
            let n_rhs = b.add_lit_nat_u64(1);
            b.add_vm_instr(VM_LOAD_BS, 0, bs_a, 0);
            b.add_vm_instr(VM_LOAD_BS, 1, bs_b, 0);
            b.add_vm_instr(VM_BV_CLMUL, 2, 0, 1);
            b.add_vm_instr(VM_LOAD_BS, 3, bs_exp, 0);
            b.add_vm_instr(VM_BV_EQ, 4, 2, 3);
            let e = b.add_step(KIND_EVAL, E_EVAL, 0, NONE, [n_lhs, n_rhs, ENGINE_EXACT_VM_V1, 0, 5, 10, NONE, NONE]);
            b.add_step(KIND_CONV, C_EVAL, 1, NONE, [n_lhs, n_rhs, e, NONE, NONE, NONE, NONE, NONE]);
            b.build()
        };
        assert_reject(&build(false), RejectReason::PremiseMismatch, "C_EVAL LitBitString(0x57) ≡ LitNat(1)");
        assert_accept(&build(true), "E_EVAL + C_EVAL with lhs == rhs literal");
    }
}
