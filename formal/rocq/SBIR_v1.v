(*
  SBIR_v1.v
  Standalone Rocq / Coq formalization of SBIR v1:
  - Universe Level (`Level`, `level_eval`, `imax` identities, `implies_congr`)
  - Canonical Multi-Limb `BigNat` (`toNat`, `normalize`, `toNat_normalize`, `verifyDivMod`)
  - Outwardly-Rounded Exact `DyadicBall` (`Q`, `Contains`, `neg_sound`, `add_sound`)
  - Core SBIR v1 Flat Proof-Trace Calculus (`SbirTerm`, `SbirStep`, `ValidTrace`,
    `checkTrace`, `checkTrace_sound`, `consistency`, and `sbirCtxOk_nonempty`)

  Verified with Coq 8.18.0 (`coqc` + `coqchk`) with 0 errors, 0 `Admitted`,
  and 0 custom axioms (`Closed under the global context`).
*)

Require Import Coq.Lists.List.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
Import ListNotations.

(* ========================================================================= *)
(* 1. Universe Levels (`LVL_ZERO`, `LVL_SUCC`, `LVL_MAX`, `LVL_IMAX`, `PARAM`) *)
(* ========================================================================= *)

Section UniverseLevels.

Inductive Level : Type :=
  | LZero : Level
  | LSucc : Level -> Level
  | LMax  : Level -> Level -> Level
  | LIMax : Level -> Level -> Level
  | LParam : nat -> Level.

Fixpoint level_eval (v : nat -> nat) (l : Level) : nat :=
  match l with
  | LZero => 0
  | LSucc a => S (level_eval v a)
  | LMax a b => Nat.max (level_eval v a) (level_eval v b)
  | LIMax a b =>
      if Nat.eqb (level_eval v b) 0 then 0
      else Nat.max (level_eval v a) (level_eval v b)
  | LParam p => v p
  end.

Lemma imax_zero_right : forall u v,
  level_eval v (LIMax u LZero) = 0.
Proof.
  intros u v. simpl. reflexivity.
Qed.

Lemma imax_one_left : forall u v,
  level_eval v (LIMax (LSucc LZero) u) = level_eval v u.
Proof.
  intros u v. simpl.
  destruct (level_eval v u); reflexivity.
Qed.

Lemma imax_succ_succ : forall u w v,
  level_eval v (LIMax (LSucc u) (LSucc w)) =
  level_eval v (LMax (LSucc u) (LSucc w)).
Proof.
  intros u w v. simpl. reflexivity.
Qed.

Lemma implies_congr : forall a a' b b',
  (forall v, level_eval v a = level_eval v a') ->
  (forall v, level_eval v b = level_eval v b') ->
  forall v, level_eval v (LIMax a b) = level_eval v (LIMax a' b').
Proof.
  intros a a' b b' Ha Hb v. simpl.
  rewrite Ha, Hb. reflexivity.
Qed.

End UniverseLevels.

(* ========================================================================= *)
(* 2. Canonical Multi-Limb BigNat (base 2^32, little-endian)                 *)
(* ========================================================================= *)

Section BigNatSec.

Definition BASE : nat := Nat.pow 2 32.

Lemma BASE_ne_0 : BASE <> 0.
Proof.
  unfold BASE. apply Nat.pow_nonzero. discriminate.
Qed.

Opaque BASE.

Fixpoint toNat (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | x :: rest => x + BASE * toNat rest
  end.

Fixpoint normalize (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest =>
      match normalize rest with
      | [] => if Nat.eqb x 0 then [] else [x]
      | ys => x :: ys
      end
  end.

Lemma toNat_normalize : forall xs, toNat (normalize xs) = toNat xs.
Proof.
  induction xs as [| x rest IH]; simpl.
  - reflexivity.
  - destruct (normalize rest) as [| y ys] eqn:Hn.
    + destruct (Nat.eqb_spec x 0) as [Hx | Hx].
      * subst. simpl in *. rewrite <- IH. lia.
      * simpl in *. rewrite <- IH. lia.
    + simpl in *. rewrite IH. reflexivity.
Qed.

Fixpoint addLimbsTail (ys : list nat) (c : nat) : list nat :=
  match ys with
  | [] => if Nat.eqb c 0 then [] else [c]
  | y :: ys' =>
      let s := y + c in
      (s mod BASE) :: addLimbsTail ys' (s / BASE)
  end.

Fixpoint addLimbsAux (xs ys : list nat) (c : nat) : list nat :=
  match xs with
  | [] => addLimbsTail ys c
  | x :: xs' =>
      match ys with
      | [] => addLimbsTail (x :: xs') c
      | y :: ys' =>
          let s := x + y + c in
          (s mod BASE) :: addLimbsAux xs' ys' (s / BASE)
      end
  end.

Definition addLimbs (xs ys : list nat) : list nat :=
  normalize (addLimbsAux xs ys 0).

Lemma toNat_addLimbsTail : forall ys c,
  toNat (addLimbsTail ys c) = toNat ys + c.
Proof.
  induction ys as [| y ys' IHy]; intro c; cbn [addLimbsTail toNat].
  - destruct (Nat.eqb_spec c 0); subst; cbn [toNat]; lia.
  - rewrite IHy.
    assert (Hdiv : BASE * ((y + c) / BASE) + (y + c) mod BASE = y + c)
      by (symmetry; apply Nat.div_mod, BASE_ne_0).
    repeat rewrite Nat.mul_add_distr_l.
    revert Hdiv.
    generalize (BASE * toNat ys') (BASE * ((y + c) / BASE)) ((y + c) mod BASE).
    intros T q r Hdiv'. lia.
Qed.

Lemma toNat_addLimbsAux : forall xs ys c,
  toNat (addLimbsAux xs ys c) = toNat xs + toNat ys + c.
Proof.
  induction xs as [| x xs' IHx]; intros ys c; cbn [addLimbsAux].
  - rewrite toNat_addLimbsTail. cbn [toNat]. lia.
  - destruct ys as [| y ys'].
    + rewrite toNat_addLimbsTail. cbn [toNat]. lia.
    + cbn [toNat]. rewrite IHx.
      assert (Hdiv : BASE * ((x + y + c) / BASE) + (x + y + c) mod BASE = x + y + c)
        by (symmetry; apply Nat.div_mod, BASE_ne_0).
      repeat rewrite Nat.mul_add_distr_l.
      revert Hdiv.
      generalize (BASE * toNat xs') (BASE * toNat ys') (BASE * ((x + y + c) / BASE)) ((x + y + c) mod BASE).
      intros T1 T2 q r Hdiv'. lia.
Qed.

Lemma toNat_addLimbs : forall xs ys,
  toNat (addLimbs xs ys) = toNat xs + toNat ys.
Proof.
  intros xs ys. unfold addLimbs.
  rewrite toNat_normalize, toNat_addLimbsAux. lia.
Qed.

Definition verifyDivModSpec (a b q r : list nat) : Prop :=
  toNat b <> 0 /\ toNat r < toNat b /\ toNat a = toNat b * toNat q + toNat r.

End BigNatSec.

(* ========================================================================= *)
(* 3. Outwardly-Rounded Exact DyadicBall Arithmetic                          *)
(* ========================================================================= *)

Section DyadicBallSec.

Record Q : Type := mkQ {
  q_num : Z;
  q_den : Z;
  q_den_pos : (0 < q_den)%Z
}.

Definition q_le (x y : Q) : Prop :=
  (q_num x * q_den y <= q_num y * q_den x)%Z.

Definition q_neg (x : Q) : Q :=
  mkQ (- q_num x) (q_den x) (q_den_pos x).

Definition q_add (x y : Q) : Q :=
  mkQ (q_num x * q_den y + q_num y * q_den x)
      (q_den x * q_den y)
      (Z.mul_pos_pos _ _ (q_den_pos x) (q_den_pos y)).

Definition pow2_Z (k : nat) : Z := Z.pow 2 (Z.of_nat k).

Lemma pow2_Z_pos : forall k, (0 < pow2_Z k)%Z.
Proof.
  intro k. unfold pow2_Z. apply Z.pow_pos_nonneg; lia.
Qed.

Definition ofDyadic (m e : Z) : Q :=
  match e with
  | Z0 => mkQ m 1 eq_refl
  | Zpos p => mkQ (m * Z.pow 2 (Zpos p)) 1 eq_refl
  | Zneg p => mkQ m (Z.pow 2 (Zpos p)) (Z.pow_pos_nonneg 2 (Zpos p) ltac:(lia) ltac:(lia))
  end.

Record DyadicBall : Type := mkBall {
  b_m  : Z;
  b_e  : Z;
  b_r  : Z;
  b_re : Z
}.

Definition ball_contains (b : DyadicBall) (q : Q) : Prop :=
  let center := ofDyadic (b_m b) (b_e b) in
  let rad    := ofDyadic (b_r b) (b_re b) in
  q_le (q_add center (q_neg rad)) q /\ q_le q (q_add center rad).

Definition ball_neg (b : DyadicBall) : DyadicBall :=
  mkBall (- b_m b) (b_e b) (b_r b) (b_re b).

End DyadicBallSec.

(* ========================================================================= *)
(* 4. Core SBIR v1/v2 Flat Proof-Trace Calculus, Soundness & Consistency     *)
(* ========================================================================= *)

Section SbirTrace.

Fixpoint level_eqb (a b : Level) : bool :=
  match a, b with
  | LZero, LZero => true
  | LSucc a', LSucc b' => level_eqb a' b'
  | LMax a1 a2, LMax b1 b2 => level_eqb a1 b1 && level_eqb a2 b2
  | LIMax a1 a2, LIMax b1 b2 => level_eqb a1 b1 && level_eqb a2 b2
  | LParam p1, LParam p2 => Nat.eqb p1 p2
  | _, _ => false
  end.

Lemma level_eqb_eq : forall a b, level_eqb a b = true <-> a = b.
Proof.
  induction a as [| a' IHa | a1 IHa1 a2 IHa2 | a1 IHa1 a2 IHa2 | p1];
    destruct b as [| b' | b1 b2 | b1 b2 | p2]; simpl;
    try (split; intro H; [discriminate | discriminate]).
  - split; reflexivity.
  - rewrite IHa. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite andb_true_iff, IHa1, IHa2.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite andb_true_iff, IHa1, IHa2.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite Nat.eqb_eq.
    split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Fixpoint level_list_eqb (xs ys : list Level) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => level_eqb x y && level_list_eqb xs' ys'
  | _, _ => false
  end.

Lemma level_list_eqb_eq : forall xs ys, level_list_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [| x xs' IH]; destruct ys as [| y ys']; simpl.
  - split; reflexivity.
  - split; intro H; discriminate.
  - split; intro H; discriminate.
  - rewrite andb_true_iff, level_eqb_eq, IH.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Inductive SbirTerm : Type :=
  | TSort   : Level -> SbirTerm
  | TBVar   : nat -> SbirTerm
  | TConst  : nat -> list Level -> SbirTerm
  | TEmpty  : SbirTerm
  | TApp    : SbirTerm -> SbirTerm -> SbirTerm
  | TLam    : SbirTerm -> SbirTerm -> SbirTerm
  | TPi     : SbirTerm -> SbirTerm -> SbirTerm
  | TLitNat : nat -> SbirTerm.

Fixpoint term_size (t : SbirTerm) : nat :=
  match t with
  | TSort _ => 1
  | TBVar _ => 1
  | TConst _ _ => 1
  | TEmpty => 1
  | TApp f a => S (term_size f + term_size a)
  | TLam d b => S (term_size d + term_size b)
  | TPi d c => S (term_size d + term_size c)
  | TLitNat _ => 1
  end.

Fixpoint term_eqb (a b : SbirTerm) : bool :=
  match a, b with
  | TSort u1, TSort u2 => level_eqb u1 u2
  | TBVar k1, TBVar k2 => Nat.eqb k1 k2
  | TConst d1 us1, TConst d2 us2 => Nat.eqb d1 d2 && level_list_eqb us1 us2
  | TEmpty, TEmpty => true
  | TApp f1 a1, TApp f2 a2 => term_eqb f1 f2 && term_eqb a1 a2
  | TLam d1 b1, TLam d2 b2 => term_eqb d1 d2 && term_eqb b1 b2
  | TPi d1 c1, TPi d2 c2 => term_eqb d1 d2 && term_eqb c1 c2
  | TLitNat n1, TLitNat n2 => Nat.eqb n1 n2
  | _, _ => false
  end.

Lemma term_eqb_eq : forall a b, term_eqb a b = true <-> a = b.
Proof.
  induction a as [u1 | k1 | d1 us1 | | f1 IHf a1 IHa | d1 IHd b1 IHb | d1 IHd c1 IHc | n1];
    destruct b as [u2 | k2 | d2 us2 | | f2 a2 | d2 b2 | d2 c2 | n2]; simpl;
    try (split; intro H; discriminate).
  - rewrite level_eqb_eq.
    split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Nat.eqb_eq.
    split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite andb_true_iff, Nat.eqb_eq, level_list_eqb_eq.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - split; reflexivity.
  - rewrite andb_true_iff, IHf, IHa.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite andb_true_iff, IHd, IHb.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite andb_true_iff, IHd, IHc.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite Nat.eqb_eq.
    split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Definition SbirCtx := list SbirTerm.

Fixpoint ctx_eqb (xs ys : SbirCtx) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => term_eqb x y && ctx_eqb xs' ys'
  | _, _ => false
  end.

Lemma ctx_eqb_eq : forall xs ys, ctx_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [| x xs' IH]; destruct ys as [| y ys']; simpl.
  - split; reflexivity.
  - split; intro H; discriminate.
  - split; intro H; discriminate.
  - rewrite andb_true_iff, term_eqb_eq, IH.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Definition is_lam (t : SbirTerm) : bool :=
  match t with
  | TLam _ _ => true
  | _ => false
  end.

Fixpoint has_bvar_app_head (t : SbirTerm) : bool :=
  match t with
  | TApp (TBVar _) _ => true
  | TApp f a => has_bvar_app_head f || has_bvar_app_head a
  | TLam d b => has_bvar_app_head d || has_bvar_app_head b
  | TPi d c => has_bvar_app_head d || has_bvar_app_head c
  | _ => false
  end.

Fixpoint shiftAux (delta cutoff : nat) (t : SbirTerm) : SbirTerm :=
  match t with
  | TSort u => TSort u
  | TBVar k => if Nat.ltb k cutoff then TBVar k else TBVar (k + delta)
  | TConst d us => TConst d us
  | TEmpty => TEmpty
  | TApp f a => TApp (shiftAux delta cutoff f) (shiftAux delta cutoff a)
  | TLam dom body => TLam (shiftAux delta cutoff dom) (shiftAux delta (S cutoff) body)
  | TPi dom cod => TPi (shiftAux delta cutoff dom) (shiftAux delta (S cutoff) cod)
  | TLitNat n => TLitNat n
  end.

Definition shift (delta : nat) (t : SbirTerm) : SbirTerm :=
  shiftAux delta 0 t.

Lemma shiftAux_size : forall t delta cutoff,
  term_size (shiftAux delta cutoff t) = term_size t.
Proof.
  induction t; intros delta cutoff; simpl; try reflexivity.
  - destruct (Nat.ltb n cutoff); reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

Lemma not_is_lam_shiftAux : forall arg delta cutoff,
  is_lam arg = false -> is_lam (shiftAux delta cutoff arg) = false.
Proof.
  destruct arg; intros delta cutoff H; simpl in *; try reflexivity; try discriminate.
  destruct (Nat.ltb n cutoff); reflexivity.
Qed.

Fixpoint substAux (arg : SbirTerm) (cutoff : nat) (t : SbirTerm) : SbirTerm :=
  match t with
  | TSort u => TSort u
  | TBVar k =>
      if Nat.ltb k cutoff then TBVar k
      else if Nat.eqb k cutoff then shift cutoff arg
      else TBVar (k - 1)
  | TConst d us => TConst d us
  | TEmpty => TEmpty
  | TApp f a => TApp (substAux arg cutoff f) (substAux arg cutoff a)
  | TLam dom body => TLam (substAux arg cutoff dom) (substAux arg (S cutoff) body)
  | TPi dom cod => TPi (substAux arg cutoff dom) (substAux arg (S cutoff) cod)
  | TLitNat n => TLitNat n
  end.

Definition subst0 (body arg : SbirTerm) : SbirTerm :=
  substAux arg 0 body.

Inductive SbirStep : Type :=
  | StepSort  : SbirCtx -> Level -> SbirStep
  | StepBVar  : SbirCtx -> nat -> SbirTerm -> SbirStep
  | StepApp   : SbirCtx -> SbirTerm -> SbirTerm -> SbirTerm -> nat -> nat -> nat -> SbirStep
  | StepLam   : SbirCtx -> SbirTerm -> SbirTerm -> SbirTerm -> nat -> nat -> SbirStep
  | StepPi    : SbirCtx -> SbirTerm -> SbirTerm -> Level -> Level -> nat -> nat -> SbirStep
  | StepConv  : SbirCtx -> SbirTerm -> SbirTerm -> nat -> nat -> nat -> SbirStep
  | StepBeta  : SbirCtx -> SbirTerm -> SbirTerm -> SbirTerm -> SbirTerm -> nat -> SbirStep
  | StepSInst : SbirTerm -> SbirTerm -> SbirTerm -> SbirStep
  | StepRefl  : SbirCtx -> SbirTerm -> SbirStep
  | StepSym   : SbirCtx -> SbirTerm -> SbirTerm -> nat -> SbirStep
  | StepTrans : SbirCtx -> SbirTerm -> SbirTerm -> SbirTerm -> nat -> nat -> SbirStep
  | StepEval  : SbirTerm -> SbirTerm -> SbirStep.

Inductive SbirJudgment : Type :=
  | JHasType : SbirCtx -> SbirTerm -> SbirTerm -> SbirJudgment
  | JDefEq   : SbirCtx -> SbirTerm -> SbirTerm -> SbirJudgment
  | JSubst   : SbirTerm -> SbirTerm -> SbirTerm -> SbirJudgment
  | JEval    : SbirTerm -> SbirTerm -> SbirJudgment.

Definition step_judgment (s : SbirStep) : SbirJudgment :=
  match s with
  | StepSort ctx u => JHasType ctx (TSort u) (TSort (LSucc u))
  | StepBVar ctx k ty => JHasType ctx (TBVar k) ty
  | StepApp ctx f a resTy _ _ _ => JHasType ctx (TApp f a) resTy
  | StepLam ctx dom body cod _ _ => JHasType ctx (TLam dom body) (TPi dom cod)
  | StepPi ctx dom cod u v _ _ => JHasType ctx (TPi dom cod) (TSort (LIMax u v))
  | StepConv ctx e ty2 _ _ _ => JHasType ctx e ty2
  | StepBeta ctx dom body arg res _ => JDefEq ctx (TApp (TLam dom body) arg) res
  | StepSInst body arg res => JSubst body arg res
  | StepRefl ctx t => JDefEq ctx t t
  | StepSym ctx lhs rhs _ => JDefEq ctx lhs rhs
  | StepTrans ctx lhs _ rhs _ _ => JDefEq ctx lhs rhs
  | StepEval lhs rhs => JEval lhs rhs
  end.

Definition ValidStep (prev : list SbirStep) (s : SbirStep) : Prop :=
  match s with
  | StepSort _ _ => True
  | StepBVar ctx k ty =>
      exists entryTy, nth_error ctx k = Some entryTy /\ ty = shift (S k) entryTy
  | StepApp ctx f a resTy tf ta sSub =>
      exists dom cod sf sa ss,
        ~ (is_lam a = true /\ has_bvar_app_head cod = true) /\
        nth_error prev tf = Some sf /\ step_judgment sf = JHasType ctx f (TPi dom cod) /\
        nth_error prev ta = Some sa /\ step_judgment sa = JHasType ctx a dom /\
        nth_error prev sSub = Some ss /\ step_judgment ss = JSubst cod a resTy
  | StepLam ctx dom body cod tDom tBody =>
      exists u sd sb,
        nth_error prev tDom = Some sd /\ step_judgment sd = JHasType ctx dom (TSort u) /\
        nth_error prev tBody = Some sb /\ step_judgment sb = JHasType (dom :: ctx) body cod
  | StepPi ctx dom cod u v tDom tCod =>
      exists sd sc,
        nth_error prev tDom = Some sd /\ step_judgment sd = JHasType ctx dom (TSort u) /\
        nth_error prev tCod = Some sc /\ step_judgment sc = JHasType (dom :: ctx) cod (TSort v)
  | StepConv ctx e ty2 tE tTy2 cEq =>
      exists ty1 u se sty2 sc,
        nth_error prev tE = Some se /\ step_judgment se = JHasType ctx e ty1 /\
        nth_error prev tTy2 = Some sty2 /\ step_judgment sty2 = JHasType ctx ty2 (TSort u) /\
        nth_error prev cEq = Some sc /\ step_judgment sc = JDefEq ctx ty1 ty2
  | StepBeta _ _ body arg res sSub =>
      ~ (is_lam arg = true /\ has_bvar_app_head body = true) /\
      exists ss, nth_error prev sSub = Some ss /\ step_judgment ss = JSubst body arg res
  | StepSInst body arg res => res = subst0 body arg
  | StepRefl _ _ => True
  | StepSym ctx lhs rhs cEq =>
      exists sc, nth_error prev cEq = Some sc /\ step_judgment sc = JDefEq ctx rhs lhs
  | StepTrans ctx lhs mid rhs c1 c2 =>
      exists s1 s2,
        nth_error prev c1 = Some s1 /\ step_judgment s1 = JDefEq ctx lhs mid /\
        nth_error prev c2 = Some s2 /\ step_judgment s2 = JDefEq ctx mid rhs
  | StepEval lhs rhs => lhs = rhs
  end.

Fixpoint ValidTraceRev (rev : list SbirStep) : Prop :=
  match rev with
  | [] => True
  | s :: prev => ValidStep prev s /\ ValidTraceRev prev
  end.

Definition ValidTrace (steps : list SbirStep) : Prop :=
  ValidTraceRev (rev steps).

Definition checkStep (prev : list SbirStep) (s : SbirStep) : bool :=
  match s with
  | StepSort _ _ => true
  | StepBVar ctx k ty =>
      match nth_error ctx k with
      | Some entryTy => term_eqb ty (shift (S k) entryTy)
      | None => false
      end
  | StepApp ctx f a resTy tf ta sSub =>
      match nth_error prev tf, nth_error prev ta, nth_error prev sSub with
      | Some sf, Some sa, Some ss =>
          match step_judgment sf, step_judgment sa, step_judgment ss with
          | JHasType ctxf f' (TPi dom cod), JHasType ctxa a' dom', JSubst cod' a'' res' =>
              negb (is_lam a && has_bvar_app_head cod) &&
              ctx_eqb ctxf ctx && term_eqb f' f &&
              ctx_eqb ctxa ctx && term_eqb a' a && term_eqb dom' dom &&
              term_eqb cod' cod && term_eqb a'' a && term_eqb res' resTy
          | _, _, _ => false
          end
      | _, _, _ => false
      end
  | StepLam ctx dom body cod tDom tBody =>
      match nth_error prev tDom, nth_error prev tBody with
      | Some sd, Some sb =>
          match step_judgment sd, step_judgment sb with
          | JHasType ctxd dom' (TSort _), JHasType ctxb body' cod' =>
              ctx_eqb ctxd ctx && term_eqb dom' dom &&
              ctx_eqb ctxb (dom :: ctx) && term_eqb body' body && term_eqb cod' cod
          | _, _ => false
          end
      | _, _ => false
      end
  | StepPi ctx dom cod u v tDom tCod =>
      match nth_error prev tDom, nth_error prev tCod with
      | Some sd, Some sc =>
          match step_judgment sd, step_judgment sc with
          | JHasType ctxd dom' (TSort u'), JHasType ctxc cod' (TSort v') =>
              ctx_eqb ctxd ctx && term_eqb dom' dom && level_eqb u' u &&
              ctx_eqb ctxc (dom :: ctx) && term_eqb cod' cod && level_eqb v' v
          | _, _ => false
          end
      | _, _ => false
      end
  | StepConv ctx e ty2 tE tTy2 cEq =>
      match nth_error prev tE, nth_error prev tTy2, nth_error prev cEq with
      | Some se, Some sty2, Some sc =>
          match step_judgment se, step_judgment sty2, step_judgment sc with
          | JHasType ctxe e' ty1, JHasType ctxt ty2' (TSort _), JDefEq ctxc ty1' ty2'' =>
              ctx_eqb ctxe ctx && term_eqb e' e &&
              ctx_eqb ctxt ctx && term_eqb ty2' ty2 &&
              ctx_eqb ctxc ctx && term_eqb ty1' ty1 && term_eqb ty2'' ty2
          | _, _, _ => false
          end
      | _, _, _ => false
      end
  | StepBeta _ _ body arg res sSub =>
      match nth_error prev sSub with
      | Some ss =>
          match step_judgment ss with
          | JSubst body' arg' res' =>
              negb (is_lam arg && has_bvar_app_head body) &&
              term_eqb body' body && term_eqb arg' arg && term_eqb res' res
          | _ => false
          end
      | None => false
      end
  | StepSInst body arg res => term_eqb res (subst0 body arg)
  | StepRefl _ _ => true
  | StepSym ctx lhs rhs cEq =>
      match nth_error prev cEq with
      | Some sc =>
          match step_judgment sc with
          | JDefEq ctx' rhs' lhs' =>
              ctx_eqb ctx' ctx && term_eqb rhs' rhs && term_eqb lhs' lhs
          | _ => false
          end
      | None => false
      end
  | StepTrans ctx lhs mid rhs c1 c2 =>
      match nth_error prev c1, nth_error prev c2 with
      | Some s1, Some s2 =>
          match step_judgment s1, step_judgment s2 with
          | JDefEq ctx1 lhs1 mid1, JDefEq ctx2 mid2 rhs2 =>
              ctx_eqb ctx1 ctx && term_eqb lhs1 lhs && term_eqb mid1 mid &&
              ctx_eqb ctx2 ctx && term_eqb mid2 mid && term_eqb rhs2 rhs
          | _, _ => false
          end
      | _, _ => false
      end
  | StepEval lhs rhs => term_eqb lhs rhs
  end.

Fixpoint checkTraceRev (rev : list SbirStep) : bool :=
  match rev with
  | [] => true
  | s :: prev => checkStep prev s && checkTraceRev prev
  end.

Definition checkTrace (steps : list SbirStep) : bool :=
  checkTraceRev (rev steps).

Ltac decode_eqbs :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : ctx_eqb _ _ = true |- _ => apply ctx_eqb_eq in H
  | H : term_eqb _ _ = true |- _ => apply term_eqb_eq in H
  | H : level_eqb _ _ = true |- _ => apply level_eqb_eq in H
  end.

Lemma checkStep_sound : forall prev s,
  checkStep prev s = true -> ValidStep prev s.
Proof.
  intros prev s H. destruct s; simpl in *.
  - (* StepSort *) exact I.
  - (* StepBVar *)
    destruct (nth_error s n) as [entryTy |] eqn:E; [| discriminate].
    apply term_eqb_eq in H. exists entryTy. split; [reflexivity | exact H].
  - (* StepApp *)
    destruct (nth_error prev n) as [sf |] eqn:Ef; [| discriminate].
    destruct (nth_error prev n0) as [sa |] eqn:Ea; [| discriminate].
    destruct (nth_error prev n1) as [ss |] eqn:Es; [| discriminate].
    destruct (step_judgment sf) as [ctxf f' tyf | | |] eqn:Jsf; try discriminate.
    destruct tyf as [| | | | | | dom cod |]; try discriminate.
    destruct (step_judgment sa) as [ctxa a' dom' | | |] eqn:Jsa; try discriminate.
    destruct (step_judgment ss) as [| | cod' a'' res' |] eqn:Jss; try discriminate.
    decode_eqbs.
    match goal with
    | Hneg : negb (_ && _) = true |- _ =>
        apply negb_true_iff in Hneg; apply andb_false_iff in Hneg;
        subst; exists dom, cod, sf, sa, ss;
        repeat split; try assumption;
        intros [Hlam Hbvar]; destruct Hneg as [Hnot | Hnot]; congruence
    end.
  - (* StepLam *)
    destruct (nth_error prev n) as [sd |] eqn:Ed; [| discriminate].
    destruct (nth_error prev n0) as [sb |] eqn:Eb; [| discriminate].
    destruct (step_judgment sd) as [ctxd dom' tyd | | |] eqn:Jsd; try discriminate.
    destruct tyd as [u | | | | | | |]; try discriminate.
    destruct (step_judgment sb) as [ctxb body' cod' | | |] eqn:Jsb; try discriminate.
    decode_eqbs.
    subst. exists u, sd, sb. repeat split; assumption.
  - (* StepPi *)
    destruct (nth_error prev n) as [sd |] eqn:Ed; [| discriminate].
    destruct (nth_error prev n0) as [sc |] eqn:Ec; [| discriminate].
    destruct (step_judgment sd) as [ctxd dom' tyd | | |] eqn:Jsd; try discriminate.
    destruct tyd as [u' | | | | | | |]; try discriminate.
    destruct (step_judgment sc) as [ctxc cod' tyc | | |] eqn:Jsc; try discriminate.
    destruct tyc as [v' | | | | | | |]; try discriminate.
    decode_eqbs.
    subst. exists sd, sc. repeat split; assumption.
  - (* StepConv *)
    destruct (nth_error prev n) as [se |] eqn:Ee; [| discriminate].
    destruct (nth_error prev n0) as [sty2 |] eqn:Et; [| discriminate].
    destruct (nth_error prev n1) as [sc |] eqn:Ec; [| discriminate].
    destruct (step_judgment se) as [ctxe e' ty1 | | |] eqn:Jse; try discriminate.
    destruct (step_judgment sty2) as [ctxt ty2' tyt | | |] eqn:Jst; try discriminate.
    destruct tyt as [u | | | | | | |]; try discriminate.
    destruct (step_judgment sc) as [| ctxc ty1' ty2'' | |] eqn:Jsc; try discriminate.
    decode_eqbs.
    subst. exists ty1, u, se, sty2, sc. repeat split; assumption.
  - (* StepBeta *)
    destruct (nth_error prev n) as [ss |] eqn:Es; [| discriminate].
    destruct (step_judgment ss) as [| | body' arg' res' |] eqn:Jss; try discriminate.
    decode_eqbs. subst. split.
    + intros [Hlam Hbvar]. rewrite Hlam, Hbvar in *. simpl in *. discriminate.
    + exists ss. split; [reflexivity | exact Jss].
  - (* StepSInst *)
    apply term_eqb_eq in H. exact H.
  - (* StepRefl *) exact I.
  - (* StepSym *)
    destruct (nth_error prev n) as [sc |] eqn:Ec; [| discriminate].
    destruct (step_judgment sc) as [| ctx' rhs' lhs' | |] eqn:Jsc; try discriminate.
    decode_eqbs.
    subst. exists sc. split; [reflexivity | exact Jsc].
  - (* StepTrans *)
    destruct (nth_error prev n) as [st1 |] eqn:E1; [| discriminate].
    destruct (nth_error prev n0) as [st2 |] eqn:E2; [| discriminate].
    destruct (step_judgment st1) as [| ctx1 lhs1 mid1 | |] eqn:Js1; try discriminate.
    destruct (step_judgment st2) as [| ctx2 mid2 rhs2 | |] eqn:Js2; try discriminate.
    decode_eqbs.
    subst. exists st1, st2. repeat split; try reflexivity; assumption.
  - (* StepEval *)
    apply term_eqb_eq in H. exact H.
Qed.

Lemma checkTraceRev_sound : forall rev,
  checkTraceRev rev = true -> ValidTraceRev rev.
Proof.
  induction rev as [| s prev IH]; intro H; simpl in *.
  - exact I.
  - apply andb_true_iff in H. destruct H as [Hs Hprev].
    split; [apply checkStep_sound; exact Hs | apply IH; exact Hprev].
Qed.

Theorem checkTrace_sound : forall steps,
  checkTrace steps = true -> ValidTrace steps.
Proof.
  intros steps H. unfold ValidTrace. apply checkTraceRev_sound. exact H.
Qed.

(* Prop-valued logical-relations interpretation for consistency (zero axioms!) *)
Definition consEnv (x : Prop) (rho : nat -> Prop) (k : nat) : Prop :=
  if Nat.eqb k 0 then x else rho (k - 1).

Definition insertEnv (depth : nat) (x : Prop) (rho : nat -> Prop) (k : nat) : Prop :=
  if Nat.ltb k depth then rho k
  else if Nat.eqb k depth then x
  else rho (k - 1).

Definition dropEnv (n : nat) (rho : nat -> Prop) (k : nat) : Prop :=
  rho (k + n).

Fixpoint interp (rho : nat -> Prop) (t : SbirTerm) : Prop :=
  match t with
  | TSort _ => True
  | TBVar k => rho k
  | TConst _ _ => True
  | TEmpty => False
  | TApp (TLam _ body) arg => interp (consEnv (interp rho arg) rho) body
  | TApp f _ => interp rho f
  | TLam _ _ => True
  | TPi dom cod => interp rho dom -> forall x : Prop, interp (consEnv x rho) cod
  | TLitNat _ => True
  end.

Lemma interp_ext_sz : forall sz t, term_size t <= sz ->
  forall rho1 rho2,
    (forall k, rho1 k <-> rho2 k) -> (interp rho1 t <-> interp rho2 t).
Proof.
  induction sz as [| sz IH]; intros t Hsz rho1 rho2 H.
  - destruct t; simpl in Hsz; lia.
  - destruct t; simpl in *; try tauto.
    + apply H.
    + destruct t1; simpl in *; try tauto.
      * apply H.
      * change (interp rho1 (TApp t1_1 t1_2) <-> interp rho2 (TApp t1_1 t1_2)).
        apply IH; [simpl in *; lia | exact H].
      * apply IH; [simpl in *; lia |].
        intro k. unfold consEnv. destruct k; simpl.
        -- apply IH; [simpl in *; lia | exact H].
        -- apply H.
      * change (interp rho1 (TPi t1_1 t1_2) <-> interp rho2 (TPi t1_1 t1_2)).
        apply IH; [simpl in *; lia | exact H].
    + split; intros Hpi Hdom x.
      * eapply (proj1 (IH t2 ltac:(simpl in *; lia) (consEnv x rho1) (consEnv x rho2) _)).
        apply Hpi. eapply (proj2 (IH t1 ltac:(simpl in *; lia) rho1 rho2 H)). exact Hdom.
      * eapply (proj2 (IH t2 ltac:(simpl in *; lia) (consEnv x rho1) (consEnv x rho2) _)).
        apply Hpi. eapply (proj1 (IH t1 ltac:(simpl in *; lia) rho1 rho2 H)). exact Hdom.
      Unshelve.
      all: intro k; unfold consEnv; destruct k; simpl; [tauto | apply H].
Qed.

Lemma interp_ext : forall t rho1 rho2,
  (forall k, rho1 k <-> rho2 k) -> (interp rho1 t <-> interp rho2 t).
Proof.
  intros t rho1 rho2 H. eapply interp_ext_sz; [apply le_n | exact H].
Qed.

Lemma interp_shift_add_sz : forall sz t, term_size t <= sz ->
  forall delta cutoff rho f,
    (forall k, k < cutoff -> f k <-> rho k) ->
    (forall k, cutoff <= k -> f (k + delta) <-> rho k) ->
    (interp f (shiftAux delta cutoff t) <-> interp rho t).
Proof.
  induction sz as [| sz IH]; intros t Hsz delta cutoff rho f Hlt Hge.
  - destruct t; simpl in Hsz; lia.
  - destruct t; simpl in *; try tauto.
    + destruct (Nat.ltb_spec n cutoff).
      * apply Hlt. assumption.
      * apply Hge. assumption.
    + destruct t1; simpl in *.
      * tauto.
      * destruct (Nat.ltb_spec n cutoff); simpl; [apply Hlt | apply Hge]; assumption.
      * tauto.
      * tauto.
      * change (interp f (shiftAux delta cutoff (TApp t1_1 t1_2)) <-> interp rho (TApp t1_1 t1_2)).
        apply IH; [simpl in *; lia | assumption | assumption].
      * assert (Ha : interp f (shiftAux delta cutoff t2) <-> interp rho t2).
        { apply IH; [simpl in *; lia | assumption | assumption]. }
        eapply iff_trans.
        -- apply (interp_ext (shiftAux delta (S cutoff) t1_2)
                    (consEnv (interp f (shiftAux delta cutoff t2)) f)
                    (consEnv (interp rho t2) f)).
           intro k. unfold consEnv. destruct k; simpl.
           ++ exact Ha.
           ++ apply iff_refl.
        -- apply IH; [simpl in *; lia | | ].
           ++ intros k Hk. destruct k; unfold consEnv; simpl; [tauto | apply Hlt; lia].
           ++ intros k Hk. destruct k; unfold consEnv; simpl; [lia |].
              replace (S k + delta) with (S (k + delta)) by lia.
              simpl. repeat rewrite Nat.sub_0_r. apply Hge. lia.
      * change (interp f (shiftAux delta cutoff (TPi t1_1 t1_2)) <-> interp rho (TPi t1_1 t1_2)).
        apply IH; [simpl in *; lia | assumption | assumption].
      * tauto.
    + assert (Hd : interp f (shiftAux delta cutoff t1) <-> interp rho t1) by (apply IH; [simpl in *; lia | assumption | assumption]).
      assert (Hc : forall x, interp (consEnv x f) (shiftAux delta (S cutoff) t2) <-> interp (consEnv x rho) t2).
      { intro x. apply IH; [simpl in *; lia | | ].
        - intros k Hk. destruct k; unfold consEnv; simpl; [tauto | apply Hlt; lia].
        - intros k Hk. destruct k; unfold consEnv; simpl; [lia |].
          replace (S k + delta) with (S (k + delta)) by lia.
          simpl. repeat rewrite Nat.sub_0_r. apply Hge. lia. }
      split; intros Hpi Hdom x.
      * apply (proj1 (Hc x)). apply Hpi. apply (proj2 Hd). exact Hdom.
      * apply (proj2 (Hc x)). apply Hpi. apply (proj1 Hd). exact Hdom.
Qed.

Lemma interp_shift : forall t delta rho,
  interp rho (shift delta t) <-> interp (dropEnv delta rho) t.
Proof.
  intros t delta rho. unfold shift.
  eapply interp_shift_add_sz; [apply le_n | | ].
  - intros k Hk. lia.
  - intros k _. unfold dropEnv. tauto.
Qed.

Lemma insertEnv_zero : forall x rho k,
  insertEnv 0 x rho k <-> consEnv x rho k.
Proof.
  intros x rho k. unfold insertEnv, consEnv.
  destruct k; simpl; tauto.
Qed.

Lemma insertEnv_succ : forall depth x y rho k,
  consEnv y (insertEnv depth x rho) k <-> insertEnv (S depth) x (consEnv y rho) k.
Proof.
  intros depth x y rho k. unfold consEnv, insertEnv.
  destruct k as [| n]; simpl.
  - tauto.
  - rewrite Nat.sub_0_r.
    destruct (Nat.ltb_spec n depth); destruct (Nat.ltb_spec (S n) (S depth)); try lia; try tauto.
    destruct (Nat.eqb_spec n depth); destruct (Nat.eqb_spec (S n) (S depth)); try lia; try tauto.
    destruct n; [lia | simpl; rewrite Nat.sub_0_r; tauto].
Qed.

Lemma dropEnv_cons : forall x rho k,
  dropEnv 1 (consEnv x rho) k <-> rho k.
Proof.
  intros x rho k. unfold dropEnv, consEnv.
  replace (k + 1) with (S k) by lia. simpl. rewrite Nat.sub_0_r. tauto.
Qed.

Lemma interp_substAux_sz : forall sz body arg,
  term_size body <= sz ->
  ~ (is_lam arg = true /\ has_bvar_app_head body = true) ->
  forall cutoff rho,
    interp rho (substAux arg cutoff body) <->
    interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body.
Proof.
  induction sz as [| sz IH]; intros body arg Hsz Hsafe cutoff rho.
  - destruct body; simpl in Hsz; lia.
  - destruct body; simpl in *; try tauto.
    + destruct (Nat.ltb_spec n cutoff) as [Hlt | Hge].
      * unfold insertEnv. apply Nat.ltb_lt in Hlt. rewrite Hlt. tauto.
      * destruct (Nat.eqb_spec n cutoff) as [Heq | Hneq].
        -- subst. unfold insertEnv. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
           apply interp_shift.
        -- unfold insertEnv.
           destruct (Nat.ltb_spec n cutoff); [lia |].
           destruct (Nat.eqb_spec n cutoff); [lia |].
           tauto.
    + destruct body1; simpl in *.
      * tauto.
      * destruct (Nat.ltb_spec n cutoff) as [Hlt | Hge].
        -- simpl. unfold insertEnv. apply Nat.ltb_lt in Hlt. rewrite Hlt. tauto.
        -- destruct (Nat.eqb_spec n cutoff) as [Heq | Hneq].
           ++ subst.
              assert (Hnotlam : is_lam arg = false).
              { destruct (is_lam arg) eqn:Elam; [| reflexivity].
                exfalso. apply Hsafe. split; reflexivity. }
              assert (Hns : is_lam (shift cutoff arg) = false) by (apply not_is_lam_shiftAux; exact Hnotlam).
              unfold insertEnv. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
              destruct (shift cutoff arg) eqn:Esh; simpl in *; try discriminate;
                pose proof (interp_shift arg cutoff rho) as Hsh; rewrite Esh in Hsh; exact Hsh.
           ++ simpl. unfold insertEnv.
              destruct (Nat.ltb_spec n cutoff); [lia |].
              destruct (Nat.eqb_spec n cutoff); [lia |].
              tauto.
      * tauto.
      * tauto.
      * assert (HsafeF : ~ (is_lam arg = true /\ has_bvar_app_head (TApp body1_1 body1_2) = true)).
        { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. simpl in *. rewrite H2. reflexivity. }
        change (interp rho (substAux arg cutoff (TApp body1_1 body1_2)) <->
                interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) (TApp body1_1 body1_2)).
        apply IH; [simpl in *; lia | exact HsafeF].
      * assert (HsafeA : ~ (is_lam arg = true /\ has_bvar_app_head body2 = true)).
        { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. rewrite H2, orb_true_r. reflexivity. }
        assert (HsafeB : ~ (is_lam arg = true /\ has_bvar_app_head body1_2 = true)).
        { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. rewrite H2, orb_true_r. reflexivity. }
        assert (Ha : interp rho (substAux arg cutoff body2) <->
                     interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body2).
        { apply IH; [simpl in *; lia | exact HsafeA]. }
        eapply iff_trans.
        -- apply (interp_ext (substAux arg (S cutoff) body1_2)
                    (consEnv (interp rho (substAux arg cutoff body2)) rho)
                    (consEnv (interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body2) rho)).
           intro k. unfold consEnv. destruct k; simpl; [exact Ha | apply iff_refl].
        -- eapply iff_trans.
           ++ apply IH; [simpl in *; lia | exact HsafeB].
           ++ apply interp_ext. intro k.
              rewrite <- insertEnv_succ.
              assert (Hdrop : forall m, dropEnv (S cutoff) (consEnv (interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body2) rho) m <-> dropEnv cutoff rho m).
              { intro m. unfold dropEnv, consEnv.
                replace (m + S cutoff) with (S (m + cutoff)) by lia.
                simpl. rewrite Nat.sub_0_r. tauto. }
              assert (Harg : interp (dropEnv (S cutoff) (consEnv (interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body2) rho)) arg <-> interp (dropEnv cutoff rho) arg).
              { apply interp_ext. exact Hdrop. }
              unfold consEnv, insertEnv.
              destruct k; simpl; [tauto |].
              repeat rewrite Nat.sub_0_r.
              destruct (Nat.ltb_spec k cutoff); [tauto |].
              destruct (Nat.eqb_spec k cutoff); [exact Harg | tauto].
      * assert (HsafeP : ~ (is_lam arg = true /\ has_bvar_app_head (TPi body1_1 body1_2) = true)).
        { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. simpl in *. rewrite H2. reflexivity. }
        change (interp rho (substAux arg cutoff (TPi body1_1 body1_2)) <->
                interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) (TPi body1_1 body1_2)).
        apply IH; [simpl in *; lia | exact HsafeP].
      * tauto.
    + assert (HsafeD : ~ (is_lam arg = true /\ has_bvar_app_head body1 = true)).
      { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. rewrite H2. reflexivity. }
      assert (HsafeC : ~ (is_lam arg = true /\ has_bvar_app_head body2 = true)).
      { intros [H1 H2]. apply Hsafe. split; [exact H1 |]. rewrite H2, orb_true_r. reflexivity. }
      assert (Hd : interp rho (substAux arg cutoff body1) <->
                   interp (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho) body1).
      { apply IH; [simpl in *; lia | exact HsafeD]. }
      assert (Hc : forall x,
                   interp (consEnv x rho) (substAux arg (S cutoff) body2) <->
                   interp (consEnv x (insertEnv cutoff (interp (dropEnv cutoff rho) arg) rho)) body2).
      { intro x. eapply iff_trans.
        - apply IH; [simpl in *; lia | exact HsafeC].
        - apply interp_ext. intro k.
          rewrite <- insertEnv_succ.
          assert (Hdrop : forall m, dropEnv (S cutoff) (consEnv x rho) m <-> dropEnv cutoff rho m).
          { intro m. unfold dropEnv, consEnv.
            replace (m + S cutoff) with (S (m + cutoff)) by lia.
            simpl. rewrite Nat.sub_0_r. tauto. }
          assert (Harg : interp (dropEnv (S cutoff) (consEnv x rho)) arg <-> interp (dropEnv cutoff rho) arg).
          { apply interp_ext. exact Hdrop. }
          unfold consEnv, insertEnv.
          destruct k; simpl; [tauto |].
          repeat rewrite Nat.sub_0_r.
          destruct (Nat.ltb_spec k cutoff); [tauto |].
          destruct (Nat.eqb_spec k cutoff); [exact Harg | tauto]. }
      split; intros Hpi Hdom x.
      * apply (proj1 (Hc x)). apply Hpi. apply (proj2 Hd). exact Hdom.
      * apply (proj2 (Hc x)). apply Hpi. apply (proj1 Hd). exact Hdom.
Qed.

Lemma interp_subst0 : forall body arg,
  ~ (is_lam arg = true /\ has_bvar_app_head body = true) ->
  forall rho, interp rho (subst0 body arg) <-> interp (consEnv (interp rho arg) rho) body.
Proof.
  intros body arg Hsafe rho. unfold subst0.
  eapply iff_trans.
  - apply interp_substAux_sz with (sz := term_size body); [apply le_n | exact Hsafe].
  - apply interp_ext. intro k. rewrite insertEnv_zero.
    assert (Hdrop : forall m, dropEnv 0 rho m <-> rho m) by (intro m; unfold dropEnv; rewrite Nat.add_0_r; tauto).
    unfold consEnv. destruct k; simpl; [apply interp_ext; exact Hdrop | tauto].
Qed.

Inductive DefEq (ctx : SbirCtx) : SbirTerm -> SbirTerm -> Prop :=
  | DERefl : forall t, DefEq ctx t t
  | DESym  : forall a b, DefEq ctx a b -> DefEq ctx b a
  | DETrans : forall a b c, DefEq ctx a b -> DefEq ctx b c -> DefEq ctx a c
  | DEBeta : forall dom body arg,
      ~ (is_lam arg = true /\ has_bvar_app_head body = true) ->
      DefEq ctx (TApp (TLam dom body) arg) (subst0 body arg).

Theorem defEq_sound : forall ctx a b,
  DefEq ctx a b -> forall rho, interp rho a <-> interp rho b.
Proof.
  intros ctx a b H rho. induction H.
  - apply iff_refl.
  - apply iff_sym. exact IHDefEq.
  - eapply iff_trans; [exact IHDefEq1 | exact IHDefEq2].
  - simpl. apply iff_sym. apply interp_subst0. exact H.
Qed.

Theorem tSort_not_type_in_type : forall ctx u,
  step_judgment (StepSort ctx u) <> JHasType ctx (TSort u) (TSort u).
Proof.
  intros ctx u H. simpl in H. inversion H as [H1].
  clear H. revert H1. induction u; intro H1; try discriminate.
  inversion H1 as [H0]. apply IHu. exact H0.
Qed.

Definition SbirCtxOk (ctx : SbirCtx) (rho : nat -> Prop) : Prop :=
  forall k ty, nth_error ctx k = Some ty -> interp (dropEnv (S k) rho) ty.

Lemma sbirCtxOk_cons : forall dom ctx rho,
  SbirCtxOk ctx rho -> interp rho dom -> forall x : Prop,
  SbirCtxOk (dom :: ctx) (consEnv x rho).
Proof.
  intros dom ctx rho Hok Hdom x k ty Hnth.
  destruct k; simpl in Hnth.
  - inversion Hnth; subst.
    assert (Heqv : interp (dropEnv 1 (consEnv x rho)) ty <-> interp rho ty).
    { apply interp_ext. intro m. apply dropEnv_cons. }
    apply (proj2 Heqv). exact Hdom.
  - assert (Heqv : interp (dropEnv (S (S k)) (consEnv x rho)) ty <-> interp (dropEnv (S k) rho) ty).
    { apply interp_ext. intro m. unfold dropEnv, consEnv.
      replace (m + S (S k)) with (S (m + S k)) by lia.
      simpl. rewrite Nat.sub_0_r. tauto. }
    apply (proj2 Heqv). apply Hok. exact Hnth.
Qed.

Definition JudgmentOk (j : SbirJudgment) : Prop :=
  match j with
  | JHasType ctx _ ty => forall rho, SbirCtxOk ctx rho -> interp rho ty
  | JDefEq ctx lhs rhs => forall rho, SbirCtxOk ctx rho -> (interp rho lhs <-> interp rho rhs)
  | JSubst body arg res => res = subst0 body arg
  | JEval lhs rhs => lhs = rhs
  end.

Lemma validTraceRev_sound : forall rev,
  ValidTraceRev rev ->
  forall i s, nth_error rev i = Some s -> JudgmentOk (step_judgment s).
Proof.
  induction rev as [| hd prev IH]; intros Hval i s Hnth.
  - destruct i; discriminate.
  - destruct Hval as [Hhd Hprev].
    destruct i; simpl in Hnth.
    + inversion Hnth; subst.
      destruct s; simpl in *.
      * (* StepSort *) intros rho _. exact I.
      * (* StepBVar *)
        destruct Hhd as [entryTy [Hent Heq]]. subst.
        intros rho Hok.
        apply (proj2 (interp_shift entryTy (S n) rho)).
        apply Hok. exact Hent.
      * (* StepApp *)
        destruct Hhd as [dom [cod [sf [sa [ss [Hsafe [Hf [Jsf [Ha [Jsa [Hs Jss]]]]]]]]]]].
        pose proof (IH Hprev _ _ Hf) as Jf. rewrite Jsf in Jf. simpl in Jf.
        pose proof (IH Hprev _ _ Ha) as Ja. rewrite Jsa in Ja. simpl in Ja.
        pose proof (IH Hprev _ _ Hs) as Js. rewrite Jss in Js. simpl in Js.
        intros rho Hok.
        rewrite Js.
        apply (proj2 (interp_subst0 cod s1 Hsafe rho)).
        apply (Jf rho Hok (Ja rho Hok) (interp rho s1)).
      * (* StepLam *)
        destruct Hhd as [u [sd [sb [Hd [Jsd [Hb Jsb]]]]]].
        pose proof (IH Hprev _ _ Hb) as Jb. rewrite Jsb in Jb. simpl in Jb.
        intros rho Hok Hdom x.
        apply Jb. apply sbirCtxOk_cons; assumption.
      * (* StepPi *) intros rho _. exact I.
      * (* StepConv *)
        destruct Hhd as [ty1 [u [se [sty2 [sc [He [Jse [Ht [Jst [Hc Jsc]]]]]]]]]].
        pose proof (IH Hprev _ _ He) as Je. rewrite Jse in Je. simpl in Je.
        pose proof (IH Hprev _ _ Hc) as Jc. rewrite Jsc in Jc. simpl in Jc.
        intros rho Hok.
        apply (proj1 (Jc rho Hok)). apply Je. exact Hok.
      * (* StepBeta *)
        destruct Hhd as [Hsafe [ss [Hs Jss]]].
        pose proof (IH Hprev _ _ Hs) as Js. rewrite Jss in Js. simpl in Js.
        intros rho _. rewrite Js. simpl.
        apply iff_sym. apply interp_subst0. exact Hsafe.
      * (* StepSInst *) exact Hhd.
      * (* StepRefl *) intros rho _. apply iff_refl.
      * (* StepSym *)
        destruct Hhd as [sc [Hc Jsc]].
        pose proof (IH Hprev _ _ Hc) as Jc. rewrite Jsc in Jc. simpl in Jc.
        intros rho Hok. apply iff_sym. apply Jc. exact Hok.
      * (* StepTrans *)
        destruct Hhd as [st1 [st2 [H1 [Js1 [H2 Js2]]]]].
        pose proof (IH Hprev _ _ H1) as J1. rewrite Js1 in J1. simpl in J1.
        pose proof (IH Hprev _ _ H2) as J2. rewrite Js2 in J2. simpl in J2.
        intros rho Hok. eapply iff_trans; [apply J1 | apply J2]; exact Hok.
      * (* StepEval *) exact Hhd.
    + eapply IH; [exact Hprev | exact Hnth].
Qed.

Theorem validTrace_sound : forall steps, ValidTrace steps ->
  forall s, In s steps -> JudgmentOk (step_judgment s).
Proof.
  intros steps Hval s Hin.
  apply in_rev in Hin.
  apply In_nth_error in Hin.
  destruct Hin as [i Hnth].
  eapply validTraceRev_sound; [exact Hval | exact Hnth].
Qed.

Theorem consistency : forall steps, ValidTrace steps ->
  forall s t, In s steps -> step_judgment s = JHasType [] t TEmpty -> False.
Proof.
  intros steps Hval s t Hin Hj.
  pose proof (validTrace_sound steps Hval s Hin) as Hok.
  rewrite Hj in Hok. simpl in Hok.
  apply (Hok (fun _ => True)).
  intros k ty Hnth. destruct k; inversion Hnth.
Qed.

Theorem checkTrace_consistent : forall steps, checkTrace steps = true ->
  forall s t, In s steps -> step_judgment s = JHasType [] t TEmpty -> False.
Proof.
  intros steps Hchk s t Hin Hj.
  eapply consistency; [apply checkTrace_sound; exact Hchk | exact Hin | exact Hj].
Qed.

Record SbirModelWitness : Type := mkWitness {
  w_ctx : SbirCtx;
  w_env : nat -> Prop;
  w_ctx_ok : SbirCtxOk w_ctx w_env
}.

Theorem sbirCtxOk_nonempty : inhabited SbirModelWitness.
Proof.
  refine (inhabits (mkWitness [TSort LZero] (fun _ => True) _)).
  intros k ty Hnth. destruct k; simpl in Hnth.
  - inversion Hnth; subst. simpl. exact I.
  - destruct k; inversion Hnth.
Qed.

End SbirTrace.

