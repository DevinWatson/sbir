/-
  SiliconIR.Verify.SbirSoundness
  Mechanized soundness and consistency of the core SBIR v1 flat proof-trace calculus:
  - `SbirTerm`, `SbirCtx`, `SbirStep` (`T_SORT`, `T_BVAR`, `T_CONST`, `T_APP`, `T_LAM`,
    `T_PI`, `S_INST`, `C_REFL`, `C_SYM`, `C_TRANS`, `E_EVAL`)
  - `ValidTrace` and total executable `checkTrace : List SbirStep → Bool`
  - `checkTrace_sound : checkTrace steps = true → ValidTrace steps`
  - Semantic model `SbirModel` + `consistency` (no valid closed trace proves `Empty`)
  - Non-vacuity witness `sbirCtxOk_nonempty : Nonempty SbirModelWitness`
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

import SiliconIR.Verify.LevelSoundness

namespace SiliconIR.Verify

/-- Core SBIR v1 term AST. -/
inductive SbirTerm where
  | sort : Level → SbirTerm
  | bvar : Nat → SbirTerm
  | const : Nat → List Level → SbirTerm
  | empty : SbirTerm
  | app : SbirTerm → SbirTerm → SbirTerm
  | lam : SbirTerm → SbirTerm → SbirTerm
  | pi : SbirTerm → SbirTerm → SbirTerm
  | litNat : Nat → SbirTerm
  deriving Repr, BEq, DecidableEq

abbrev SbirCtx := List SbirTerm

/-- De Bruijn shift by `delta` above cutoff `cutoff`. -/
def SbirTerm.shiftAux (delta cutoff : Nat) : SbirTerm → SbirTerm
  | .sort u => .sort u
  | .bvar k => if k < cutoff then .bvar k else .bvar (k + delta)
  | .const d us => .const d us
  | .empty => .empty
  | .app f a => .app (f.shiftAux delta cutoff) (a.shiftAux delta cutoff)
  | .lam dom body => .lam (dom.shiftAux delta cutoff) (body.shiftAux delta (cutoff + 1))
  | .pi dom cod => .pi (dom.shiftAux delta cutoff) (cod.shiftAux delta (cutoff + 1))
  | .litNat n => .litNat n

def SbirTerm.shift (delta : Nat) (t : SbirTerm) : SbirTerm :=
  t.shiftAux delta 0

/-- De Bruijn substitution `subst0 body arg` at depth `cutoff`. -/
def SbirTerm.substAux (t : SbirTerm) (arg : SbirTerm) (cutoff : Nat) : SbirTerm :=
  match t with
  | .sort u => .sort u
  | .bvar k =>
    if k < cutoff then .bvar k
    else if k = cutoff then arg.shift cutoff
    else .bvar (k - 1)
  | .const d us => .const d us
  | .empty => .empty
  | .app f a => .app (f.substAux arg cutoff) (a.substAux arg cutoff)
  | .lam dom body => .lam (dom.substAux arg cutoff) (body.substAux arg (cutoff + 1))
  | .pi dom cod => .pi (dom.substAux arg cutoff) (cod.substAux arg (cutoff + 1))
  | .litNat n => .litNat n

def SbirTerm.subst0 (body arg : SbirTerm) : SbirTerm :=
  body.substAux arg 0

def SbirTerm.isLam : SbirTerm → Bool
  | .lam _ _ => true
  | _ => false

def SbirTerm.hasBVarAppHead : SbirTerm → Bool
  | .app (.bvar _) _ => true
  | .app f a => f.hasBVarAppHead || a.hasBVarAppHead
  | .lam d b => d.hasBVarAppHead || b.hasBVarAppHead
  | .pi d c => d.hasBVarAppHead || c.hasBVarAppHead
  | _ => false

/-- SBIR v2 flat proof-trace step kinds (extending v1 with `T_CONV` and `W_BETA`). -/
inductive SbirStep where
  | tSort (ctx : SbirCtx) (u : Level)
  | tBVar (ctx : SbirCtx) (k : Nat) (ty : SbirTerm)
  | tConst (ctx : SbirCtx) (d : Nat) (us : List Level) (ty : SbirTerm)
  | tApp (ctx : SbirCtx) (f a resTy : SbirTerm) (tf ta sSub : Nat)
  | tLam (ctx : SbirCtx) (dom body cod : SbirTerm) (tDom tBody : Nat)
  | tPi (ctx : SbirCtx) (dom cod : SbirTerm) (u v : Level) (tDom tCod : Nat)
  | tConv (ctx : SbirCtx) (e ty2 : SbirTerm) (tE tTy2 cEq : Nat)
  | wBeta (ctx : SbirCtx) (dom body arg res : SbirTerm) (sSub : Nat)
  | sInst (body arg res : SbirTerm)
  | cRefl (ctx : SbirCtx) (t : SbirTerm)
  | cSym (ctx : SbirCtx) (lhs rhs : SbirTerm) (cEq : Nat)
  | cTrans (ctx : SbirCtx) (lhs mid rhs : SbirTerm) (c1 c2 : Nat)
  | eEval (lhs rhs : SbirTerm)
  deriving Repr, BEq, DecidableEq

/-- Judgment produced by a step. -/
inductive SbirJudgment where
  | hasType (ctx : SbirCtx) (term ty : SbirTerm)
  | defEq (ctx : SbirCtx) (lhs rhs : SbirTerm)
  | subst (body arg res : SbirTerm)
  | eval (lhs rhs : SbirTerm)
  deriving Repr, BEq, DecidableEq

def SbirStep.judgment : SbirStep → SbirJudgment
  | .tSort ctx u => .hasType ctx (.sort u) (.sort (.succ u))
  | .tBVar ctx k ty => .hasType ctx (.bvar k) ty
  | .tConst ctx d us ty => .hasType ctx (.const d us) ty
  | .tApp ctx f a resTy _ _ _ => .hasType ctx (.app f a) resTy
  | .tLam ctx dom body cod _ _ => .hasType ctx (.lam dom body) (.pi dom cod)
  | .tPi ctx dom cod u v _ _ => .hasType ctx (.pi dom cod) (.sort (.imax u v))
  | .tConv ctx e ty2 _ _ _ => .hasType ctx e ty2
  | .wBeta ctx dom body arg res _ => .defEq ctx (.app (.lam dom body) arg) res
  | .sInst body arg res => .subst body arg res
  | .cRefl ctx t => .defEq ctx t t
  | .cSym ctx lhs rhs _ => .defEq ctx lhs rhs
  | .cTrans ctx lhs _ rhs _ _ => .defEq ctx lhs rhs
  | .eEval lhs rhs => .eval lhs rhs

/-- Constant table assigning a closed, inhabited type to each declared constant `d`. -/
abbrev ConstEnv := Nat → SbirTerm

/-- Declarative validity of a single step `s` given the list of prior valid steps `prev`. -/
def ValidStep (consts : ConstEnv) (prev : List SbirStep) (s : SbirStep) : Prop :=
  match s with
  | .tSort _ _ => True
  | .tBVar ctx k ty =>
    ∃ (h : k < ctx.length), ty = (ctx[k]'h).shift (k + 1)
  | .tConst _ d _ ty => ty = consts d
  | .tApp ctx f a resTy tf ta sSub =>
    ∃ (dom cod : SbirTerm),
      ¬ (a.isLam = true ∧ cod.hasBVarAppHead = true) ∧
      (∃ (htf : tf < prev.length), (prev[tf]'htf).judgment = .hasType ctx f (.pi dom cod)) ∧
      (∃ (hta : ta < prev.length), (prev[ta]'hta).judgment = .hasType ctx a dom) ∧
      (∃ (hs : sSub < prev.length), (prev[sSub]'hs).judgment = .subst cod a resTy)
  | .tLam ctx dom body cod tDom tBody =>
    (∃ (u : Level) (htd : tDom < prev.length),
      (prev[tDom]'htd).judgment = .hasType ctx dom (.sort u)) ∧
    (∃ (htb : tBody < prev.length),
      (prev[tBody]'htb).judgment = .hasType (dom :: ctx) body cod)
  | .tPi ctx dom cod u v tDom tCod =>
    (∃ (htd : tDom < prev.length),
      (prev[tDom]'htd).judgment = .hasType ctx dom (.sort u)) ∧
    (∃ (htc : tCod < prev.length),
      (prev[tCod]'htc).judgment = .hasType (dom :: ctx) cod (.sort v))
  | .tConv ctx e ty2 tE tTy2 cEq =>
    ∃ (ty1 : SbirTerm) (u : Level),
      (∃ (hte : tE < prev.length), (prev[tE]'hte).judgment = .hasType ctx e ty1) ∧
      (∃ (hty2 : tTy2 < prev.length), (prev[tTy2]'hty2).judgment = .hasType ctx ty2 (.sort u)) ∧
      (∃ (hc : cEq < prev.length), (prev[cEq]'hc).judgment = .defEq ctx ty1 ty2)
  | .wBeta _ _ body arg res sSub =>
    ¬ (arg.isLam = true ∧ body.hasBVarAppHead = true) ∧
    (∃ (hs : sSub < prev.length), (prev[sSub]'hs).judgment = .subst body arg res)
  | .sInst body arg res => res = SbirTerm.subst0 body arg
  | .cRefl _ _ => True
  | .cSym ctx lhs rhs cEq =>
    ∃ (hc : cEq < prev.length), (prev[cEq]'hc).judgment = .defEq ctx rhs lhs
  | .cTrans ctx lhs mid rhs c1 c2 =>
    (∃ (hc1 : c1 < prev.length), (prev[c1]'hc1).judgment = .defEq ctx lhs mid) ∧
    (∃ (hc2 : c2 < prev.length), (prev[c2]'hc2).judgment = .defEq ctx mid rhs)
  | .eEval lhs rhs => lhs = rhs

/-- Declarative validity of a flat proof trace (reverse-ordered prefix helper). -/
def ValidTraceRev (consts : ConstEnv) : List SbirStep → Prop
  | [] => True
  | s :: prev => ValidStep consts prev s ∧ ValidTraceRev consts prev

/-- Declarative validity of a flat proof trace `steps` (oldest step at index 0). -/
def ValidTrace (consts : ConstEnv) (steps : List SbirStep) : Prop :=
  ValidTraceRev consts steps.reverse

/-- Executable total checker for a single step `s` against prior steps `prev`. -/
def checkStep (consts : ConstEnv) (prev : List SbirStep) (s : SbirStep) : Bool :=
  match s with
  | .tSort _ _ => true
  | .tBVar ctx k ty =>
    match ctx[k]? with
    | some entryTy => decide (ty = entryTy.shift (k + 1))
    | none => false
  | .tConst _ d _ ty => decide (ty = consts d)
  | .tApp ctx f a resTy tf ta sSub =>
    match prev[tf]?, prev[ta]?, prev[sSub]? with
    | some sf, some sa, some ss =>
      match sf.judgment, sa.judgment, ss.judgment with
      | .hasType ctxf f' (.pi dom cod), .hasType ctxa a' dom', .subst cod' a'' res' =>
        decide (!(a.isLam && cod.hasBVarAppHead) ∧
          ctxf = ctx ∧ f' = f ∧ ctxa = ctx ∧ a' = a ∧ dom' = dom ∧
          cod' = cod ∧ a'' = a ∧ res' = resTy)
      | _, _, _ => false
    | _, _, _ => false
  | .tLam ctx dom body cod tDom tBody =>
    match prev[tDom]?, prev[tBody]? with
    | some sd, some sb =>
      match sd.judgment, sb.judgment with
      | .hasType ctxd dom' (.sort _), .hasType ctxb body' cod' =>
        decide (ctxd = ctx ∧ dom' = dom ∧ ctxb = dom :: ctx ∧ body' = body ∧ cod' = cod)
      | _, _ => false
    | _, _ => false
  | .tPi ctx dom cod u v tDom tCod =>
    match prev[tDom]?, prev[tCod]? with
    | some sd, some sc =>
      match sd.judgment, sc.judgment with
      | .hasType ctxd dom' (.sort u'), .hasType ctxc cod' (.sort v') =>
        decide (ctxd = ctx ∧ dom' = dom ∧ u' = u ∧ ctxc = dom :: ctx ∧ cod' = cod ∧ v' = v)
      | _, _ => false
    | _, _ => false
  | .tConv ctx e ty2 tE tTy2 cEq =>
    match prev[tE]?, prev[tTy2]?, prev[cEq]? with
    | some se, some sty2, some sc =>
      match se.judgment, sty2.judgment, sc.judgment with
      | .hasType ctxe e' ty1, .hasType ctxt ty2' (.sort _), .defEq ctxc ty1' ty2'' =>
        decide (ctxe = ctx ∧ e' = e ∧ ctxt = ctx ∧ ty2' = ty2 ∧
          ctxc = ctx ∧ ty1' = ty1 ∧ ty2'' = ty2)
      | _, _, _ => false
    | _, _, _ => false
  | .wBeta _ _ body arg res sSub =>
    match prev[sSub]? with
    | some ss =>
      match ss.judgment with
      | .subst body' arg' res' =>
        decide (!(arg.isLam && body.hasBVarAppHead) ∧
          body' = body ∧ arg' = arg ∧ res' = res)
      | _ => false
    | none => false
  | .sInst body arg res => decide (res = SbirTerm.subst0 body arg)
  | .cRefl _ _ => true
  | .cSym ctx lhs rhs cEq =>
    match prev[cEq]? with
    | some sc =>
      match sc.judgment with
      | .defEq ctx' rhs' lhs' => decide (ctx' = ctx ∧ rhs' = rhs ∧ lhs' = lhs)
      | _ => false
    | none => false
  | .cTrans ctx lhs mid rhs c1 c2 =>
    match prev[c1]?, prev[c2]? with
    | some s1, some s2 =>
      match s1.judgment, s2.judgment with
      | .defEq ctx1 lhs1 mid1, .defEq ctx2 mid2 rhs2 =>
        decide (ctx1 = ctx ∧ lhs1 = lhs ∧ mid1 = mid ∧
          ctx2 = ctx ∧ mid2 = mid ∧ rhs2 = rhs)
      | _, _ => false
    | _, _ => false
  | .eEval lhs rhs => decide (lhs = rhs)

def checkTraceRev (consts : ConstEnv) : List SbirStep → Bool
  | [] => true
  | s :: prev => checkStep consts prev s && checkTraceRev consts prev

/-- Total executable trace checker matching SBIR v1 flat proof-trace semantics. -/
def checkTrace (consts : ConstEnv) (steps : List SbirStep) : Bool :=
  checkTraceRev consts steps.reverse

theorem checkStep_sound (consts : ConstEnv) (prev : List SbirStep) (s : SbirStep)
    (h : checkStep consts prev s = true) : ValidStep consts prev s := by
  cases s with
  | tSort _ _ => trivial
  | tBVar ctx k ty =>
    unfold checkStep at h
    dsimp only at h
    by_cases hk : k < ctx.length
    · rw [List.getElem?_eq_getElem hk] at h
      simp only [decide_eq_true_eq] at h
      exact ⟨hk, h⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)] at h
      cases h
  | tConst _ d _ ty =>
    unfold checkStep at h
    simp only [decide_eq_true_eq] at h
    exact h
  | tApp ctx f a resTy tf ta sSub =>
    unfold checkStep at h
    dsimp only at h
    by_cases htf : tf < prev.length
    · by_cases hta : ta < prev.length
      · by_cases hss : sSub < prev.length
        · rw [List.getElem?_eq_getElem htf, List.getElem?_eq_getElem hta,
              List.getElem?_eq_getElem hss] at h
          dsimp only at h
          cases h1 : prev[tf].judgment <;> rw [h1] at h <;> (try dsimp only at h)
          case hasType ctxf f' tyf =>
            cases tyf <;> (try dsimp only at h)
            case pi dom cod =>
              cases h2 : prev[ta].judgment <;> rw [h2] at h <;> (try dsimp only at h)
              case hasType ctxa a' dom' =>
                cases h3 : prev[sSub].judgment <;> rw [h3] at h <;> (try dsimp only at h)
                case subst cod' a'' res' =>
                  simp only [decide_eq_true_eq] at h
                  rcases h with ⟨hsafe, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  have hnsafe : ¬ (a''.isLam = true ∧ cod'.hasBVarAppHead = true) := by
                    intro ⟨h1a, h2a⟩; simp [h1a, h2a] at hsafe
                  exact ⟨_, _, hnsafe, ⟨htf, h1⟩, ⟨hta, h2⟩, ⟨hss, h3⟩⟩
                all_goals cases h
              all_goals cases h
            all_goals cases h
          all_goals cases h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hss)] at h
          cases h1 : prev[tf]? <;> cases h2 : prev[ta]? <;> simp [h1, h2] at h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hta)] at h
        cases h1 : prev[tf]? <;> simp [h1] at h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt htf)] at h
      cases h
  | tLam ctx dom body cod tDom tBody =>
    unfold checkStep at h
    dsimp only at h
    by_cases htd : tDom < prev.length
    · by_cases htb : tBody < prev.length
      · rw [List.getElem?_eq_getElem htd, List.getElem?_eq_getElem htb] at h
        dsimp only at h
        cases h1 : prev[tDom].judgment <;> rw [h1] at h <;> (try dsimp only at h)
        case hasType ctxd dom' tyd =>
          cases tyd <;> (try dsimp only at h)
          case sort u =>
            cases h2 : prev[tBody].judgment <;> rw [h2] at h <;> (try dsimp only at h)
            case hasType ctxb body' cod' =>
              simp only [decide_eq_true_eq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨⟨u, htd, h1⟩, ⟨htb, h2⟩⟩
            all_goals cases h
          all_goals cases h
        all_goals cases h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt htb)] at h
        cases h1 : prev[tDom]? <;> simp [h1] at h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt htd)] at h
      cases h
  | tPi ctx dom cod u v tDom tCod =>
    unfold checkStep at h
    dsimp only at h
    by_cases htd : tDom < prev.length
    · by_cases htc : tCod < prev.length
      · rw [List.getElem?_eq_getElem htd, List.getElem?_eq_getElem htc] at h
        dsimp only at h
        cases h1 : prev[tDom].judgment <;> rw [h1] at h <;> (try dsimp only at h)
        case hasType ctxd dom' tyd =>
          cases tyd <;> (try dsimp only at h)
          case sort u' =>
            cases h2 : prev[tCod].judgment <;> rw [h2] at h <;> (try dsimp only at h)
            case hasType ctxc cod' tyc =>
              cases tyc <;> (try dsimp only at h)
              case sort v' =>
                simp only [decide_eq_true_eq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                exact ⟨⟨htd, h1⟩, ⟨htc, h2⟩⟩
              all_goals cases h
            all_goals cases h
          all_goals cases h
        all_goals cases h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt htc)] at h
        cases h1 : prev[tDom]? <;> simp [h1] at h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt htd)] at h
      cases h
  | tConv ctx e ty2 tE tTy2 cEq =>
    unfold checkStep at h
    dsimp only at h
    by_cases hte : tE < prev.length
    · by_cases hty2 : tTy2 < prev.length
      · by_cases hc : cEq < prev.length
        · rw [List.getElem?_eq_getElem hte, List.getElem?_eq_getElem hty2,
              List.getElem?_eq_getElem hc] at h
          dsimp only at h
          cases h1 : prev[tE].judgment <;> rw [h1] at h <;> (try dsimp only at h)
          case hasType ctxe e' ty1 =>
            cases h2 : prev[tTy2].judgment <;> rw [h2] at h <;> (try dsimp only at h)
            case hasType ctxt ty2' tyt =>
              cases tyt <;> (try dsimp only at h)
              case sort u =>
                cases h3 : prev[cEq].judgment <;> rw [h3] at h <;> (try dsimp only at h)
                case defEq ctxc ty1' ty2'' =>
                  simp only [decide_eq_true_eq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  exact ⟨_, _, ⟨hte, h1⟩, ⟨hty2, h2⟩, ⟨hc, h3⟩⟩
                all_goals cases h
              all_goals cases h
            all_goals cases h
          all_goals cases h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h
          cases h1 : prev[tE]? <;> cases h2 : prev[tTy2]? <;> simp [h1, h2] at h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hty2)] at h
        cases h1 : prev[tE]? <;> simp [h1] at h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hte)] at h
      cases h
  | wBeta ctx dom body arg res sSub =>
    unfold checkStep at h
    dsimp only at h
    by_cases hs : sSub < prev.length
    · rw [List.getElem?_eq_getElem hs] at h
      dsimp only at h
      cases h1 : prev[sSub].judgment <;> rw [h1] at h <;> (try dsimp only at h)
      case subst body' arg' res' =>
        simp only [decide_eq_true_eq] at h
        rcases h with ⟨hsafe, rfl, rfl, rfl⟩
        have hnsafe : ¬ (arg'.isLam = true ∧ body'.hasBVarAppHead = true) := by
          intro ⟨h1a, h2a⟩; simp [h1a, h2a] at hsafe
        exact ⟨hnsafe, hs, h1⟩
      all_goals cases h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hs)] at h
      cases h
  | sInst body arg res =>
    unfold checkStep at h
    simp only [decide_eq_true_eq] at h
    exact h
  | cRefl _ _ => trivial
  | cSym ctx lhs rhs cEq =>
    unfold checkStep at h
    dsimp only at h
    by_cases hc : cEq < prev.length
    · rw [List.getElem?_eq_getElem hc] at h
      dsimp only at h
      split at h
      · simp only [decide_eq_true_eq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rename_i heq
        exact ⟨hc, heq⟩
      · cases h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h
      cases h
  | cTrans ctx lhs mid rhs c1 c2 =>
    unfold checkStep at h
    dsimp only at h
    by_cases hc1 : c1 < prev.length
    · by_cases hc2 : c2 < prev.length
      · rw [List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2] at h
        dsimp only at h
        cases h1 : prev[c1].judgment <;> rw [h1] at h <;> (try dsimp only at h)
        case defEq ctx1 lhs1 mid1 =>
          cases h2 : prev[c2].judgment <;> rw [h2] at h <;> (try dsimp only at h)
          case defEq ctx2 mid2 rhs2 =>
            simp only [decide_eq_true_eq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩
          all_goals cases h
        all_goals cases h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc2)] at h
        cases h1 : prev[c1]? <;> simp [h1] at h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc1)] at h
      cases h
  | eEval lhs rhs =>
    unfold checkStep at h
    simp only [decide_eq_true_eq] at h
    exact h

theorem checkTraceRev_sound (consts : ConstEnv) :
    ∀ rev : List SbirStep, checkTraceRev consts rev = true → ValidTraceRev consts rev
  | [], _ => trivial
  | s :: prev, h => by
    unfold checkTraceRev at h
    simp only [Bool.and_eq_true] at h
    exact ⟨checkStep_sound consts prev s h.1, checkTraceRev_sound consts prev h.2⟩

/-- Soundness of the executable trace checker: `checkTrace = true` implies `ValidTrace`. -/
theorem checkTrace_sound (consts : ConstEnv) (steps : List SbirStep)
    (h : checkTrace consts steps = true) : ValidTrace consts steps :=
  checkTraceRev_sound consts steps.reverse h

/-! ### Semantic Model & Consistency (with Non-Vacuity Witness) -/

/-- Prop-valued logical-relations interpretation of SBIR terms.
    `empty` is interpreted as `False` (uninhabited); `sort u` and `litNat` as `True`;
    `pi dom cod` as `dom → ∀ x : Prop, cod[x]`. -/
def consEnv (x : Prop) (ρ : Nat → Prop) (k : Nat) : Prop :=
  if k == 0 then x else ρ (k - 1)

/-- Prop-valued logical-relations interpretation of SBIR terms.
    `empty` is interpreted as `False` (uninhabited); `sort u` and `litNat` as `True`;
    `app (.lam _ body) arg` evaluates `body` at `interp ρ arg`;
    `pi dom cod` as `dom → ∀ x : Prop, cod[x]`. -/
def interp (ρ : Nat → Prop) : SbirTerm → Prop
  | .sort _ => True
  | .bvar k => ρ k
  | .const _ _ => True
  | .empty => False
  | .app (.lam _ body) arg => interp (consEnv (interp ρ arg) ρ) body
  | .app f _ => interp ρ f
  | .lam _ _ => True
  | .pi dom cod => interp ρ dom → ∀ (x : Prop), interp (consEnv x ρ) cod
  | .litNat _ => True

def insertEnv (depth : Nat) (x : Prop) (ρ : Nat → Prop) (k : Nat) : Prop :=
  if k < depth then ρ k
  else if k = depth then x
  else ρ (k - 1)

theorem insertEnv_zero (x : Prop) (ρ : Nat → Prop) :
    insertEnv 0 x ρ = consEnv x ρ := by
  funext k
  unfold insertEnv consEnv
  cases k <;> simp

theorem insertEnv_succ (depth : Nat) (x y : Prop) (ρ : Nat → Prop) :
    consEnv y (insertEnv depth x ρ) = insertEnv (depth + 1) x (consEnv y ρ) := by
  funext k
  unfold consEnv insertEnv
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.add_one_sub_one]
    by_cases h1 : n < depth
    · have h2 : n + 1 < depth + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : n = depth
      · subst h2; simp
      · have h3 : ¬ (n + 1 < depth + 1) := by omega
        have h0 : n ≠ 0 := by omega
        simp [h1, h2, h3, h0]

def dropEnv (n : Nat) (ρ : Nat → Prop) (k : Nat) : Prop :=
  ρ (k + n)

theorem dropEnv_cons (x : Prop) (ρ : Nat → Prop) :
    dropEnv 1 (consEnv x ρ) = ρ := by
  funext k
  unfold dropEnv consEnv
  simp

/-- Shifting a term by `delta` above `cutoff` corresponds to inserting `delta` dummy
    bindings at `cutoff` in the environment. -/
theorem interp_shift_add (t : SbirTerm)
    (delta cutoff : Nat) (ρ : Nat → Prop) (f : Nat → Prop)
    (hlt : ∀ k, k < cutoff → f k = ρ k)
    (hge : ∀ k, cutoff ≤ k → f (k + delta) = ρ k) :
    interp f (t.shiftAux delta cutoff) ↔ interp ρ t := by
  match t with
  | .sort _ => rfl
  | .bvar k =>
    unfold SbirTerm.shiftAux
    split
    · rename_i h
      simp only [interp, hlt k h]
    · rename_i h
      have hk : cutoff ≤ k := Nat.le_of_not_lt h
      simp only [interp, hge k hk]
  | .const _ _ => rfl
  | .empty => rfl
  | .app fn a =>
    cases fn with
    | lam dom body =>
      simp only [SbirTerm.shiftAux, interp]
      have ha : interp f (a.shiftAux delta cutoff) ↔ interp ρ a :=
        interp_shift_add a delta cutoff ρ f hlt hge
      have haEq : interp f (a.shiftAux delta cutoff) = interp ρ a := propext ha
      rw [haEq]
      apply interp_shift_add body delta (cutoff + 1) (consEnv (interp ρ a) ρ) (consEnv (interp ρ a) f)
      · intro k hk
        cases k with
        | zero => rfl
        | succ n => unfold consEnv; simp [hlt n (by omega)]
      · intro k hk
        cases k with
        | zero => omega
        | succ n =>
          unfold consEnv
          have hn : n + 1 + delta = (n + delta) + 1 := by omega
          rw [hn]; simp [hge n (by omega)]
    | sort _ => rfl
    | bvar k =>
      simp only [SbirTerm.shiftAux]
      split
      · rename_i h; simp only [interp, hlt k h]
      · rename_i h; have hk : cutoff ≤ k := Nat.le_of_not_lt h; simp only [interp, hge k hk]
    | const _ _ => rfl
    | empty => rfl
    | app f1 f2 =>
      unfold SbirTerm.shiftAux interp
      exact interp_shift_add (.app f1 f2) delta cutoff ρ f hlt hge
    | pi d c =>
      unfold SbirTerm.shiftAux interp
      exact interp_shift_add (.pi d c) delta cutoff ρ f hlt hge
    | litNat _ => rfl
  | .lam _ _ => rfl
  | .pi dom cod =>
    unfold SbirTerm.shiftAux interp
    have hd := interp_shift_add dom delta cutoff ρ f hlt hge
    have hc : ∀ x : Prop,
        (interp (consEnv x f) (cod.shiftAux delta (cutoff + 1)) ↔ interp (consEnv x ρ) cod) := by
      intro x
      apply interp_shift_add cod delta (cutoff + 1) (consEnv x ρ) (consEnv x f)
      · intro k hk
        cases k with
        | zero => rfl
        | succ n =>
          unfold consEnv
          simp [hlt n (by omega)]
      · intro k hk
        cases k with
        | zero => omega
        | succ n =>
          unfold consEnv
          have hn : n + 1 + delta = (n + delta) + 1 := by omega
          rw [hn]
          simp [hge n (by omega)]
    constructor
    · intro hpi hdom x
      exact (hc x).mp (hpi (hd.mpr hdom) x)
    · intro hpi hdom x
      exact (hc x).mpr (hpi (hd.mp hdom) x)
  | .litNat _ => rfl
termination_by sizeOf t

theorem interp_shift (t : SbirTerm) (delta : Nat) (ρ : Nat → Prop) :
    interp ρ (t.shift delta) ↔ interp (dropEnv delta ρ) t := by
  apply interp_shift_add t delta 0 (dropEnv delta ρ) ρ
  · intro k hk; omega
  · intro k _; rfl

private theorem not_isLam_shiftAux (arg : SbirTerm) (delta cutoff : Nat) :
    arg.isLam = false → (arg.shiftAux delta cutoff).isLam = false := by
  cases arg with
  | bvar _ => unfold SbirTerm.shiftAux; split <;> simp [SbirTerm.isLam]
  | _ => simp [SbirTerm.isLam, SbirTerm.shiftAux]

theorem interp_substAux (body arg : SbirTerm)
    (hsafe : ¬ (arg.isLam = true ∧ body.hasBVarAppHead = true))
    (cutoff : Nat) (ρ : Nat → Prop) :
    interp ρ (body.substAux arg cutoff) ↔
      interp (insertEnv cutoff (interp (dropEnv cutoff ρ) arg) ρ) body := by
  match body with
  | .sort _ => rfl
  | .bvar k =>
    unfold SbirTerm.substAux
    split
    · rename_i h
      simp only [interp, insertEnv, h, ↓reduceIte]
    · split
      · rename_i h1 h2
        subst h2
        simp [interp, insertEnv]
        exact interp_shift arg k ρ
      · rename_i h1 h2
        simp only [interp, insertEnv, h1, h2, ↓reduceIte]
  | .const _ _ => rfl
  | .empty => rfl
  | .app fn a =>
    cases fn with
    | lam dom b =>
      simp only [SbirTerm.substAux, interp]
      have hsafeA : ¬ (arg.isLam = true ∧ a.hasBVarAppHead = true) := by
        intro ⟨h1, h2⟩
        apply hsafe
        refine ⟨h1, ?_⟩
        simp [SbirTerm.hasBVarAppHead, h2]
      have hsafeB : ¬ (arg.isLam = true ∧ b.hasBVarAppHead = true) := by
        intro ⟨h1, h2⟩
        apply hsafe
        refine ⟨h1, ?_⟩
        simp [SbirTerm.hasBVarAppHead, h2]
      have ha := interp_substAux a arg hsafeA cutoff ρ
      have haEq : interp ρ (a.substAux arg cutoff) =
          interp (insertEnv cutoff (interp (dropEnv cutoff ρ) arg) ρ) a := propext ha
      rw [haEq]
      have hb := interp_substAux b arg hsafeB (cutoff + 1)
        (consEnv (interp (insertEnv cutoff (interp (dropEnv cutoff ρ) arg) ρ) a) ρ)
      have hdrop : dropEnv (cutoff + 1)
          (consEnv (interp (insertEnv cutoff (interp (dropEnv cutoff ρ) arg) ρ) a) ρ) =
          dropEnv cutoff ρ := by
        funext k; unfold dropEnv consEnv
        have : k + (cutoff + 1) = (k + cutoff) + 1 := by omega
        rw [this]; simp
      rw [hdrop, ← insertEnv_succ] at hb
      exact hb
    | bvar k =>
      simp only [SbirTerm.substAux]
      split
      · rename_i h
        simp only [interp, insertEnv, h, ↓reduceIte]
      · split
        · rename_i h1 h2
          subst h2
          have hnotlam : arg.isLam = false := by
            cases hlam : arg.isLam
            · rfl
            · exfalso; apply hsafe; exact ⟨hlam, by simp [SbirTerm.hasBVarAppHead]⟩
          have hns : (arg.shift k).isLam = false :=
            not_isLam_shiftAux arg k 0 hnotlam
          cases hs : arg.shift k with
          | lam _ _ => rw [hs] at hns; simp [SbirTerm.isLam] at hns
          | sort _ | bvar _ | const _ _ | empty | app _ _ | pi _ _ | litNat _ =>
            simp only [interp, insertEnv, Nat.lt_irrefl, ↓reduceIte]
            have hsh := interp_shift arg k ρ
            rw [hs] at hsh
            exact hsh
        · rename_i h1 h2
          simp only [interp, insertEnv, h1, h2, ↓reduceIte]
    | sort _ => rfl
    | const _ _ => rfl
    | empty => rfl
    | app f1 f2 =>
      unfold SbirTerm.substAux interp
      have hsafeF : ¬ (arg.isLam = true ∧ (SbirTerm.app f1 f2).hasBVarAppHead = true) := by
        intro ⟨h1, h2⟩
        apply hsafe
        refine ⟨h1, ?_⟩
        simp [SbirTerm.hasBVarAppHead, h2]
      exact interp_substAux (.app f1 f2) arg hsafeF cutoff ρ
    | pi d c =>
      unfold SbirTerm.substAux interp
      have hsafeP : ¬ (arg.isLam = true ∧ (SbirTerm.pi d c).hasBVarAppHead = true) := by
        intro ⟨h1, h2⟩
        apply hsafe
        refine ⟨h1, ?_⟩
        simp only [SbirTerm.hasBVarAppHead] at h2 ⊢
        simp [h2]
      exact interp_substAux (.pi d c) arg hsafeP cutoff ρ
    | litNat _ => rfl
  | .lam _ _ => rfl
  | .pi dom cod =>
    unfold SbirTerm.substAux interp
    have hsafeD : ¬ (arg.isLam = true ∧ dom.hasBVarAppHead = true) := by
      intro ⟨h1, h2⟩
      apply hsafe
      exact ⟨h1, by simp [SbirTerm.hasBVarAppHead, h2]⟩
    have hsafeC : ¬ (arg.isLam = true ∧ cod.hasBVarAppHead = true) := by
      intro ⟨h1, h2⟩
      apply hsafe
      exact ⟨h1, by simp [SbirTerm.hasBVarAppHead, h2]⟩
    have hd := interp_substAux dom arg hsafeD cutoff ρ
    have hc : ∀ x : Prop,
        (interp (consEnv x ρ) (cod.substAux arg (cutoff + 1)) ↔
         interp (consEnv x (insertEnv cutoff (interp (dropEnv cutoff ρ) arg) ρ)) cod) := by
      intro x
      have h1 := interp_substAux cod arg hsafeC (cutoff + 1) (consEnv x ρ)
      have hdrop : dropEnv (cutoff + 1) (consEnv x ρ) = dropEnv cutoff ρ := by
        funext k
        unfold dropEnv consEnv
        have : k + (cutoff + 1) = (k + cutoff) + 1 := by omega
        rw [this]
        simp
      rw [hdrop, ← insertEnv_succ] at h1
      exact h1
    constructor
    · intro hpi hdom x
      exact (hc x).mp (hpi (hd.mpr hdom) x)
    · intro hpi hdom x
      exact (hc x).mpr (hpi (hd.mp hdom) x)
  | .litNat _ => rfl
termination_by sizeOf body

theorem interp_subst0 (body arg : SbirTerm)
    (hsafe : ¬ (arg.isLam = true ∧ body.hasBVarAppHead = true)) (ρ : Nat → Prop) :
    interp ρ (SbirTerm.subst0 body arg) ↔ interp (consEnv (interp ρ arg) ρ) body := by
  have h := interp_substAux body arg hsafe 0 ρ
  rw [insertEnv_zero] at h
  have hdrop : dropEnv 0 ρ = ρ := by
    funext k; unfold dropEnv; simp
  rw [hdrop] at h
  exact h

/-- Standalone definitional equality relation (`C_REFL`, `C_SYM`, `C_TRANS`, `W_BETA`). -/
inductive DefEq (ctx : SbirCtx) : SbirTerm → SbirTerm → Prop where
  | refl (t : SbirTerm) : DefEq ctx t t
  | sym {a b : SbirTerm} : DefEq ctx a b → DefEq ctx b a
  | trans {a b c : SbirTerm} : DefEq ctx a b → DefEq ctx b c → DefEq ctx a c
  | beta (dom body arg : SbirTerm)
      (hsafe : ¬ (arg.isLam = true ∧ body.hasBVarAppHead = true)) :
      DefEq ctx (.app (.lam dom body) arg) (SbirTerm.subst0 body arg)

/-- Soundness of definitional equality in the semantic model: `DefEq` preserves `interp`. -/
theorem defEq_sound {ctx : SbirCtx} {a b : SbirTerm} (h : DefEq ctx a b) (ρ : Nat → Prop) :
    interp ρ a ↔ interp ρ b := by
  induction h with
  | refl _ => exact Iff.rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | beta dom body arg hsafe =>
    simp only [interp]
    exact (interp_subst0 body arg hsafe ρ).symm

/-- `Type : Type` (`Sort u : Sort u`) is never accepted by `T_SORT`. -/
theorem tSort_not_type_in_type (ctx : SbirCtx) (u : Level) :
    (SbirStep.tSort ctx u).judgment ≠ .hasType ctx (.sort u) (.sort u) := by
  intro h
  simp [SbirStep.judgment] at h
  have hsz : sizeOf (Level.succ u) = sizeOf u := congrArg sizeOf h
  simp at hsz

/-- Context well-formedness: every variable `k` in `Γ` has an inhabited type in the tail environment. -/
def SbirCtxOk (Γ : SbirCtx) (ρ : Nat → Prop) : Prop :=
  ∀ (k : Nat) (h : k < Γ.length), interp (dropEnv (k + 1) ρ) (Γ[k]'h)

/-- Constant environment well-formedness: every constant has an inhabited type in the model. -/
def ConstEnvOk (consts : ConstEnv) : Prop :=
  ∀ (d : Nat) (ρ : Nat → Prop), interp ρ (consts d)

/-- Soundness of a judgment in the semantic model. -/
def JudgmentOk (j : SbirJudgment) : Prop :=
  match j with
  | .hasType ctx _ ty => ∀ ρ, SbirCtxOk ctx ρ → interp ρ ty
  | .defEq ctx lhs rhs => ∀ ρ, SbirCtxOk ctx ρ → (interp ρ lhs ↔ interp ρ rhs)
  | .subst body arg res => res = SbirTerm.subst0 body arg
  | .eval lhs rhs => lhs = rhs

theorem sbirCtxOk_cons {dom : SbirTerm} {ctx : SbirCtx} {ρ : Nat → Prop}
    (hok : SbirCtxOk ctx ρ) (hdom : interp ρ dom) (x : Prop) :
    SbirCtxOk (dom :: ctx) (consEnv x ρ) := by
  intro k hk
  cases k with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [dropEnv_cons]
    exact hdom
  | succ n =>
    simp only [List.getElem_cons_succ]
    have hn : n < ctx.length := by simp at hk; omega
    have hdrop : dropEnv (n + 1 + 1) (consEnv x ρ) = dropEnv (n + 1) ρ := by
      funext m
      unfold dropEnv consEnv
      have : m + (n + 1 + 1) = (m + (n + 1)) + 1 := by omega
      rw [this]
      simp
    rw [hdrop]
    exact hok n hn

theorem validTraceRev_sound (consts : ConstEnv) (hconst : ConstEnvOk consts) :
    ∀ (rev : List SbirStep), ValidTraceRev consts rev →
      ∀ (i : Nat) (hi : i < rev.length), JudgmentOk (rev[i]'hi).judgment
  | [], _, i, hi => by simp at hi
  | s :: prev, ⟨hs, hprev⟩, i, hi => by
    have ih := validTraceRev_sound consts hconst prev hprev
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      cases s with
      | tSort ctx u =>
        intro ρ _; trivial
      | tBVar ctx k ty =>
        rcases hs with ⟨hk, rfl⟩
        intro ρ hok
        exact (interp_shift (ctx[k]'hk) (k + 1) ρ).mpr (hok k hk)
      | tConst ctx d us ty =>
        rw [hs]
        intro ρ _
        exact hconst d ρ
      | tApp ctx f a resTy tf ta sSub =>
        rcases hs with ⟨dom, cod, hsafe, ⟨htf, heqf⟩, ⟨hta, heqa⟩, ⟨hss, heqs⟩⟩
        have j_f := ih tf htf
        have j_a := ih ta hta
        have j_s := ih sSub hss
        rw [heqf] at j_f
        rw [heqa] at j_a
        rw [heqs] at j_s
        intro ρ hok
        have hpi := j_f ρ hok
        have ha := j_a ρ hok
        have hcod := hpi ha (interp ρ a)
        unfold JudgmentOk at j_s
        rw [j_s, interp_subst0 cod a hsafe]
        exact hcod
      | tLam ctx dom body cod tDom tBody =>
        rcases hs with ⟨⟨u, htd, heqd⟩, ⟨htb, heqb⟩⟩
        have j_b := ih tBody htb
        rw [heqb] at j_b
        intro ρ hok hdom x
        exact j_b (consEnv x ρ) (sbirCtxOk_cons hok hdom x)
      | tPi ctx dom cod u v tDom tCod =>
        intro ρ _; trivial
      | tConv ctx e ty2 tE tTy2 cEq =>
        rcases hs with ⟨ty1, u, ⟨hte, heqe⟩, ⟨hty2, _⟩, ⟨hc, heqc⟩⟩
        have j_e := ih tE hte
        have j_c := ih cEq hc
        rw [heqe] at j_e
        rw [heqc] at j_c
        intro ρ hok
        exact (j_c ρ hok).mp (j_e ρ hok)
      | wBeta ctx dom body arg res sSub =>
        rcases hs with ⟨hsafe, ⟨hss, heqs⟩⟩
        have j_s := ih sSub hss
        rw [heqs] at j_s
        unfold JudgmentOk at j_s
        intro ρ _
        rw [j_s]
        simp only [interp]
        exact (interp_subst0 body arg hsafe ρ).symm
      | sInst body arg res =>
        exact hs
      | cRefl ctx t =>
        intro ρ _; exact Iff.rfl
      | cSym ctx lhs rhs cEq =>
        rcases hs with ⟨hc, heqc⟩
        have j_c := ih cEq hc
        rw [heqc] at j_c
        intro ρ hok
        exact (j_c ρ hok).symm
      | cTrans ctx lhs mid rhs c1 c2 =>
        rcases hs with ⟨⟨hc1, heq1⟩, ⟨hc2, heq2⟩⟩
        have j_1 := ih c1 hc1
        have j_2 := ih c2 hc2
        rw [heq1] at j_1
        rw [heq2] at j_2
        intro ρ hok
        exact (j_1 ρ hok).trans (j_2 ρ hok)
      | eEval lhs rhs =>
        exact hs
    | succ n =>
      simp only [List.getElem_cons_succ]
      exact ih n (by simp at hi; omega)

/-- Every step in a `ValidTrace` produces a semantically sound judgment. -/
theorem validTrace_sound (consts : ConstEnv) (hconst : ConstEnvOk consts)
    (steps : List SbirStep) (hvalid : ValidTrace consts steps) :
    ∀ s ∈ steps, JudgmentOk s.judgment := by
  intro s hs
  have hsrev : s ∈ steps.reverse := List.mem_reverse.mpr hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsrev
  exact validTraceRev_sound consts hconst steps.reverse hvalid i hi

/-- Consistency theorem: no valid closed proof trace (under `ConstEnvOk`) can derive `Empty`. -/
theorem consistency (consts : ConstEnv) (hconst : ConstEnvOk consts)
    (steps : List SbirStep) (hvalid : ValidTrace consts steps)
    (s : SbirStep) (hs : s ∈ steps) (t : SbirTerm)
    (hj : s.judgment = .hasType [] t .empty) : False := by
  have hjok := validTrace_sound consts hconst steps hvalid s hs
  rw [hj] at hjok
  have hctx : SbirCtxOk [] (fun _ => True) := fun _ hk => by simp at hk
  exact hjok (fun _ => True) hctx

/-- Combined consistency from the executable checker `checkTrace`. -/
theorem checkTrace_consistent (consts : ConstEnv) (hconst : ConstEnvOk consts)
    (steps : List SbirStep) (hcheck : checkTrace consts steps = true)
    (s : SbirStep) (hs : s ∈ steps) (t : SbirTerm)
    (hj : s.judgment = .hasType [] t .empty) : False :=
  consistency consts hconst steps (checkTrace_sound consts steps hcheck) s hs t hj

/-- Non-vacuity witness structure for the SBIR v1 semantic model and context precondition. -/
structure SbirModelWitness where
  consts : ConstEnv
  ctx : SbirCtx
  env : Nat → Prop
  constsOk : ConstEnvOk consts
  ctxOk : SbirCtxOk ctx env

/-- Mandatory non-vacuity gate: `SbirModelWitness` is inhabited by a concrete
    non-empty context `[Sort 0]` and constant environment. -/
theorem sbirCtxOk_nonempty : Nonempty SbirModelWitness :=
  ⟨{ consts := fun _ => .sort .zero
     ctx := [.sort .zero]
     env := fun _ => True
     constsOk := fun _ _ => trivial
     ctxOk := fun k hk => by
       have hk0 : k = 0 := by simp at hk; omega
       subst hk0
       trivial }⟩

end SiliconIR.Verify
