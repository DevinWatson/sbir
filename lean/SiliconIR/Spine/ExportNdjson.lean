/-
  SiliconIR.Spine.ExportNdjson
  Clean-room Lean 4.37 `Environment` -> `lean4export` v3.1.0 NDJSON exporter.
  Supports `meta`, `in`, `il`, `ie` (`bvar`, `sort`, `const`, `app`, `lam`,
  `forallE`, `letE`, `proj`, `natVal`, `strVal`, stripping `mdata`), and
  `axiom`, `def`, `thm`, `inductive` (with `types`, `ctors`, `recs`), `quot`.
-/

import Lean.Environment

namespace SiliconIR.Spine

open Lean

private def jsonEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c    =>
      if c.toNat < 0x20 then
        let hex := String.ofList (Nat.toDigits 16 c.toNat)
        let pad := String.ofList (List.replicate (4 - hex.length) '0')
        acc ++ "\\u" ++ pad ++ hex
      else
        acc.push c

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

private def jsonArr (xs : List String) : String :=
  "[" ++ String.intercalate "," xs ++ "]"

private def binderInfoStr : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

private structure ExportState where
  nextNameId : Nat := 1
  nextLevelId : Nat := 1
  nextExprId : Nat := 1
  nameMap : Std.HashMap Name Nat := {}
  levelMap : Std.HashMap Level Nat := {}
  exprMap : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

private abbrev ExportM := StateT ExportState (Except String)

private def emit (line : String) : ExportM Unit :=
  modify fun st => { st with lines := st.lines.push line }

private partial def internName (n : Name) : ExportM Nat := do
  if n == .anonymous then
    return 0
  let st ← get
  if let some id := st.nameMap[n]? then
    return id
  match n with
  | .anonymous => return 0
  | .str pre s =>
    let preId ← internName pre
    let st ← get
    let id := st.nextNameId
    set { st with
      nextNameId := id + 1
      nameMap := st.nameMap.insert n id
      lines := st.lines.push s!"\{\"in\":{id},\"str\":\{\"pre\":{preId},\"str\":{jsonStr s}}}"
    }
    return id
  | .num pre i =>
    let preId ← internName pre
    let st ← get
    let id := st.nextNameId
    set { st with
      nextNameId := id + 1
      nameMap := st.nameMap.insert n id
      lines := st.lines.push s!"\{\"in\":{id},\"num\":\{\"pre\":{preId},\"i\":{i}}}"
    }
    return id

private partial def internLevel (l : Level) : ExportM Nat := do
  if l == .zero then
    return 0
  let st ← get
  if let some id := st.levelMap[l]? then
    return id
  match l with
  | .zero => return 0
  | .succ a =>
    let aid ← internLevel a
    let st ← get
    let id := st.nextLevelId
    set { st with
      nextLevelId := id + 1
      levelMap := st.levelMap.insert l id
      lines := st.lines.push s!"\{\"il\":{id},\"succ\":{aid}}"
    }
    return id
  | .max a b =>
    let aid ← internLevel a
    let bid ← internLevel b
    let st ← get
    let id := st.nextLevelId
    set { st with
      nextLevelId := id + 1
      levelMap := st.levelMap.insert l id
      lines := st.lines.push s!"\{\"il\":{id},\"max\":[{aid},{bid}]}"
    }
    return id
  | .imax a b =>
    let aid ← internLevel a
    let bid ← internLevel b
    let st ← get
    let id := st.nextLevelId
    set { st with
      nextLevelId := id + 1
      levelMap := st.levelMap.insert l id
      lines := st.lines.push s!"\{\"il\":{id},\"imax\":[{aid},{bid}]}"
    }
    return id
  | .param n =>
    let nid ← internName n
    let st ← get
    let id := st.nextLevelId
    set { st with
      nextLevelId := id + 1
      levelMap := st.levelMap.insert l id
      lines := st.lines.push s!"\{\"il\":{id},\"param\":{nid}}"
    }
    return id
  | .mvar _ =>
    throw "cannot export level metavariable"

private partial def internExpr (e : Expr) : ExportM Nat := do
  let e := match e with | .mdata _ b => b | _ => e
  let st ← get
  if let some id := st.exprMap[e]? then
    return id
  let (id, line) ← match e with
    | .bvar k =>
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"bvar\":{k}}")
    | .sort u =>
      let uid ← internLevel u
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"sort\":{uid}}")
    | .const n us =>
      let nid ← internName n
      let uids ← us.mapM internLevel
      let usJson := jsonArr (uids.map toString)
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"const\":\{\"name\":{nid},\"us\":{usJson}}}")
    | .app f a =>
      let fid ← internExpr f
      let aid ← internExpr a
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"app\":\{\"fn\":{fid},\"arg\":{aid}}}")
    | .lam n t b bi =>
      let nid ← internName n
      let tid ← internExpr t
      let bid ← internExpr b
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"lam\":\{\"name\":{nid},\"type\":{tid},\"body\":{bid},\"binderInfo\":{jsonStr (binderInfoStr bi)}}}")
    | .forallE n t b bi =>
      let nid ← internName n
      let tid ← internExpr t
      let bid ← internExpr b
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"forallE\":\{\"name\":{nid},\"type\":{tid},\"body\":{bid},\"binderInfo\":{jsonStr (binderInfoStr bi)}}}")
    | .letE n t v b nondep =>
      let nid ← internName n
      let tid ← internExpr t
      let vid ← internExpr v
      let bid ← internExpr b
      let ndStr := if nondep then "true" else "false"
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"letE\":\{\"name\":{nid},\"type\":{tid},\"value\":{vid},\"body\":{bid},\"nondep\":{ndStr}}}")
    | .proj n idx s =>
      let nid ← internName n
      let sid ← internExpr s
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"proj\":\{\"typeName\":{nid},\"idx\":{idx},\"struct\":{sid}}}")
    | .lit (.natVal n) =>
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"natVal\":{jsonStr (toString n)}}")
    | .lit (.strVal s) =>
      let st ← get
      let id := st.nextExprId
      set { st with nextExprId := id + 1 }
      pure (id, s!"\{\"ie\":{id},\"strVal\":{jsonStr s}}")
    | .mdata _ b =>
      let bid ← internExpr b
      return bid
    | .fvar _ =>
      throw "cannot export free variable"
    | .mvar _ =>
      throw "cannot export expression metavariable"
  modify fun st => { st with
    exprMap := st.exprMap.insert e id
    lines := st.lines.push line
  }
  return id

private def collectConsts (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => collectConsts a (collectConsts f acc)
  | .lam _ t b _ => collectConsts b (collectConsts t acc)
  | .forallE _ t b _ => collectConsts b (collectConsts t acc)
  | .letE _ t v b _ => collectConsts b (collectConsts v (collectConsts t acc))
  | .mdata _ b => collectConsts b acc
  | .proj n _ s => (collectConsts s acc).insert n
  | _ => acc

private def isPropInductiveType (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .mdata _ b => go b
    | .sort .zero => true
    | _ => false
  go e

private def repName (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.inductInfo iv) => iv.all.headD n
  | some (.ctorInfo cv) =>
    match env.find? cv.induct with
    | some (.inductInfo iv) => iv.all.headD cv.induct
    | _ => cv.induct
  | some (.recInfo rv) =>
    let indName := rv.all.headD n
    match env.find? indName with
    | some (.inductInfo iv) => iv.all.headD indName
    | _ => indName
  | _ => n

private def internLevelParams (ps : List Name) : ExportM String := do
  let ids ← ps.mapM internName
  return jsonArr (ids.map toString)

private def quotKindStr : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind  => "ind"

private partial def collectIndGroupNames (env : Environment) (rep : Name) : NameSet :=
  match env.find? rep with
  | some (.inductInfo iv) =>
    let s := iv.all.foldl (init := {}) fun acc indN =>
      let acc := acc.insert indN
      let acc := match env.find? indN with
        | some (.inductInfo iv2) => iv2.ctors.foldl (·.insert ·) acc
        | _ => acc
      let recN := mkRecName indN
      if env.contains recN then acc.insert recN else acc
    s
  | _ => ({} : NameSet).insert rep

private def exportDecl (env : Environment) (rep : Name) : ExportM Unit := do
  let some ci := env.find? rep
    | throw s!"missing constant `{rep}`"
  match ci with
  | .axiomInfo av =>
    let nid ← internName av.name
    let lps ← internLevelParams av.levelParams
    let tid ← internExpr av.type
    emit s!"\{\"axiom\":\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid}}}"
  | .defnInfo dv =>
    let nid ← internName dv.name
    let lps ← internLevelParams dv.levelParams
    let tid ← internExpr dv.type
    let vid ← internExpr dv.value
    emit s!"\{\"def\":\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid},\"value\":{vid}}}"
  | .opaqueInfo ov =>
    let nid ← internName ov.name
    let lps ← internLevelParams ov.levelParams
    let tid ← internExpr ov.type
    let vid ← internExpr ov.value
    emit s!"\{\"def\":\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid},\"value\":{vid}}}"
  | .thmInfo tv =>
    let nid ← internName tv.name
    let lps ← internLevelParams tv.levelParams
    let tid ← internExpr tv.type
    let vid ← internExpr tv.value
    emit s!"\{\"thm\":\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid},\"value\":{vid}}}"
  | .quotInfo qv =>
    let nid ← internName qv.name
    let lps ← internLevelParams qv.levelParams
    let tid ← internExpr qv.type
    emit s!"\{\"quot\":\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid},\"kind\":{jsonStr (quotKindStr qv.kind)}}}"
  | .inductInfo iv =>
    let mut typeJsons : List String := []
    let mut ctorJsons : List String := []
    let mut recJsons : List String := []
    for indN in iv.all do
      let some (.inductInfo ind) := env.find? indN
        | throw s!"missing inductive `{indN}`"
      let nid ← internName ind.name
      let lps ← internLevelParams ind.levelParams
      let tid ← internExpr ind.type
      let isProp := isPropInductiveType ind.type
      let recN := mkRecName ind.name
      let allowsLarge : Bool := match env.find? recN with
        | some (.recInfo rv) => decide (rv.levelParams.length > ind.levelParams.length)
        | _ => !isProp
      let isPropStr := if isProp then "true" else "false"
      let largeStr := if allowsLarge then "true" else "false"
      typeJsons := typeJsons ++ [
        s!"\{\"name\":{nid},\"levelParams\":{lps},\"type\":{tid},\"numParams\":{ind.numParams},\"numIndices\":{ind.numIndices},\"isProp\":{isPropStr},\"allowsLargeElim\":{largeStr}}"
      ]
      for ctorN in ind.ctors do
        let some (.ctorInfo cv) := env.find? ctorN
          | throw s!"missing constructor `{ctorN}`"
        let cnid ← internName cv.name
        let ctid ← internExpr cv.type
        ctorJsons := ctorJsons ++ [
          s!"\{\"name\":{cnid},\"type\":{ctid},\"numFields\":{cv.numFields}}"
        ]
      if let some (.recInfo rv) := env.find? recN then
        let rnid ← internName rv.name
        let rlps ← internLevelParams rv.levelParams
        let rtid ← internExpr rv.type
        let mut ruleJsons : List String := []
        for rule in rv.rules do
          let ctorId ← internName rule.ctor
          let rhsId ← internExpr rule.rhs
          ruleJsons := ruleJsons ++ [
            s!"\{\"ctor\":{ctorId},\"nfields\":{rule.nfields},\"rhs\":{rhsId}}"
          ]
        let kStr := if rv.k then "true" else "false"
        let uStr := if rv.isUnsafe then "true" else "false"
        recJsons := recJsons ++ [
          s!"\{\"name\":{rnid},\"levelParams\":{rlps},\"type\":{rtid},\"numParams\":{rv.numParams},\"numIndices\":{rv.numIndices},\"numMotives\":{rv.numMotives},\"numMinors\":{rv.numMinors},\"rules\":{jsonArr ruleJsons},\"k\":{kStr},\"isUnsafe\":{uStr}}"
        ]
    emit s!"\{\"inductive\":\{\"types\":{jsonArr typeJsons},\"ctors\":{jsonArr ctorJsons},\"recs\":{jsonArr recJsons}}}"
  | .ctorInfo _ | .recInfo _ =>
    throw s!"internal error: unexpected non-representative inductive member `{rep}`"

private partial def visitDecl (env : Environment) (n : Name) (visited : NameSet) :
    ExportM NameSet := do
  let rep := repName env n
  if visited.contains rep then
    return visited
  let some ci := env.find? rep
    | throw s!"missing constant `{rep}`"
  let groupNames := collectIndGroupNames env rep
  let mut refs : NameSet := {}
  match ci with
  | .axiomInfo av =>
    refs := collectConsts av.type
  | .defnInfo dv =>
    refs := collectConsts dv.value (collectConsts dv.type)
  | .opaqueInfo ov =>
    refs := collectConsts ov.value (collectConsts ov.type)
  | .thmInfo tv =>
    refs := collectConsts tv.value (collectConsts tv.type)
  | .quotInfo qv =>
    refs := collectConsts qv.type
  | .inductInfo iv =>
    for indN in iv.all do
      if let some (.inductInfo ind) := env.find? indN then
        refs := collectConsts ind.type refs
        for ctorN in ind.ctors do
          if let some (.ctorInfo cv) := env.find? ctorN then
            refs := collectConsts cv.type refs
        let recN := mkRecName ind.name
        if let some (.recInfo rv) := env.find? recN then
          refs := collectConsts rv.type refs
          for rule in rv.rules do
            refs := collectConsts rule.rhs refs
  | .ctorInfo _ | .recInfo _ =>
    throw s!"internal error: non-representative `{rep}`"

  -- Mark `rep` visited before recursing to guard against unexpected cycles
  let mut vis := visited.insert rep
  for dep in refs.toList do
    if !groupNames.contains dep then
      vis ← visitDecl env dep vis
  exportDecl env rep
  return vis

/-- Export the transitive closure of `roots` from `env` as `lean4export` v3.1.0 NDJSON lines. -/
def exportNdjsonLines (env : Environment) (roots : Array Name) : Except String (Array String) := do
  let action : ExportM Unit := do
    emit "{\"meta\":{\"format\":\"lean4export\",\"version\":\"3.1.0\"}}"
    let mut visited : NameSet := {}
    for r in roots do
      visited ← visitDecl env r visited
  let (_, st) ← action.run {}
  return st.lines

/-- Export the transitive closure of `roots` from `env` as a single NDJSON string. -/
def exportNdjson (env : Environment) (roots : Array Name) : Except String String := do
  let lines ← exportNdjsonLines env roots
  return String.intercalate "\n" lines.toList ++ "\n"

end SiliconIR.Spine
