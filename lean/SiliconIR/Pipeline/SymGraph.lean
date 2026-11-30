/-
  SiliconIR.Pipeline.SymGraph
  Guardrail #1 — Typed AST / Environment Symbol Graph Extractor.
  Extracts every declaration under a namespace prefix from a live `Lean.Environment`:
    - `name`, `kind` (`thm`, `def`, `induct`, `ctor`, `rec`, `axiom`, `opaque`, `quot`)
    - `levelParams` (exact ordered list)
    - `binders` (exact ordered list of `(binderInfo, type_repr)` from `ConstantInfo.type` telescope)
    - `usedConstants` (sorted unique direct references via `Expr.getUsedConstants`)
  Emits deterministic JSON using `Lean.Json`.
-/

import Lean.Environment
import Lean.Data.Json

namespace SiliconIR.Pipeline

open Lean

/-- Classification of a Lean kernel declaration. -/
def declKindString : ConstantInfo → String
  | .thmInfo _    => "thm"
  | .defnInfo _   => "def"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"

/-- Canonical string tag for `Lean.BinderInfo`. -/
def binderInfoString : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

/-- Single binder extracted from an elaborated `ConstantInfo.type` telescope. -/
structure BinderEntry where
  name : String
  binderInfo : String
  typeRepr : String
  deriving Inhabited, Repr, BEq

def BinderEntry.toJson (b : BinderEntry) : Json :=
  Json.mkObj [
    ("name", Json.str b.name),
    ("binderInfo", Json.str b.binderInfo),
    ("type", Json.str b.typeRepr)
  ]

/-- Walk the `forallE` telescope of an elaborated kernel `Expr` and extract all
    explicit, implicit (`{...}` / `{{...}}`), and instance (`[...]`) binders. -/
def extractBinders (ty : Expr) : Array BinderEntry × String :=
  let rec go (e : Expr) (acc : Array BinderEntry) : Array BinderEntry × String :=
    match e with
    | .mdata _ inner => go inner acc
    | .forallE n dom body bi =>
      let entry : BinderEntry := {
        name := n.toString
        binderInfo := binderInfoString bi
        typeRepr := toString dom
      }
      go body (acc.push entry)
    | _ => (acc, toString e)
  go ty #[]

/-- Collect sorted, deduplicated direct constant references from a `ConstantInfo`
    via `Expr.getUsedConstants`. -/
def collectUsedConstants (ci : ConstantInfo) : Array String := Id.run do
  let mut set : NameSet := {}
  for c in ci.type.getUsedConstants do
    set := set.insert c
  let valOpt : Option Expr := match ci with
    | .defnInfo dv   => some dv.value
    | .thmInfo tv    => some tv.value
    | .opaqueInfo ov => some ov.value
    | _              => none
  if let some v := valOpt then
    for c in v.getUsedConstants do
      set := set.insert c
  let names := set.toList.map (·.toString) |>.toArray
  return names.qsort (· < ·)

/-- Single node in the typed environment symbol graph. -/
structure SymNode where
  name : String
  kind : String
  levelParams : Array String
  binders : Array BinderEntry
  returnType : String
  usedConstants : Array String
  deriving Inhabited, Repr

def SymNode.toJson (node : SymNode) : Json :=
  Json.mkObj [
    ("name", Json.str node.name),
    ("kind", Json.str node.kind),
    ("levelParams", Json.arr (node.levelParams.map Json.str)),
    ("binders", Json.arr (node.binders.map BinderEntry.toJson)),
    ("returnType", Json.str node.returnType),
    ("usedConstants", Json.arr (node.usedConstants.map Json.str))
  ]

/-- Deterministic typed symbol graph for all declarations under `nsPrefix`. -/
structure SymGraph where
  nsPrefix : String
  nodes : Array SymNode
  deriving Inhabited, Repr

/-- Extract a deterministic `SymGraph` from a live `Lean.Environment` for all
    declarations whose name begins with `nsPrefix`. -/
def extractSymGraph (env : Environment) (nsPrefix : Name := `SiliconIR) : SymGraph := Id.run do
  let mut collected : Array SymNode := #[]
  for (n, ci) in env.constants.toList do
    if nsPrefix.isPrefixOf n then
      let (binders, retTy) := extractBinders ci.type
      let node : SymNode := {
        name := n.toString
        kind := declKindString ci
        levelParams := ci.levelParams.toArray.map (·.toString)
        binders := binders
        returnType := retTy
        usedConstants := collectUsedConstants ci
      }
      collected := collected.push node
  let sorted := collected.qsort fun a b => a.name < b.name
  return { nsPrefix := nsPrefix.toString, nodes := sorted }

def SymGraph.toJson (g : SymGraph) : Json :=
  Json.mkObj [
    ("format", Json.str "symgraph-v1"),
    ("namespace", Json.str g.nsPrefix),
    ("count", Json.num g.nodes.size),
    ("symbols", Json.arr (g.nodes.map SymNode.toJson))
  ]

def SymGraph.toJsonString (g : SymGraph) : String :=
  g.toJson.pretty

end SiliconIR.Pipeline
