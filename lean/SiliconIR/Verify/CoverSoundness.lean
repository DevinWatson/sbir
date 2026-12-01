/-
  SiliconIR.Verify.CoverSoundness
  Mechanized soundness of Cube-and-Conquer cover refutation (`cover_unsat`,
  cf. Szeider arXiv:2607.00815v2 Lemma 17) and resumable chunked LRAT
  snapshot chaining with chunk-boundary compaction (`chunkChain_unsat`).
  Init-only Lean 4.37; zero `sorry`, zero `ofReduceBool`, zero `native_decide`.
-/

namespace SiliconIR.Verify.Cover

/-- Propositional literal: positive or negative variable index. -/
inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
  deriving Repr, BEq, DecidableEq

/-- Literal negation. -/
def Lit.negate : Lit → Lit
  | .pos v => .neg v
  | .neg v => .pos v

/-- Evaluate a literal under a Boolean assignment. -/
def Lit.eval (α : Nat → Bool) : Lit → Bool
  | .pos v => α v
  | .neg v => !(α v)

theorem Lit.eval_negate (α : Nat → Bool) (l : Lit) :
    l.negate.eval α = !(l.eval α) := by
  cases l <;> simp [Lit.negate, Lit.eval]

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- A CNF formula is a conjunction of clauses. -/
abbrev Cnf := List Clause

/-- A cube is a conjunction of literals. -/
abbrev Cube := List Lit

/-- Evaluate a clause (disjunction). -/
def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCnf (α : Nat → Bool) (f : Cnf) : Bool :=
  f.all (evalClause α)

/-- Evaluate a cube (conjunction of literals). -/
def evalCube (α : Nat → Bool) (c : Cube) : Bool :=
  c.all (Lit.eval α)

/-- Semantic unsatisfiability of a CNF formula. -/
def Unsat (f : Cnf) : Prop :=
  ∀ α : Nat → Bool, evalCnf α f = false

/-- Semantic satisfiability of a CNF formula. -/
def Sat (f : Cnf) : Prop :=
  ∃ α : Nat → Bool, evalCnf α f = true

/-- Negation of a cube `l_1 ∧ ... ∧ l_k` as the clause `(¬l_1 ∨ ... ∨ ¬l_k)`. -/
def negateCube (c : Cube) : Clause :=
  c.map Lit.negate

/-- Represent a cube `l_1 ∧ ... ∧ l_k` as a CNF of unit clauses `[l_1], ..., [l_k]`. -/
def cubeToUnits (c : Cube) : Cnf :=
  c.map (fun l => [l])

theorem evalClause_negateCube (α : Nat → Bool) (c : Cube) :
    evalClause α (negateCube c) = !(evalCube α c) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalClause, negateCube, evalCube, List.map_cons, List.any_cons, List.all_cons,
      Lit.eval_negate]
    cases hl : Lit.eval α l
    · simp
    · simp only [Bool.not_true, Bool.false_or, Bool.true_and]
      exact ih

theorem evalCnf_cubeToUnits (α : Nat → Bool) (c : Cube) :
    evalCnf α (cubeToUnits c) = evalCube α c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalCnf, evalClause, cubeToUnits, evalCube, List.map_cons, List.all_cons,
      List.any_cons, List.any_nil, Bool.or_false]
    cases Lit.eval α l
    · simp
    · simp only [Bool.true_and]
      exact ih

theorem evalCnf_append (α : Nat → Bool) (f g : Cnf) :
    evalCnf α (f ++ g) = (evalCnf α f && evalCnf α g) := by
  induction f with
  | nil => simp [evalCnf]
  | cons c cs ih =>
    simp only [List.cons_append, evalCnf, List.all_cons]
    cases evalClause α c
    · simp
    · simp only [Bool.true_and]
      exact ih

private theorem exists_false_of_evalCnf_map_false
    (cubes : List Cube) (α : Nat → Bool)
    (h : evalCnf α (cubes.map negateCube) = false) :
    ∃ c, c ∈ cubes ∧ evalClause α (negateCube c) = false := by
  induction cubes with
  | nil => simp [evalCnf] at h
  | cons c cs ih =>
    simp only [List.map_cons, evalCnf, List.all_cons] at h
    cases hc : evalClause α (negateCube c)
    · exact ⟨c, List.Mem.head _, hc⟩
    · rw [hc, Bool.true_and] at h
      have ⟨c', hmem, hfalse⟩ := ih h
      exact ⟨c', List.Mem.tail _ hmem, hfalse⟩

/-- Cube-and-Conquer Cover Refutation Soundness (Lemma 17):
    If `(¬c_1) ∧ ... ∧ (¬c_m)` is UNSAT (so `c_1 ∨ ... ∨ c_m` covers all assignments)
    and every leaf `F ∧ c_i` is UNSAT, then `F` is UNSAT. -/
theorem cover_unsat (f : Cnf) (cubes : List Cube)
    (hcover : Unsat (cubes.map negateCube))
    (hleaves : ∀ c, c ∈ cubes → Unsat (f ++ cubeToUnits c)) :
    Unsat f := by
  intro α
  have hcov := hcover α
  have ⟨c, hmem, hneg⟩ := exists_false_of_evalCnf_map_false cubes α hcov
  rw [evalClause_negateCube] at hneg
  have hcube : evalCube α c = true := by
    cases hc : evalCube α c
    · rw [hc] at hneg
      cases hneg
    · rfl
  have hleaf := hleaves c hmem α
  rw [evalCnf_append, evalCnf_cubeToUnits, hcube] at hleaf
  cases hf : evalCnf α f
  · rfl
  · rw [hf] at hleaf
    cases hleaf

-- ============================================================================
-- Resumable Chunked LRAT Composition & Boundary Compaction Soundness
-- ============================================================================

/-- A single verified transition (RUP addition, RAT addition, clause deletion,
    or chunk-boundary live-clause compaction) preserves satisfiability. -/
def EquisatStep (db1 db2 : Cnf) : Prop :=
  Sat db1 → Sat db2

private theorem evalCnf_mem_true {db : Cnf} {α : Nat → Bool}
    (h : evalCnf α db = true) {c : Clause} (hmem : c ∈ db) :
    evalClause α c = true := by
  induction db with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [evalCnf, List.all_cons] at h
    cases hd : evalClause α d
    · rw [hd] at h
      cases h
    · rw [hd, Bool.true_and] at h
      cases hmem with
      | head => exact hd
      | tail _ htl => exact ih h htl

private theorem evalCnf_of_subset {db1 db2 : Cnf} {α : Nat → Bool}
    (hsub : ∀ c, c ∈ db2 → c ∈ db1)
    (h : evalCnf α db1 = true) :
    evalCnf α db2 = true := by
  induction db2 with
  | nil => rfl
  | cons c cs ih =>
    have hc : evalClause α c = true := evalCnf_mem_true h (hsub c (List.Mem.head _))
    have hcs : evalCnf α cs = true := ih (fun d hd => hsub d (List.Mem.tail _ hd))
    show (evalClause α c && evalCnf α cs) = true
    rw [hc, hcs]
    rfl

/-- Adding a RUP-implied clause preserves satisfiability. -/
theorem rup_step_sound (db : Cnf) (c : Clause)
    (hrup : ∀ α, evalCnf α db = true → evalClause α c = true) :
    EquisatStep db (c :: db) := by
  intro ⟨α, hα⟩
  refine ⟨α, ?_⟩
  show (evalClause α c && evalCnf α db) = true
  rw [hrup α hα, hα]
  rfl

/-- Deleting clauses preserves satisfiability. -/
theorem delete_step_sound (db1 db2 : Cnf)
    (hsub : ∀ c, c ∈ db2 → c ∈ db1) :
    EquisatStep db1 db2 := by
  intro ⟨α, hα⟩
  exact ⟨α, evalCnf_of_subset hsub hα⟩

/-- Chunk-boundary compaction (purging deleted slots and rebuilding the live
    clause database with a subset of clauses) preserves satisfiability. -/
theorem compact_boundary_sound (db1 db2 : Cnf)
    (hsub : ∀ c, c ∈ db2 → c ∈ db1) :
    EquisatStep db1 db2 :=
  delete_step_sound db1 db2 hsub

/-- Composing two verified chunk transitions yields a verified transition. -/
theorem chunk_compose (db0 db1 db2 : Cnf)
    (h01 : EquisatStep db0 db1)
    (h12 : EquisatStep db1 db2) :
    EquisatStep db0 db2 :=
  fun h => h12 (h01 h)

/-- Multi-chunk snapshot chain from initial CNF `db0` to final snapshot `dbk`. -/
inductive ChunkChain : Cnf → Cnf → Prop where
  | refl (db : Cnf) : ChunkChain db db
  | step (db0 db1 db2 : Cnf) :
      EquisatStep db0 db1 → ChunkChain db1 db2 → ChunkChain db0 db2

theorem chunkChain_sound (db0 dbk : Cnf) (h : ChunkChain db0 dbk) :
    EquisatStep db0 dbk := by
  induction h with
  | refl _ => exact fun hs => hs
  | step _ _ _ hstep _ ih => exact fun hs => ih (hstep hs)

/-- Any CNF containing the empty clause `[]` is UNSAT. -/
theorem empty_clause_unsat (db : Cnf) (hmem : [] ∈ db) : Unsat db := by
  intro α
  cases h : evalCnf α db
  · rfl
  · have he := evalCnf_mem_true h hmem
    simp [evalClause] at he

/-- End-to-end Chunked LRAT Soundness:
    If a valid chain of snapshots (`start` → `mid`* → `finish`, with boundary
    compaction at every step) reaches a database containing the empty clause `[]`,
    then the original formula `db0` is UNSAT. -/
theorem chunkChain_unsat (db0 dbk : Cnf)
    (hchain : ChunkChain db0 dbk)
    (hempty : [] ∈ dbk) :
    Unsat db0 := by
  intro α
  cases h : evalCnf α db0
  · rfl
  · have ⟨β, hβ⟩ := chunkChain_sound db0 dbk hchain ⟨α, h⟩
    have hbot := empty_clause_unsat dbk hempty β
    rw [hβ] at hbot
    cases hbot

end SiliconIR.Verify.Cover
