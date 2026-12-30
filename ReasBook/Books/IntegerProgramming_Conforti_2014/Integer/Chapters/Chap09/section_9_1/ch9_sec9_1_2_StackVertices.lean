/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackSign
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedVertices

namespace FlatnessBits.StackVertices
open VertexTest DetRows FractionExpr Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def row (r : Fin n → Fin m) : Option (Option (Fin n → ℚ) × ℕ) := do
  let (ok, t) ← StackSign.test (denom A r)
  if !ok then return (none, t)
  let (feas, u) ← StackEval.all (rows A b r)
  if !feas then return (none, t+u)
  let (v, s) ← StackVertex.run A b r
  return (some v, t+u+s)

def charge (r : Fin n → Fin m) :=
  let t := StackSign.subtotal (denom A r)
  if (A.submatrix r id).det = 0 then t else
    let u := ((rows A b r).map StackEval.steps).sum
    if feasible A b (candidate A b r) then t+u+StackVertex.cost A b r else t+u

theorem row_spec (r : Fin n → Fin m) :
    row A b r = some ((if VertexList.valid A b r then some (candidate A b r) else none),
      charge A b r) := by
  by_cases h : (A.submatrix r id).det = 0
  · simp [row, StackSign.execution, denom_val, h, VertexList.valid, charge]
  have hu := isUnit_iff_ne_zero.mpr h
  have hf := Bool.eq_iff_iff.mpr (rows_spec A b r hu)
  cases he : feasible A b (candidate A b r) <;>
    simp [row, StackSign.execution, denom_val, h, StackEval.all_spec, hf, he,
      StackVertex.execution A b r hu, VertexList.valid, charge]

def scan : List (Fin n → Fin m) → Option (List (Fin n → ℚ) × ℕ)
  | [] => some ([], 0)
  | r :: rs => do
    let (x, t) ← row A b r
    let (xs, u) ← scan rs
    return (x.toList ++ xs, t+u)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    scan A b rs = some ((rs.filter (VertexList.valid A b)).map (candidate A b),
      (rs.map (charge A b)).sum) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : VertexList.valid A b r <;> simp [scan, row_spec, ih, h]

def run := scan A b (tuples m n)
def cost := ((tuples m n).map (charge A b)).sum

theorem execution : run A b = some (VertexList.points A b, cost A b) :=
  scan_spec A b _


theorem each (r : Fin n → Fin m) :
    ReducedVertices.charge A b r ≤ charge A b r ∧
      charge A b r ≤ 3 * ReducedVertices.charge A b r := by
  have h := StackEval.sums (f := FractionEval.steps) (g := StackEval.steps)
    (fun e ↦ (StackEval.stages e).2) (rows A b r)
  have hs := StackSign.comparison (denom A r)
  have hv := StackVertex.comparison A b r
  unfold StackFrames.Compared at hs hv
  simp only [charge, ReducedVertices.charge]
  split_ifs <;> omega

theorem accounting :
    run A b = some (VertexList.points A b, cost A b) ∧
    ReducedVertices.cost A b ≤ cost A b ∧ cost A b ≤ 3 * ReducedVertices.cost A b :=
  ⟨execution A b, StackEval.sums (each A b) (tuples m n)⟩

end FlatnessBits.StackVertices
