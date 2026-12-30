/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackSign

namespace FlatnessBits.StackOuter
open DetRows FractionExpr
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ) (r : Fin n → Fin m)

def row : Option (Bool × ℕ) := do
  let (ok, t) ← StackSign.test (denom A r)
  if !ok then return (true, t)
  let (feas, u) ← StackEval.all (rows A b r)
  if !feas then return (true, t+u)
  let (ball, v) ← StackEval.test (gap A b C a r)
  return (ball, t+u+v)

def charge :=
  let t := StackSign.subtotal (denom A r)
  if (A.submatrix r id).det = 0 then t else
    let u := ((rows A b r).map StackEval.steps).sum
    if VertexTest.feasible A b (VertexTest.candidate A b r)
    then t + u + StackEval.steps (gap A b C a r) else t+u

theorem row_spec :
    row A b C a r = some (VertexTest.testRow A b C a r, charge A b C a r) := by
  by_cases h : (A.submatrix r id).det = 0
  · simp [row, StackSign.execution, denom_val, h, VertexTest.testRow, charge]
  have hu := isUnit_iff_ne_zero.mpr h
  have hf := Bool.eq_iff_iff.mpr (rows_spec A b r hu)
  have hg : decide (0 ≤ val (gap A b C a r)) =
      VertexTest.inside C a (VertexTest.candidate A b r) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, gap_spec A b C a r hu])
  cases he : VertexTest.feasible A b (VertexTest.candidate A b r) <;>
    simp only [row, StackSign.execution, denom_val, h, ne_eq, not_false_eq_true,
      decide_true, Option.bind_eq_bind, Option.bind_some, Bool.not_true,
      Bool.false_eq_true, if_false, StackEval.all_spec, hf, he, StackEval.test_spec,
      hg, VertexTest.testRow, charge, Bool.not_false, if_true, pure]

def scan : List (Fin n → Fin m) → Option (Bool × ℕ)
  | [] => some (true, 0)
  | i :: is => do
    let (p, t) ← row A b C a i
    let (q, u) ← scan is
    return (p && q, t+u)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    scan A b C a rs =
      some (rs.all (VertexTest.testRow A b C a), (rs.map (charge A b C a)).sum) := by
  induction rs with
  | nil => rfl
  | cons i is ih => simp [scan, row_spec, ih]

def test := scan A b C a (VertexTest.tuples m n)
def subtotal := ((VertexTest.tuples m n).map (charge A b C a)).sum

theorem execution :
    test A b C a = some (VertexTest.check A b C a, subtotal A b C a) :=
  scan_spec A b C a _

theorem each : StackFrames.Compared (DetOuter.charge A b C a r) (charge A b C a r) := by
  obtain ⟨l, u⟩ := StackSign.comparison (denom A r)
  have hi := StackEval.sums (f := FractionEval.steps) (g := StackEval.steps)
    (fun e ↦ (StackEval.stages e).2) (rows A b r)
  have hg := (StackEval.stages (gap A b C a r)).2
  simp only [StackFrames.Compared, DetOuter.charge, charge]
  split_ifs <;> omega

theorem comparison : StackFrames.Compared (DetOuter.subtotal A b C a) (subtotal A b C a) :=
  StackEval.sums (each A b C a) (VertexTest.tuples m n)

end FlatnessBits.StackOuter
