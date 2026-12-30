/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSign
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterTest

/-! Outer inclusion on cleared expressions. Each determinant is evaluated
on words. A singular system or infeasible vertex short-circuits the row.
Neither a rational inverse nor the coordinates of an intersection are
computed by the host in this test. -/
namespace FlatnessBits.DetOuter
open DetRows FractionExpr
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ) (r : Fin n → Fin m)

def row : Option (Bool × ℕ) := do
  let (ok,t) ← DetSign.test (denom A r)
  if !ok then return (true, t)
  let (feas,u) ← FractionCost.run (rows A b r)
  if !feas then return (true, t+u)
  let (ball,v) ← FractionEval.test (gap A b C a r)
  return (ball,t+u+v)

def charge :=
  let t := DetSign.subtotal (denom A r)
  if (A.submatrix r id).det = 0 then t else
    let u := ((rows A b r).map FractionEval.steps).sum
    if VertexTest.feasible A b (VertexTest.candidate A b r)
    then t + u + FractionEval.steps (gap A b C a r) else t+u

theorem row_spec :
    row A b C a r = some (VertexTest.testRow A b C a r, charge A b C a r) := by
  by_cases h : (A.submatrix r id).det = 0
  · simp [row,DetSign.execution,denom_val,h,VertexTest.testRow,charge]
  have hu := isUnit_iff_ne_zero.mpr h
  have hf := Bool.eq_iff_iff.mpr (rows_spec A b r hu)
  have hg : decide (0 ≤ val (gap A b C a r)) =
      VertexTest.inside C a (VertexTest.candidate A b r) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,gap_spec A b C a r hu])
  cases he : VertexTest.feasible A b (VertexTest.candidate A b r) <;>
    simp only [row, DetSign.execution, denom_val, h, ne_eq, not_false_eq_true,
      decide_true, Option.bind_eq_bind, Option.bind_some, Bool.not_true,
      Bool.false_eq_true, if_false, FractionCost.execution, hf, he, FractionEval.test_spec,
      hg, VertexTest.testRow, charge, Bool.not_false, if_true, pure]

def scan : List (Fin n → Fin m) → Option (Bool × ℕ)
  | [] => some (true, 0)
  | i :: is => do
    let (p,t) ← row A b C a i
    let (q,u) ← scan is
    return (p && q,t+u)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    scan A b C a rs =
      some (rs.all (VertexTest.testRow A b C a), (rs.map (charge A b C a)).sum) := by
  induction rs with
  | nil => rfl
  | cons i is ih => simp [scan,row_spec,ih]

def test := scan A b C a (VertexTest.tuples m n)
def subtotal := ((VertexTest.tuples m n).map (charge A b C a)).sum

theorem execution :
    test A b C a = some (VertexTest.check A b C a, subtotal A b C a) :=
  scan_spec A b C a _

def rowLimit (m w : ℕ) :=
  2 * FractionCost.limit (w+6) + m * FractionCost.limit w + FractionCost.limit w

theorem row_bound (w : ℕ)
    (hd : weight (denom A r) ≤ w) (hr : ∀ e ∈ rows A b r, weight e ≤ w)
    (hg : weight (gap A b C a r) ≤ w) : charge A b C a r ≤ rowLimit m w := by
  have ht := (DetSign.bound _).trans
    (Nat.mul_le_mul_left 2 (FractionCost.mono (Nat.add_le_add_right hd 6)))
  have hu := FractionCost.sum_bound _ _ hr
  rw [rows,List.length_map,List.length_finRange] at hu
  have hv := (FractionCost.bound _).trans (FractionCost.mono hg)
  unfold charge rowLimit
  dsimp only
  split
  · exact ht.trans (by omega)
  · split
    · exact Nat.add_le_add (Nat.add_le_add ht hu) hv
    · exact (Nat.add_le_add ht hu).trans (Nat.le_add_right _ _)

theorem subtotal_bound (w : ℕ)
    (h : ∀ j, weight (denom A j) ≤ w ∧ (∀ e ∈ rows A b j, weight e ≤ w) ∧
      weight (gap A b C a j) ≤ w) :
    subtotal A b C a ≤ m^n * rowLimit m w := by
  have aux (rs : List (Fin n → Fin m)) :
      (rs.map (charge A b C a)).sum ≤ rs.length * rowLimit m w := by
    induction rs with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
      obtain ⟨hd,hr,hg⟩ := h i
      exact Nat.add_le_add (row_bound A b C a i w hd hr hg) ih
  simpa only [VertexTest.tuples_length] using aux (VertexTest.tuples m n)

end FlatnessBits.DetOuter
