/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetInner
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetOuter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding

/-! A determinant-based evaluator for a proposed rounding. Projection,
formation of the scaled matrix, expression generation and scheduling
are not included in the arithmetic receipts. -/
namespace FlatnessBits.DetSandwich
open FlatnessGeometry FractionExpr
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Shape n) (a : Fin n → ℚ)

def innerRows := DetInner.rows A b (innerMatrix C) a

def test : Option (Bool × ℕ) := do
  let (unit,t) ← DetSign.test (DetExpr.expr C)
  if !unit then return (false,t)
  let (inner,u) ← FractionCost.run (innerRows A b C a)
  if !inner then return (false,t+u)
  if !(BoundedTest.check A b) then return (false,t+u)
  let (outer,v) ← DetOuter.test A b C a
  return (outer,t+u+v)

def subtotal :=
  let t := DetSign.subtotal (DetExpr.expr C)
  if C.det ≠ 0 then
    let u := ((innerRows A b C a).map FractionEval.steps).sum
    if InnerTest.check A b (innerMatrix C) a && BoundedTest.check A b
    then t+u+DetOuter.subtotal A b C a else t+u
  else t

theorem execution :
    test A b C a = some (ExactRounding.check A b C a, subtotal A b C a) := by
  by_cases hc : C.det ≠ 0
  · have hi : (innerRows A b C a).all (fun e ↦ decide (0 ≤ val e)) =
        InnerTest.check A b (innerMatrix C) a :=
      Bool.eq_iff_iff.mpr (DetInner.rows_spec A b _ a
        (innerMatrix_nonsingular (isUnit_iff_ne_zero.mpr hc)))
    cases hb : BoundedTest.check A b <;> cases he : InnerTest.check A b (innerMatrix C) a <;>
      simp only [test,DetSign.execution,DetExpr.expr_val,if_pos hc,decide_eq_true hc,
        Option.bind_eq_bind,Option.bind_some, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false, if_true, FractionCost.execution, hi, he, hb, DetOuter.execution,
        ExactRounding.check, Bool.true_and, Bool.false_and, subtotal, pure]
  · simp [test,DetSign.execution,DetExpr.expr_val,hc,subtotal,ExactRounding.check]

theorem correct : (∃ t, test A b C a = some (true, t)) ↔
    IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
    rational_matrix_polyhedron A b ⊆ E C a := by
  rw [execution, ← ExactRounding.check_iff]
  simp

def budget (m n w : ℕ) :=
  2 * FractionCost.limit (w+6) + m * 2 * FractionCost.limit w +
    m^n * DetOuter.rowLimit m w

theorem bound (w : ℕ) (hd : weight (DetExpr.expr C) ≤ w)
    (hi : ∀ e ∈ innerRows A b C a, weight e ≤ w)
    (ho : ∀ r, weight (DetRows.denom A r) ≤ w ∧
      (∀ e ∈ DetRows.rows A b r, weight e ≤ w) ∧ weight (DetRows.gap A b C a r) ≤ w) :
    subtotal A b C a ≤ budget m n w := by
  have ht := (DetSign.bound _).trans
    (Nat.mul_le_mul_left 2 (FractionCost.mono (Nat.add_le_add_right hd 6)))
  have hu := FractionCost.sum_bound _ _ hi
  have hr : (innerRows A b C a).length = m * 2 := DetInner.length _ _ _ _
  rw [hr] at hu
  have hv := DetOuter.subtotal_bound A b C a w ho
  unfold subtotal budget
  dsimp only
  split
  · split
    · exact Nat.add_le_add (Nat.add_le_add ht hu) hv
    · exact (Nat.add_le_add ht hu).trans (Nat.le_add_right _ _)
  · exact ht.trans (by omega)

end FlatnessBits.DetSandwich
