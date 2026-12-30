/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_1_theorem_1_8

/-! Executable version of the row reduction in Theorem 1.8 for (9.9).
The two-coordinate step uses the concrete Bézout matrix from Theorem 1.7.
No inverse is computed. -/
namespace FlatnessBits.NormalForm

open scoped Matrix
variable {n : ℕ}

def pair (x y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if x = 0 ∧ y = 0 then 1
  else
    let g : ℤ := Int.gcd x y
    !![Int.gcdA x y, -(y / g); Int.gcdB x y, x / g]

theorem pair_spec (x y : ℤ) :
    (pair x y).det = 1 ∧ ![x,y] ᵥ* pair x y = ![(Int.gcd x y : ℤ),0] := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [pair]
  · rw [pair, if_neg h]
    exact ⟨Int.bezoutCompletionDet x y (by tauto), Int.bezoutCompletionVecMul x y⟩

def transform : {n : ℕ} → (Fin n → ℤ) → Matrix (Fin n) (Fin n) ℤ
  | 0, _ => 1
  | 1, a => fun _ _ ↦ if 0 ≤ a 0 then 1 else -1
  | _ + 2, a =>
    let xs := Fin.tail a
    liftTailMatrix (transform xs) * liftHeadMatrix (pair (a 0) (coefficientGcd xs))

theorem head_spec (x : ℤ) (xs : Fin (n + 1) → ℤ) :
    (Fin.cons x (coefficientGcdNormalFormRow xs)) ᵥ*
        liftHeadMatrix (n := n) (pair x (coefficientGcd xs)) =
      coefficientGcdNormalFormRow (Fin.cons x xs) := by
  rw [coefficientGcdNormalFormRow_eq_cons, vecMul_liftHeadMatrix,
    (pair_spec x (coefficientGcd xs)).2, coefficientGcdNormalFormRow_eq_cons, coefficientGcd_cons]
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => cases j using Fin.cases <;> simp

theorem transform_spec (a : Fin n → ℤ) :
    IsUnit (transform a).det ∧ a ᵥ* transform a = coefficientGcdNormalFormRow a := by
  induction n with
  | zero =>
    refine ⟨by simp [transform], ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    cases n with
    | zero =>
      constructor
      · by_cases h : 0 ≤ a 0 <;> simp [transform, h]
      · ext j
        fin_cases j
        by_cases h : 0 ≤ a 0
        · simp [transform, h, Matrix.vecMul, dotProduct, coefficientGcdNormalFormRow, coefficientGcd]
          simpa [Int.abs_eq_normalize] using (abs_of_nonneg h).symm
        · simp [transform, h, Matrix.vecMul, dotProduct, coefficientGcdNormalFormRow,
            coefficientGcd]
          simpa [Int.abs_eq_normalize] using (abs_of_neg (lt_of_not_ge h)).symm
    | succ n =>
      refine Fin.consCases ?_ a
      intro x xs
      obtain ⟨hs, hf⟩ := ih xs
      simp only [transform, Fin.tail_cons, Fin.cons_zero]
      constructor
      · rw [Matrix.det_mul]
        obtain ⟨V, hV, hV'⟩ := (Matrix.isUnit_det_iff_exists_int_inverse _).mp hs
        have hp : IsUnit (pair x (coefficientGcd xs)).det := by
          rw [(pair_spec x _).1]
          exact isUnit_one
        obtain ⟨W, hW, hW'⟩ := (Matrix.isUnit_det_iff_exists_int_inverse _).mp hp
        exact IsUnit.mul
          ((Matrix.isUnit_det_iff_exists_int_inverse _).mpr
            ⟨liftTailMatrix V, liftTailMatrix_mul hV, liftTailMatrix_mul hV'⟩)
          ((Matrix.isUnit_det_iff_exists_int_inverse _).mpr
            ⟨liftHeadMatrix W, liftHeadMatrix_mul hW, liftHeadMatrix_mul hW'⟩)
      · rw [← Matrix.vecMul_vecMul, vecMul_liftTailMatrix, hf]
        exact head_spec x xs

end FlatnessBits.NormalForm
