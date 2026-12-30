/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_theorem_1_10
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_6.ch1_sec1_6_definition_1_49

open Matrix

/-- Example 1.18. The difference between the third and second coordinates
recovers the parameter, up to translation by five. -/
theorem example_1_18 (a b c d : ℤ) :
    58*a + 24*b + 19*c + 2*d = 5 ∧ 10*a + 4*b + 3*c = 3 ∧ 3*a + 2*b = 5 ↔
    ∃ k : ℤ, a = -1+6*k ∧ b = 4-9*k ∧ c = -1-8*k ∧ d = -7+10*k := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨c-b+5, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨k, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Exercise 1.21. The second column cannot vanish under any unimodular
integer transformation of the real row [√5, 1]. -/
theorem exercise_1_21 (T : Matrix (Fin 2) (Fin 2) ℤ) (ht : IsUnit T.det) :
    ((!![Real.sqrt 5, 1] : Matrix (Fin 1) (Fin 2) ℝ) * T.map (Int.castRingHom ℝ)) 0 1 ≠ 0 := by
  intro he
  have h : Real.sqrt 5 * (T 0 1 : ℝ) + (T 1 1 : ℝ) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using he
  have h0 : T 0 1 = 0 := by
    by_contra hne
    have hi : Irrational (Real.sqrt 5) := by norm_num
    apply hi
    refine ⟨-(T 1 1 : ℚ) / T 0 1, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hne : (T 0 1 : ℝ) ≠ 0)).mpr
    linarith
  have h1 : T 1 1 = 0 := by simpa [h0] using h
  simp [Matrix.det_fin_two, h0, h1] at ht

namespace Exercise1_23

def A : Matrix (Fin 3) (Fin 5) ℤ :=
  !![2,4,4,8,0; 4,4,3,3,3; 5,7,0,0,5]

def U : Matrix (Fin 5) (Fin 5) ℤ :=
  !![3,-2,2,6,-2; 0,0,-2,0,5; -1,1,-3,-1,6; 0,0,2,-1,-5; -3,2,1,-6,-5]

def V : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,2,2,4,0; 4,4,3,3,3; 5,7,0,0,5; 0,-1,0,-1,0; 2,3,0,0,2]

def H : Matrix (Fin 3) (Fin 5) ℤ :=
  !![2,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0]

theorem inverse : U * V = 1 ∧ V * U = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

theorem hermite :
    A * U = H ∧ IsUnit U.det ∧ (H.map (Int.castRingHom ℚ)).IsColumnHermiteNormalForm := by
  refine ⟨?_, (Matrix.isUnit_det_iff_exists_int_inverse U).mpr ⟨V, inverse⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, U, H, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [Matrix.isColumnHermiteNormalForm_iff_exists_block]
    refine ⟨2, rfl, !![2,0,0; 0,1,0; 0,0,1], ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> cases j with
      | inl j => fin_cases j <;> rfl
      | inr j => fin_cases j <;> rfl
    · intro i j h
      change i < j at h
      fin_cases i <;> fin_cases j <;> norm_num at *
    · intro i
      fin_cases i <;> norm_num
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num at *

/-- Exercise 1.24 has the first two equations interchanged with respect to
A. The transformed coordinates are (1,3,2,s,t), with no divisibility
conditions on the last two entries. -/
def solution (s t : ℤ) : Fin 5 → ℤ :=
  ![1+6*s-2*t, -4+5*t, -4-s+6*t, 4-s-5*t, 5-6*s-5*t]

theorem solution_eq (s t : ℤ) : solution s t = U *ᵥ ![1,3,2,s,t] := by
  funext i
  fin_cases i <;> simp [solution, U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem exercise_1_24 (x : Fin 5 → ℤ) :
    x ∈ diophantineFeasibilitySolutionSet ↔ ∃ s t : ℤ, x = solution s t := by
  rw [mem_diophantineFeasibilitySolutionSet_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨-x 1 - x 3, 2*x 0 + 3*x 1 + 2*x 4, ?_⟩
    funext i
    fin_cases i <;> simp [solution] <;> linarith
  · rintro ⟨s, t, rfl⟩
    simp [solution]
    refine ⟨?_, ?_, ?_⟩ <;> ring

end Exercise1_23
