/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact minima for Appendix Problems 2.1, 2.2, 2.6 and 2.8

The certificates for 2.6 and 2.8 decompose the entire objective gap into
nonnegative linear combinations of constraint slacks and squares.
-/

noncomputable section

namespace SunYuan.TestFunctions

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def distance (x : X 2) : ℝ := (x 0 - 2)^2 + (x 1 - 1)^2

def p21 : Problem 2 :=
  ⟨distance, {x | 0 ≤ -0.25*x 0^2 - x 1^2 + 1 ∧ x 0 - 2*x 1 + 1 = 0},
    !₂[2,2], !₂[(Real.sqrt 7-1)/2, (Real.sqrt 7+1)/4]⟩

theorem p21_start : p21.f p21.start = 1 := by norm_num [p21,distance]

theorem p21_optimal : p21.Optimal (9 - 2.875 * Real.sqrt 7) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hh : Real.sqrt 7 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine p21.optimal_of_lower ?_ ?_ ?_
  · norm_num [p21]
    constructor <;> linarith
  · norm_num [p21,distance]
    linarith
  rintro x ⟨hx,he⟩
  have hy : x 1 = (x 0 + 1)/2 := by linarith
  rw [hy] at hx
  have he' : 2*x 0 + 1 ≤ Real.sqrt 7 := by
    by_contra! hv
    have hn := pow_lt_pow_left₀ hv (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    linarith
  change _ ≤ distance x
  unfold distance
  rw [hy]
  have hp := mul_nonneg (sub_nonneg.mpr he')
    (show 0 ≤ 23 - 5 * Real.sqrt 7 by linarith)
  linarith only [h,hp,sq_nonneg (2*x 0 + 1 - Real.sqrt 7)]

def p22 : Problem 2 :=
  ⟨distance, {x | 0 ≤ -x 0 - x 1 + 2 ∧ 0 ≤ -(x 0)^2 + x 1},
    !₂[2,2], !₂[1,1]⟩

theorem p22_start : p22.f p22.start = 1 := p21_start

theorem p22_optimal : p22.Optimal 1 := by
  refine p22.optimal_of_lower (by norm_num [p22]) (by norm_num [p22,distance]) ?_
  rintro x ⟨h₁,h₂⟩
  change _ ≤ distance x
  unfold distance
  have hx : x 0 ≤ 1 := by linarith [sq_nonneg (x 0 - 1)]
  linarith [sq_nonneg (x 0 - 1),sq_nonneg (x 1 - 1)]

def p26 : Problem 3 :=
  ⟨fun x => 9 - 8*x 0 - 6*x 1 - 4*x 2 + 2*x 0^2 + 2*x 1^2 + x 2^2 +
    2*x 0*x 1 + 2*x 0*x 2,
    {x | 0 ≤ 3 - x 0 - x 1 - 2*x 2 ∧ ∀ i, 0 ≤ x i},
    fill 3 0.5, !₂[4/3, 7/9, 4/9]⟩

theorem p26_start : p26.f p26.start = 2.25 := by norm_num [p26]

theorem p26_gap (x : X 3) :
    p26.f x - 1/9 = 2/9 * (3-x 0-x 1-2*x 2) +
      (x 0-4/3 + (x 1-7/9))^2 + (x 0-4/3 + (x 2-4/9))^2 + (x 1-7/9)^2 := by
  simp only [p26]
  ring

theorem p26_optimal : p26.Optimal (1/9) := by
  refine p26.optimal_of_lower ?_ (by norm_num [p26]) ?_
  · norm_num [p26]
    intro i
    fin_cases i <;> norm_num
  rintro x ⟨hx,-⟩
  rw [← sub_nonneg, p26_gap]
  positivity

def p28 : Problem 4 :=
  ⟨fun x => x 0^2 + x 1^2 + 2*x 2^2 + x 3^2 -5*x 0 -5*x 1 -21*x 2 +7*x 3,
    {x | 0 ≤ 8-x 0^2-x 1^2-x 2^2-x 3^2-x 0+x 1-x 2+x 3 ∧
         0 ≤ 10-x 0^2-2*x 1^2-x 2^2-2*x 3^2+x 0+x 3 ∧
         0 ≤ 5-2*x 0^2-x 1^2-x 2^2-2*x 0+x 1+x 3},
    0, !₂[0,1,2,-1]⟩

theorem p28_start : p28.f p28.start = 0 := by norm_num [p28]

theorem p28_gap (x : X 4) :
    p28.f x - (-44) = (8-x 0^2-x 1^2-x 2^2-x 3^2-x 0+x 1-x 2+x 3) +
      2*(5-2*x 0^2-x 1^2-x 2^2-2*x 0+x 1+x 3) +
      6*x 0^2 + 4*(x 1-1)^2 + 5*(x 2-2)^2 + 2*(x 3+1)^2 := by
  simp only [p28]
  ring

theorem p28_optimal : p28.Optimal (-44) := by
  refine p28.optimal_of_lower (by norm_num [p28]) (by norm_num [p28]) ?_
  rintro x ⟨ha,-,hc⟩
  rw [← sub_nonneg, p28_gap]
  positivity

end SunYuan.TestFunctions
