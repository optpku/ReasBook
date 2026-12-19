/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Appendix Problem 2.5, Hock–Schittkowski 25

All ninety-nine residuals vanish exactly. The fractional powers have
positive bases throughout the specified box.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace Regression

def sample (i : Fin 99) := 0.01 * (i.val+1:ℝ)
def u (i : Fin 99) := 25 + (-50 * log (sample i)) ^ (2/3:ℝ)
def residual (i : Fin 99) (x : X 3) :=
  -sample i + exp (-(1/x 0) * (u i - x 1) ^ x 2)

theorem sample_mem (i : Fin 99) : 0 < sample i ∧ sample i ≤ 0.99 := by
  unfold sample
  have h : (i.val:ℝ) ≤ 98 := by exact_mod_cast (show i.val ≤ 98 by omega)
  constructor
  · positivity
  linarith

theorem log_bound (i : Fin 99) : 0.5 ≤ -50 * log (sample i) := by
  linarith only [(sample_mem i).2, log_le_sub_one_of_pos (sample_mem i).1]

theorem u_gt (i : Fin 99) : 25.6 < u i := by
  have hp := log_bound i
  have hn : 0 ≤ -50*log (sample i) := by linarith
  have he : ((-50 * log (sample i)) ^ (2/3:ℝ)) ^ 3 =
      (-50 * log (sample i)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hn]
    norm_num
  by_contra! h
  unfold u at h
  have hu : (-50 * log (sample i)) ^ (2/3:ℝ) ≤ 0.6 := by linarith
  have hw := pow_le_pow_left₀ (rpow_nonneg hn _) hu 3
  rw [he] at hw
  linarith only [hw,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) hp 2]

theorem residual_zero (i : Fin 99) :
    residual i !₂[50,25,1.5] = 0 := by
  have hn : 0 ≤ -50*log (sample i) := by linarith [log_bound i]
  change -sample i + exp (-(1/50) * (u i - 25) ^ (1.5:ℝ)) = 0
  rw [u, add_sub_cancel_left, ← rpow_mul hn, show (2/3:ℝ) * 1.5 = 1 by norm_num,
    Real.rpow_one, show (-(1/50:ℝ)) * (-50 * log (sample i)) = log (sample i) by ring,
    exp_log (sample_mem i).1, neg_add_cancel]

end Regression

def p25 : Problem 3 :=
  ⟨fun x => ∑ i : Fin 99, (Regression.residual i x)^2,
    {x | 0.1 ≤ x 0 ∧ x 0 ≤ 100 ∧ 0 ≤ x 1 ∧ x 1 ≤ 25.6 ∧ 0 ≤ x 2 ∧ x 2 ≤ 5},
    !₂[100,12.5,3], !₂[50,25,1.5]⟩

theorem p25_domain (x : X 3) (hx : x ∈ p25.feasible) (i : Fin 99) :
    0 < x 0 ∧ 0 < Regression.u i - x 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hx.1, sub_pos.mpr (hx.2.2.2.1.trans_lt (Regression.u_gt i))⟩

theorem p25_optimal : p25.Optimal 0 := by
  refine p25.optimal_of_lower (by norm_num [p25, Matrix.cons_val_two]) ?_ ?_
  · simp [p25, Regression.residual_zero]
  intro x _
  simp only [p25]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Regression

theorem tail_bound : exp (-9.75) ∈ Set.Icc 0.000058294663728 0.000058294663733 := by
  refine ExpBounds.bracket _ _ _ 0.858693054264576468 0.858693054264576482 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [ExpBounds.taylor]

theorem start_error (i : Fin 99) :
    residual i p25.start ^ 2 ∈ Set.Icc (sample i^2 - 0.00000002) (sample i^2) := by
  have hp := u_gt i
  let z : ℝ := -(1/100) * (u i - 12.5)^3
  have hz : z ≤ -9.75 + -9.75 := by
    have he : 12.5 ≤ u i - 12.5 := by linarith
    unfold z
    linarith only [pow_le_pow_left₀ (by norm_num) he 3]
  have hl := exp_le_exp.mpr hz
  rw [exp_add,← sq] at hl
  have ht : exp z ≤ 0.00000001 :=
    hl.trans ((pow_le_pow_left₀ (exp_pos _).le tail_bound.2 2).trans (by norm_num))
  have hs : 0.01 ≤ sample i := by
    unfold sample
    linarith only [Nat.cast_nonneg (α := ℝ) i.val]
  have he : residual i p25.start = -sample i + exp z := by
    change -sample i + exp (-(1/100) * (u i - 12.5)^(3:ℝ)) = _
    norm_num [z]
  rw [he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (sample_mem i).2 (exp_pos z).le,
      ht,sq_nonneg (exp z)]
  · linarith only [mul_le_mul_of_nonneg_right ht (exp_pos z).le,
      mul_le_mul_of_nonneg_right hs (exp_pos z).le,exp_pos z]

theorem sample_square_sum : (∑ i : Fin 99, sample i^2) = 32.835 := by
  have h (n : ℕ) : (∑ i : Fin n, (0.01*(i.val+1:ℝ))^2) =
      0.0001*(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)/6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,ih,Nat.cast_succ]
      ring
  unfold sample
  rw [h]
  norm_num

end Regression

theorem p25_start : p25.f p25.start ∈ Set.Icc 32.834998 32.835 := by
  change (∑ i, Regression.residual i p25.start ^ 2) ∈ _
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (Regression.start_error i).1
    rw [Finset.sum_sub_distrib,Regression.sample_square_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
    linarith only [h]
  · rw [← Regression.sample_square_sum]
    exact Finset.sum_le_sum fun i _ => (Regression.start_error i).2

end SunYuan.TestFunctions
