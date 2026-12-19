/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_10

/-! # Realizing an interior, first-try Levenberg–Marquardt trajectory -/

noncomputable section

open Filter Topology

namespace InexactLM

variable {n m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

def make (r : E → F) (x d : ℕ → E) (β : ℝ) (hb : β ∈ Set.Ioc (0:ℝ) 1)
    (ha : ∀ k, (leastSquaresTrustRegionSubproblem
      (residualJacobianMatrix r (x k)) (r (x k)) 2 (by norm_num)).isApproximateSolution β (d k))
    (hr : ∀ k, (1:ℝ)/4 ≤ (leastSquaresTrustRegionSubproblem
      (residualJacobianMatrix r (x k)) (r (x k)) 2 (by norm_num)).reductionRatio
        (x k) (nonlinearLeastSquaresObjective r) (d k))
    (hi : ∀ k, ‖d k‖ < 2) (hu : ∀ k, x (k+1) = x k + d k) :
    TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r) where
  ε := 0
  η1 := 1/4
  η2 := 3/4
  γ1 := 1/2
  γ2 := 2
  β₂ := β
  x0 := x 0
  ΔBar := 4
  Δ0 := 2
  x := x
  Δ := fun _ => 2
  acceptIndex := fun _ => 0
  trialRadius := fun _ _ => 2
  step := fun k _ => d k
  epsilon_nonneg := le_rfl
  eta1_pos := by norm_num
  eta1_le_eta2 := by norm_num
  eta2_lt_one := by norm_num
  gamma1_mem := by norm_num
  gamma2_gt_one := by norm_num
  beta2_mem := hb
  deltaBar_pos := by norm_num
  delta0_mem := by norm_num
  x_zero := rfl
  delta_zero := rfl
  delta_mem _ := by norm_num
  trialRadius_initial _ _ := rfl
  attempt_radius_mem _ _ _ _ := by norm_num
  attempt_isApproximateSolution k _ _ _ := ha k
  rejected_ratio_lt_eta1 _ _ _ h := (Nat.not_lt_zero _ h).elim
  rejected_radius_update _ _ _ h := (Nat.not_lt_zero _ h).elim
  accepted_ratio_ge_eta1 k _ := hr k
  iterate_update k _ := hu k
  radius_update k _ := (if_neg (fun h => (hi k).ne h.2)).symm


theorem not_quadratic {E' : Type*} [NormedAddCommGroup E']
    {x : ℕ → E'} {q : ℝ} (hq : 0 < q) (hp : ∀ k, 0 < ‖x k‖)
    (hr : ∀ k, ‖x (k+1)‖ = q * ‖x k‖) : ¬HasQuadraticConvergenceTo x 0 := by
  intro h
  obtain ⟨C, _, hC⟩ := h.isBigO.exists_pos
  have ht : Tendsto (fun k => C*‖x k‖) atTop (𝓝 0) := by
    simpa using h.tendsto.norm.const_mul C
  obtain ⟨k,hk,hl⟩ := (hC.bound.and (ht.eventually (gt_mem_nhds hq))).exists
  simp only [sub_zero, Real.norm_eq_abs, abs_norm, abs_pow, hr k] at hk
  rw [abs_of_pos (mul_pos hq (hp k)), sq, ← mul_assoc] at hk
  exact (not_lt_of_ge (le_of_mul_le_mul_right hk (hp k))) hl

end InexactLM
