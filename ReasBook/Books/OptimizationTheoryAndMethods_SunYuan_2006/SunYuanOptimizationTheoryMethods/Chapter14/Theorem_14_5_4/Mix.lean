/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_4.Support

noncomputable section

open Filter Topology Chapter14

namespace TwoToleranceBundleMethod

variable {n : ℕ} {method : TwoToleranceBundleMethod n} {k : ℕ}

/-- The printed initialization forces the budget in (14.5.9) to be at least one. -/
lemma one_le_budget
    (method : TwoToleranceBundleMethod n) :
    1 ≤ method.budget := by
  -- At stage `1`, the unique Step-2 weight is `1`, so the raw budget inequality is exactly
  -- `1 ≤ ε̄`.
  have hfeasible := method.bundleWeightFeasibleAt (show 1 ≤ 1 by simp)
  rw [bundleWeightFeasible_iff] at hfeasible
  rcases hfeasible with ⟨hsum, _, hbudget⟩
  have hweight_one : method.bundleWeight 1 (0 : Fin 1) = 1 := by
    simpa using hsum
  have hbudget_one :
      method.bundleWeight 1 (0 : Fin 1) * method.linearizationError 1 (0 : Fin 1) ≤
        method.budget := by
    simpa using hbudget
  rw [hweight_one, method.linearizationError_one] at hbudget_one
  simpa using hbudget_one


def serious (method : TwoToleranceBundleMethod n) (k : ℕ) :=
  SatisfiesSufficientDescentStep method.objective (method.iterate k) (method.trialPoint k)
    (method.direction k) (method.trialStepSize k) method.m2

/-- Retain a fraction of each old weight and put the rest on the newest cut. -/
def mix (method : TwoToleranceBundleMethod n) (k : ℕ) (t : ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases t (fun i => (1 - t) * method.bundleWeight k i)

def carriedError (method : TwoToleranceBundleMethod n) (k : ℕ) : ℝ :=
  ∑ i : Fin k, method.bundleWeight k i * method.linearizationError (k + 1) (Fin.castSucc i)

lemma mixed_norm (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : (1 - t) * method.carriedError k +
      t * method.linearizationError (k + 1) (Fin.last k) ≤ method.budget) :
    ‖method.direction (k + 1)‖ ≤
      ‖(1 - t) • (-method.direction k) + t • method.subgradient (k + 1)‖ := by
  obtain ⟨hs, hp, -⟩ := method.bundleWeightFeasibleAt hk
  have hm : BundleWeightFeasible method.linearizationError method.budget (k + 1)
      (method.mix k t) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp [mix, ← Finset.mul_sum, hs]
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [mix] using mul_nonneg (sub_nonneg.mpr ht') (hp j)
      · simpa [mix] using ht
    · rw [Fin.sum_univ_castSucc]
      simpa [mix, carriedError, mul_assoc, Finset.mul_sum] using hc
  have he : bundleLinearCombination method.subgradient (method.mix k t) =
      (1 - t) • (-method.direction k) + t • method.subgradient (k + 1) := by
    rw [method.direction_eq_bundleDirectionAt hk, bundleDirectionFromWeights, neg_neg,
      bundleLinearCombination, Fin.sum_univ_castSucc, bundleLinearCombination, Finset.smul_sum]
    simp [mix, mul_smul]
  rw [← he, method.direction_eq_bundleDirectionAt (by omega), bundleDirectionFromWeights, norm_neg]
  exact method.bundleLinearCombination_norm_leAt (by omega) hm

lemma carried_null (hk : 1 ≤ k) (hn : ¬method.stopsAt k) (hs : ¬method.serious k) :
    method.carriedError k ≤ method.budget := by
  unfold carriedError
  simp_rw [method.linearizationError_succ_of_null_old k hk (lt_of_not_ge hn) hs]
  exact (method.bundleWeightFeasibleAt hk).2.2

/-- The old aggregate's error increases by at most α times the squared norm
of the direction when a serious step is taken. -/
lemma carried_serious (hk : 1 ≤ k) (hn : ¬method.stopsAt k) (hs : method.serious k)
    (ha : 0 ≤ method.trialStepSize k) :
    method.carriedError k ≤ method.budget + method.trialStepSize k * ‖method.direction k‖ ^ 2 := by
  obtain ⟨hw, _, hb⟩ := method.bundleWeightFeasibleAt hk
  have hc : method.eta < ‖method.direction k‖ := lt_of_not_ge hn
  have he : (∑ i : Fin k, method.bundleWeight k i *
      inner ℝ (method.subgradient (i.val + 1)) (method.direction k)) =
      -‖method.direction k‖ ^ 2 := by
    have hg : bundleLinearCombination method.subgradient (method.bundleWeight k) =
        -method.direction k := by
      rw [method.direction_eq_bundleDirectionAt hk, bundleDirectionFromWeights, neg_neg]
    rw [← real_inner_self_eq_norm_sq, ← inner_neg_left, ← hg, bundleLinearCombination, sum_inner]
    simp only [real_inner_smul_left]
  have hd : method.objective (method.iterate (k + 1)) ≤ method.objective (method.iterate k) := by
    rw [method.iterate_succ_of_serious k hk hc hs]
    exact le_trans (show SatisfiesSufficientDescentStep _ _ _ _ _ _ from hs)
      (sub_le_self _ (mul_nonneg (mul_nonneg method.m2_pos.le ha) (sq_nonneg _)))
  unfold carriedError
  simp_rw [method.linearizationError_succ_of_serious_old k hk hc hs, mul_sub, mul_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  simp_rw [mul_left_comm (method.bundleWeight k _) (method.trialStepSize k)]
  rw [← Finset.mul_sum, he]
  linarith

end TwoToleranceBundleMethod
