/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_4.Mix
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_2.TerminationHypotheses
import ReasLib.Optimization.Bundle.DirectionDecrease
import ReasLib.Optimization.Bundle.Iterates
import ReasLib.Optimization.Bundle.ApproximateSupport
import Mathlib.Analysis.Convex.Continuous

noncomputable section

open Filter Topology Chapter14

namespace TwoToleranceBundleMethod

variable {n : ℕ} {method : TwoToleranceBundleMethod n} {k : ℕ}

/-- Search assumptions used for finite termination. The serious steps satisfy
the curvature test from the preceding algorithm. On null steps the new cut
fits the model budget. This last condition follows from (14.5.11) whenever
the two tolerances are equal or ε ≤ ε̄. -/
structure SearchControl (method : TwoToleranceBundleMethod n) : Prop where
  nonneg : ∀ k, 1 ≤ k → ¬method.stopsAt k → 0 ≤ method.trialStepSize k
  curvature : ∀ k, 1 ≤ k → ¬method.stopsAt k → method.serious k →
    SatisfiesConjugateSubgradientAcceptanceTest
      (method.subgradient (k + 1)) (method.direction k) method.m1
  nullBudget : ∀ k, 1 ≤ k → ¬method.stopsAt k → ¬method.serious k →
    SatisfiesBundleNullStepCondition method.objective (method.iterate k) (method.trialPoint k)
      (method.subgradient (k + 1)) (method.direction k) (method.trialStepSize k) method.budget

theorem searchControl_of_le_budget (he : method.epsilon ≤ method.budget)
    (ha : ∀ k, 1 ≤ k → ¬method.stopsAt k → 0 ≤ method.trialStepSize k)
    (hc : ∀ k, 1 ≤ k → ¬method.stopsAt k → method.serious k →
      SatisfiesConjugateSubgradientAcceptanceTest
        (method.subgradient (k + 1)) (method.direction k) method.m1) :
    method.SearchControl where
  nonneg := ha
  curvature := hc
  nullBudget _ hk hn hs :=
    le_trans (sub_le_sub_left he _) (method.nullStepSpecAt hk (lt_of_not_ge hn) hs)

theorem SearchControl.all_curvature (h : method.SearchControl) (hk : 1 ≤ k)
    (hn : ¬method.stopsAt k) : -(method.m1 * ‖method.direction k‖ ^ 2) ≤
      inner ℝ (method.subgradient (k + 1)) (method.direction k) := by
  by_cases hs : method.serious k
  · exact h.curvature _ hk hn hs
  have hc : method.eta < ‖method.direction k‖ := lt_of_not_ge hn
  have hg := (isSubgradientAt_iff _ _ _).mp (method.trialSubgradient_memAt hk hc) (method.iterate k)
  have he : method.iterate k - method.trialPoint k =
      -(method.trialStepSize k • method.direction k) := by
    rw [method.trialPoint_eq_add_smul_direction hk hc]; abel
  rw [he, inner_neg_right, real_inner_smul_right] at hg
  unfold serious SatisfiesSufficientDescentStep at hs
  have ha := h.nonneg k hk hn
  by_contra! ht
  linarith [mul_le_mul_of_nonneg_left ht.le ha,
    mul_le_mul_of_nonneg_right method.m2_lt_m1.le (mul_nonneg ha (sq_nonneg ‖method.direction k‖))]

theorem SearchControl.new_error (h : method.SearchControl) (hk : 1 ≤ k)
    (hn : ¬method.stopsAt k) :
    method.linearizationError (k + 1) (Fin.last k) ≤ method.budget := by
  by_cases hs : method.serious k
  · rw [method.linearizationError_succ_of_serious_new _ hk (lt_of_not_ge hn) hs]
    exact method.one_le_budget
  rw [method.linearizationError_succ_of_null_new _ hk (lt_of_not_ge hn) hs]
  have ht := h.nullBudget k hk hn hs
  unfold SatisfiesBundleNullStepCondition at ht
  linarith

theorem SearchControl.travel (h : method.SearchControl) (hk : 1 ≤ k) (hn : ¬method.stopsAt k) :
    method.m2 * method.eta * dist (method.iterate (k + 1)) (method.iterate k) ≤
      method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  have hc : method.eta < ‖method.direction k‖ := lt_of_not_ge hn
  by_cases hs : method.serious k
  · have ha := h.nonneg k hk hn
    have he := method.trialPoint_eq_add_smul_direction hk hc
    have hd : method.trialPoint k - method.iterate k =
        method.trialStepSize k • method.direction k := by rw [he, add_sub_cancel_left]
    rw [method.iterate_succ_of_serious k hk hc hs, dist_eq_norm, hd, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha]
    unfold serious SatisfiesSufficientDescentStep at hs
    linarith [mul_le_mul_of_nonneg_left hc.le
      (mul_nonneg (mul_nonneg method.m2_pos.le ha) (norm_nonneg (method.direction k)))]
  rw [method.iterate_succ_of_null k hk hc hs, dist_self, mul_zero, sub_self]

/-- On an infinite run, the old aggregate can eventually be mixed with a
fixed fraction of the newest cut. The unit error on a new serious cut
explains the strict buffer above one in the budget hypothesis. -/
theorem SearchControl.eventually_mix (h : method.SearchControl)
    (hn : ∀ k, 1 ≤ k → ¬method.stopsAt k) (hb : 1 < method.budget)
    {p : ℝ} (hv : Tendsto (method.objective ∘ method.iterate) atTop (𝓝 p))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ j in atTop, ‖method.direction (j + 1)‖ ≤
      ‖(1 - t) • (-method.direction j) + t • method.subgradient (j + 1)‖ := by
  let δ := t * (method.budget - 1)
  have hδ : 0 < δ := mul_pos ht (sub_pos.mpr hb)
  have hd := hv.sub (hv.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  filter_upwards [eventually_ge_atTop 1, hd.eventually (gt_mem_nhds (mul_pos method.m2_pos hδ))]
    with j hj hsmall
  change method.objective (method.iterate j) - method.objective (method.iterate (j + 1)) <
    method.m2 * δ at hsmall
  apply mixed_norm hj ht.le ht'.le
  have hc : method.eta < ‖method.direction j‖ := lt_of_not_ge (hn j hj)
  by_cases hs : method.serious j
  · have he : method.trialStepSize j * ‖method.direction j‖ ^ 2 ≤ δ := by
      rw [method.iterate_succ_of_serious _ hj hc hs] at hsmall
      unfold serious SatisfiesSufficientDescentStep at hs
      exact (mul_le_mul_iff_right₀ method.m2_pos).mp (by linarith)
    have he' := (carried_serious hj (hn j hj) hs (h.nonneg _ hj (hn j hj))).trans
      (add_le_add le_rfl he)
    rw [method.linearizationError_succ_of_serious_new _ hj hc hs]
    have hle := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ht'.le)
    have htδ := mul_pos ht hδ
    unfold δ at *
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (carried_null hj (hn j hj) hs) (sub_nonneg.mpr ht'.le)
    have h2 := mul_le_mul_of_nonneg_left (h.new_error hj (hn j hj)) ht.le
    linarith

/-- Theorem 14.5.4, finite stopping. No bound on the gradients at the
rejected trial points is assumed. Convexity and the bounded-error affine
supports supply such a bound along any hypothetical infinite run. -/
theorem bundleExistsStoppingStage_of_hasOpenSublevelTerminationHypotheses
    (method : TwoToleranceBundleMethod n) (C : ℝ) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U)
    (h : method.SearchControl) (hb : 1 < method.budget) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k := by
  by_contra! hn
  obtain ⟨hx, p, hv⟩ := BundleDirections.cauchy_of_descent (x := method.iterate)
    (v := method.objective ∘ method.iterate) (mul_pos method.m2_pos method.eta_pos)
    h_term.2.2.2.2 (fun k hk => h.travel hk (hn k hk))
  have hcont : Continuous method.objective :=
    continuousOn_univ.mp (h_term.1.continuousOn isOpen_univ)
  obtain ⟨B, hB⟩ := BundleDirections.bounded_supports hcont hx.isBounded_range method.budget
  have hbound (j : ℕ) (hj : 1 ≤ j) : ‖method.subgradient (j + 1)‖ ≤ B := by
    apply hB (method.iterate (j + 1)) (Set.mem_range_self _) _
    intro z
    have hs := method.linearizationError_support_before_stop
      (k := j + 1) (by omega) (fun i hi _ => hn i hi) (Fin.last j) z
    simp only [Fin.val_last] at hs
    exact le_trans (add_le_add (sub_le_sub_left (h.new_error hj (hn j hj)) _) le_rfl) hs
  obtain ⟨t, D, ht, ht1, hD, hu⟩ := BundleDirections.exists_uniform_decrease
    (E := Point n) method.eta_pos method.m1_lt_half.le B
  have hd : ∀ᶠ j in atTop, ‖method.direction (j + 1)‖ ^ 2 + D ≤ ‖method.direction j‖ ^ 2 := by
    filter_upwards [h.eventually_mix hn hb hv ht ht1, eventually_ge_atTop 1] with j hj hj'
    exact hu _ _ _ (lt_of_not_ge (hn j hj')).le (hbound j hj')
      (h.all_curvature hj' (hn j hj')) hj
  exact BundleDirections.no_frequent_drop (v := fun j => ‖method.direction j‖ ^ 2)
    hD (fun j => sq_nonneg _) (hd.mono fun j hj => (le_add_of_nonneg_right hD.le).trans hj)
    hd.frequently

end TwoToleranceBundleMethod
