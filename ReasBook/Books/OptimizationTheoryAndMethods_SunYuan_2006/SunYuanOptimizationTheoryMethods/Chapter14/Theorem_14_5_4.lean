/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_4.Termination

noncomputable section

open Filter Topology Chapter14

namespace TwoToleranceBundleMethod

variable {n : ℕ} {method : TwoToleranceBundleMethod n} {k : ℕ}

/-- Actual weighted error of the stored supporting planes. It can be
strictly less than the recorded error because a fresh serious cut carries
the extra unit of slack in Algorithm 14.5.3. -/
def actualGap (method : TwoToleranceBundleMethod n) (k : ℕ) :=
  ∑ i : Fin k, method.bundleWeight k i * method.bundleCutGapAt k i

lemma actualGap_le_budget (hk : 1 ≤ k)
    (he : ∀ j, 1 ≤ j → j < k → ¬method.stopsAt j) :
    method.actualGap k ≤ method.budget := by
  obtain ⟨_, hpos, hb⟩ := method.bundleWeightFeasibleAt hk
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (method.bundleCutGapAt_le_linearizationError_before_stop hk he i) (hpos i)).trans hb

/-- The quantitative conclusion valid at every stage up to the first stop. -/
theorem gap_estimate (hk : 1 ≤ k) (he : ∀ j, 1 ≤ j → j < k → ¬method.stopsAt j)
    (z : Point n) :
    method.objective (method.iterate k) ≤ method.objective z + method.actualGap k +
      ‖method.direction k‖ * ‖method.iterate k - z‖ := by
  obtain ⟨hs, hp, -⟩ := method.bundleWeightFeasibleAt hk
  rw [method.direction_eq_bundleDirectionAt hk, bundleDirectionFromWeights, norm_neg]
  exact BundleDirections.gap_le (g := fun i : Fin k => method.subgradient (i.val + 1))
    hp hs (method.bundleCut_support_before_stop hk he) z

/-- If the aggregate vanishes then no radius estimate is needed. The affine
support itself proves a global lower bound. -/
theorem isEpsilonOptimalAt_of_zero (hk : 1 ≤ k)
    (he : ∀ j, 1 ≤ j → j < k → ¬method.stopsAt j)
    (hz : method.direction k = 0) (hb : method.actualGap k ≤ method.epsilon) :
    method.isEpsilonOptimalAt k := by
  rw [isEpsilonOptimalAt, optimalValue_eq_sInf_range, ← sub_le_iff_le_add]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  have h := gap_estimate hk he z
  rw [hz, norm_zero, zero_mul, add_zero] at h
  linarith

theorem SearchControl.level (hs : method.SearchControl) (hk : 1 ≤ k)
    (he : ∀ j, 1 ≤ j → j < k → ¬method.stopsAt j) :
    method.objective (method.iterate k) ≤ method.objective method.initialPoint := by
  induction k, hk using Nat.le_induction with
  | base => rw [method.iterate_one]
  | succ j hj ih =>
    have hd := hs.travel hj (he _ hj (Nat.lt_succ_self j))
    have hpos := mul_pos method.m2_pos method.eta_pos
    exact (sub_nonneg.mp ((mul_nonneg hpos.le dist_nonneg).trans hd)).trans
      (ih fun i hi hij => he i hi (by omega))

/-- The first stop, including the actual residual estimate at that iterate. -/
theorem first_stop_estimate (method : TwoToleranceBundleMethod n) (C : ℝ) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U)
    (hs : method.SearchControl) (hb : 1 < method.budget) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k ∧
      (∀ j, 1 ≤ j → j < k → ¬method.stopsAt j) ∧
      ∀ z, method.objective (method.iterate k) ≤
        method.objective z + method.actualGap k + ‖method.direction k‖ * ‖method.iterate k - z‖ := by
  classical
  have hex := method.bundleExistsStoppingStage_of_hasOpenSublevelTerminationHypotheses C h_term hs hb
  have hk := Nat.find_spec hex
  have he : ∀ j, 1 ≤ j → j < Nat.find hex → ¬method.stopsAt j :=
    fun j hj hj' h => Nat.find_min hex hj' ⟨hj, h⟩
  exact ⟨_, hk.1, hk.2, he, gap_estimate hk.1 he⟩

/-- Theorem 14.5.4, accuracy assertion. If R bounds the distance from the
initial sublevel set to a minimizer, choosing ε̄ + η R ≤ ε suffices.
This gives a condition on tolerances rather than assuming the conclusion
at a stopping point. -/
theorem exists_epsilonOptimal_stage (C : ℝ) (method : TwoToleranceBundleMethod n) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U)
    (hs : method.SearchControl) (hb : 1 < method.budget)
    {z : Point n} (hz : IsMinOn method.objective Set.univ z)
    {R : ℝ} (hR : ∀ x, method.objective x ≤ method.objective method.initialPoint → ‖x - z‖ ≤ R)
    (hparam : method.budget + method.eta * R ≤ method.epsilon) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k ∧ method.isEpsilonOptimalAt k := by
  obtain ⟨k, hk, hstop, he, hgap⟩ := method.first_stop_estimate C h_term hs hb
  refine ⟨k, hk, hstop, ?_⟩
  have hl : method.objective z ≤ f⋆[method.objective] := by
    rw [optimalValue_eq_sInf_range]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact (isMinOn_iff.mp hz) y (Set.mem_univ _)
  have hd := mul_le_mul ((method.stopsAt_iff k).mp hstop) (hR _ (hs.level hk he))
    (norm_nonneg _) method.eta_pos.le
  rw [isEpsilonOptimalAt]
  linarith [hgap z, actualGap_le_budget hk he]

/-- Expanded form of the sufficient hypotheses used above. -/
theorem exists_epsilonOptimal_stage_of_terminationHypotheses
    (C : ℝ) (method : TwoToleranceBundleMethod n)
    (h_convex : ConvexOn ℝ Set.univ method.objective) {U : Set (Point n)}
    (hU_open : IsOpen U)
    (h_initialSublevel_subset :
      method.objective ⁻¹' Set.Iic (method.objective method.initialPoint) ⊆ U)
    (h_subgradient_bound :
      ∀ ⦃x g : Point n⦄, x ∈ U → IsSubgradientAt method.objective x g → ‖g‖ ≤ C)
    (hs : method.SearchControl) (hb : 1 < method.budget)
    {z : Point n} (hz : IsMinOn method.objective Set.univ z)
    {R : ℝ} (hR : ∀ x, method.objective x ≤ method.objective method.initialPoint → ‖x - z‖ ≤ R)
    (hparam : method.budget + method.eta * R ≤ method.epsilon) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k ∧ method.isEpsilonOptimalAt k := by
  have hl : BddBelow (Set.range (method.objective ∘ method.shiftedIterate)) := by
    refine ⟨method.objective z, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (isMinOn_iff.mp hz) _ (Set.mem_univ _)
  exact exists_epsilonOptimal_stage C method
    ⟨h_convex, hU_open, h_initialSublevel_subset, h_subgradient_bound, hl⟩ hs hb hz hR hparam

end TwoToleranceBundleMethod
