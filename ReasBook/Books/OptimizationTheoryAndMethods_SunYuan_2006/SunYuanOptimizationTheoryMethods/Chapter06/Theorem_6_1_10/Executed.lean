/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.AllSteps

/-! Statements for Algorithm 6.1.1 that do not prescribe any continuation after stopping. -/

noncomputable section

open Filter

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace TrustRegionAlgorithm

/-- Lemma 6.1.7. The positive lower bound on the gradient is independent of
the algorithm's stopping tolerance. The second conclusion uses the radius
convention in the paragraph immediately following Algorithm 6.1.1. -/
theorem existsVerySuccessfulThreshold_with_radius
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, A.textbookStageAt k → ε ≤ A.gradientNormAt k → A.Δ k < δ →
      A.verySuccessfulAt k ∧ A.Δ k ≤ A.Δ (k + 1) := by
  obtain ⟨δ, hδ, h⟩ := A.existsVerySuccessfulThreshold_of_gradientLowerBound hε
  refine ⟨δ, hδ, fun k hk hg hΔ => ?_⟩
  have hs := (h k hk hg hΔ).1
  exact ⟨hs, A.delta_nondecreasing_of_textbookStageAt_verySuccessful hk hs⟩

/-- Theorem 6.1.10 for a run which performs every iteration. The same
data with tolerance zero satisfy all rules since the original stopping test
never fires. This also covers positive requested tolerances. -/
theorem tendsto_gradient_zero_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [hg : TrustRegionAssumptionA0GradientConvergence f A.x0 A.subproblem A.s]
    [hr : TrustRegionAssumptionA0Step6SourceFaithful A]
    (ha : ∀ k, A.activeAt k) :
    Tendsto A.g atTop (nhds (0 : Point)) := by
  let B : TrustRegionAlgorithm n f := { A with
    ε := 0
    epsilon_nonneg := le_rfl
    step_isApproximateSolution := fun k _ => A.step_isApproximateSolution k (ha k)
    ratio_eq := fun k _ => A.ratio_eq k (ha k)
    iterate_update := fun k _ => A.iterate_update k (ha k)
    radius_update := fun k _ => A.radius_update k (ha k) }
  have hst (k) (hk : B.terminatedAt k) : B.g (k + 1) = B.g k := by
    exact False.elim ((not_le.mpr (A.epsilon_nonneg.trans_lt (ha k))) hk)
  let E := B.toExactFaithfulRun rfl hst
  letI : TrustRegionAssumptionA0GradientConvergence f E.x0 E.subproblem E.s := hg
  letI : TrustRegionAssumptionA0Step6SourceFaithful E.toTrustRegionAlgorithm :=
    ⟨fun k _ hv =>
      hr.delta_nondecreasing_of_activeAt_verySuccessful k (ha k) hv⟩
  exact tendsto_gradient_zero E

/-- Theorem 6.1.9 for infinitely many genuinely executed successful steps.
In particular no assumptions on fictitious post-termination data or on an
independent lower bound for the objective are required. -/
theorem liminf_gradientNorm_zero_of_infinite_executed_successes
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0GradientConvergence f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    (hs : Set.Infinite {k | A.textbookStageAt k ∧ A.successfulAt k}) :
    liminf A.gradientNormAt atTop = 0 := by
  have ha (k : ℕ) : A.activeAt k := by
    obtain ⟨j, hj, hjk⟩ := hs.exists_gt k
    exact hj.1 k hjk.le
  have hlim : Tendsto A.gradientNormAt atTop (nhds 0) := by
    simpa using! (A.tendsto_gradient_zero_of_allActive ha).norm
  exact hlim.liminf_eq

/-- At positive tolerance Algorithm 6.1.1 must reach a stopping test.
The witness is the first such index and hence lies on the executed run. -/
theorem exists_first_termination_of_positive_tolerance
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0GradientConvergence f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    (hε : 0 < A.ε) :
    ∃ k, A.terminatedAt k ∧ ∀ i < k, A.activeAt i := by
  classical
  have hex : ∃ k, A.terminatedAt k := by
    by_contra h
    have ha (k) : A.activeAt k := lt_of_not_ge (fun hk => h ⟨k, hk⟩)
    have hlim : Tendsto A.gradientNormAt atTop (nhds 0) := by
      simpa using! (A.tendsto_gradient_zero_of_allActive ha).norm
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact (ha k).not_ge (le_of_lt hk)
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun _ hi => lt_of_not_ge (Nat.find_min hex hi)⟩

end TrustRegionAlgorithm
