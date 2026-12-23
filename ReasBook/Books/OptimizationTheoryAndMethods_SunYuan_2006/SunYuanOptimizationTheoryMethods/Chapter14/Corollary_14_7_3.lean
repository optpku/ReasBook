/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_7_5

open Filter
open scoped Matrix.Norms.L2Operator

/-- Corollary 14.7.3. The Hessian sequence is arbitrary subject to a uniform
bound. It need not be given by (14.7.7). The growth condition in Theorem
14.7.5 holds with zero coefficient on the accumulated radii. -/
theorem GeneralizedCompositeNonsmoothTrustRegionMethod.stationaryAccumulationPoint_of_bounded
    {n m : ℕ} (method : GeneralizedCompositeNonsmoothTrustRegionMethod n m l2Norm)
    (h_hessian : ∃ M : ℝ, ∀ k, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ M)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Chapter14.Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (method.iterate ∘ φ) atTop (nhds xStar) ∧
        IsClarkeStationaryPoint method.problem xStar := by
  obtain ⟨M, hM⟩ := h_hessian
  refine method.exists_stationaryAccumulationPoint ?_ h_nostop h_bounded
  refine ⟨M, 0, (norm_nonneg _).trans (hM 1 le_rfl), le_rfl, ?_⟩
  intro k hk
  simpa using hM k hk
