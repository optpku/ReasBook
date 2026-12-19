/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

/-- On the totalized `TrustRegionAlgorithm` owner, `A.textbookStageAt k` says that `k` is a
genuine textbook stage: every earlier index up to `k` is still active, so the run has not
already terminated before the source iteration with gradient norm `‖g_k‖`. -/
def textbookStageAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f) (k : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ k → A.activeAt j

/-- A genuine textbook stage is active at its own index. -/
theorem activeAt_of_textbookStageAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    {k : ℕ} (hk : A.textbookStageAt k) :
    A.activeAt k := by
  exact hk k le_rfl

end TrustRegionAlgorithm
