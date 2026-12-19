/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7.Stage

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

/-- A source-faithful Step-6 strengthening of Assumption `(A₀)` for Chapter06 Lemma `6.1.7`:
besides the regularity and Step-3 package already carried by `TrustRegionAssumptionA0`, every
active very successful iteration has a nondecreasing trust-region radius. This keeps the
textbook `Δ_{k + 1} ≥ Δ_k` rule at the owner/assumption level instead of adding an ad hoc
boundary hypothesis to the source-facing theorem. -/
class TrustRegionAssumptionA0Step6SourceFaithful
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f) : Prop
    extends TrustRegionAssumptionA0 f A.x0 A.subproblem A.s where
  delta_nondecreasing_of_activeAt_verySuccessful :
    ∀ k : ℕ,
      A.activeAt k →
      A.verySuccessfulAt k →
      A.Δ k ≤ A.Δ (k + 1)

/-- On a genuine textbook stage, the Step-6 source-faithful companion assumption turns very
successful iterations into nondecreasing trust-region radii. -/
theorem delta_nondecreasing_of_textbookStageAt_verySuccessful
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    {k : ℕ} (hk : A.textbookStageAt k) (hvs : A.verySuccessfulAt k) :
    A.Δ k ≤ A.Δ (k + 1) := by
  -- A textbook stage is active at its own index, so the packaged Step-6 rule applies directly.
  let hA : TrustRegionAssumptionA0Step6SourceFaithful A := inferInstance
  exact hA.delta_nondecreasing_of_activeAt_verySuccessful k
    (A.activeAt_of_textbookStageAt hk) hvs

end TrustRegionAlgorithm
