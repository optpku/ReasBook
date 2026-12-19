/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.Neighborhood

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A source-faithful Chapter 6 companion of Assumption `(A₀)` for Lemma `6.1.7`: besides the
base trust-region package, `f` is `C^1` on an open neighborhood containing the closure of the
initial lower level set. This closure-level regularity is the source-faithful hidden side
condition needed to choose a single small-radius threshold from the model-agreement estimate
`(6.1.23)`. -/
class TrustRegionAssumptionA0ClosureTrialNeighborhood
    (f : Point n → ℝ) (x0 : Point n) (subproblem : ℕ → TrustRegionSubproblem n)
    (s : ℕ → Point n) : Prop extends TrustRegionAssumptionA0 f x0 subproblem s where
  exists_closureTrialNeighborhood :
    ∃ trialNeighborhood : Set (Point n),
      IsOpen trialNeighborhood ∧
        closure (lowerLevelSetOn Set.univ f x0) ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood

/-- The closure-neighborhood companion of `(A₀)` restricts to the older trial-neighborhood
package because `lowerLevelSetOn Set.univ f x0 ⊆ closure (...)`. -/
instance toTrustRegionAssumptionA0TrialNeighborhood_ofClosureTrialNeighborhood
    {f : Point n → ℝ} {x0 : Point n} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point n} [h : TrustRegionAssumptionA0ClosureTrialNeighborhood f x0 subproblem s] :
    TrustRegionAssumptionA0TrialNeighborhood f x0 subproblem s :=
  { toTrustRegionAssumptionA0 := h.toTrustRegionAssumptionA0
    exists_trialNeighborhood := by
      rcases h.exists_closureTrialNeighborhood with
        ⟨trialNeighborhood, hOpen, hClosureSubset, hC1⟩
      refine ⟨trialNeighborhood, hOpen, ?_, hC1⟩
      intro x hx
      exact hClosureSubset (subset_closure hx) }

end TrustRegionAlgorithm
