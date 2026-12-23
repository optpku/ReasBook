/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

/-- A source-faithful Chapter 6 strengthening of Assumption `(A₀)` for Theorem `6.1.9`: besides
the regularity and step-control package already carried by `TrustRegionAssumptionA0`, the
objective is bounded below on the initial lower level set. This keeps the textbook lower-bound
side condition inside the `(A₀)` owner rather than as an ad hoc theorem hypothesis. -/
class TrustRegionAssumptionA0SourceFaithful
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (subproblem : ℕ → TrustRegionSubproblem n) (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    Prop extends TrustRegionAssumptionA0 f x0 subproblem s where
  objectiveLowerBound : BddBelow (f '' lowerLevelSetOn Set.univ f x0)

end TrustRegionAlgorithm
