/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_7_4
import Mathlib.Tactic.Recall

noncomputable section
open scoped Matrix.Norms.L2Operator
section
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-114-L66
recall _root_.compositeNonsmoothTrustRegionPredictedReductionLowerBound (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk : Point) (Bk : MatrixN) (Δk : ℝ)
    (hdk : IsCompositeNonsmoothTrustRegionSolution
      l2Norm
      problem
      xk
      Bk
      Δk
      dk) :
    (trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel
          problem
          xk
          Bk)
        dk ≥
      if ‖Bk‖ = 0 then
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk
      else
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk *
            min (1 : ℝ)
              (compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk /
                (‖Bk‖ * Δk ^ 2)))

end
end
