/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_6
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_6.Contraction

noncomputable section
open Filter
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- S-006-L93
#check @_root_.steepestDescent_eventuallyLinear
example (f : E → ℝ)
    (x : ℕ → E)
    (α : ℕ → ℝ)
    (xStar : E)
    (ε m M : ℝ)
    (hε : 0 < ε)
    (hm : 0 < m)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hLower : HasHessianLowerBoundOn (Metric.ball xStar ε) f m)
    (_hUpper : HasHessianUpperBoundOn (Metric.ball xStar ε) f M)
    (hSeq : IsSteepestDescentSequence f x α)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    HasEventuallyLinearConvergenceTo x xStar := by
  exact steepestDescent_eventuallyLinear f x α xStar hε hm hC2 hLower hSeq hTendsto

end
end
