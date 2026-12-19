/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_4
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_7
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.Frobenius
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-048-L55
recall _root_.lbfgs_tendsto_globalMinimizer_of_strongConvex (f : Point → ℝ)
    (A : ExactLBFGSMethod f) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    ∃ xStar : Point,
      Tendsto A atTop (nhds xStar) ∧
        IsMinOn f Set.univ xStar ∧
        ∀ y : Point, IsMinOn f Set.univ y → y = xStar

end
end

-- The positive tolerance version stops with distance at most ε/m.
#check @LBFGSMethod.finite_stop_of_strongConvex
