/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_7_7
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-049-L46
recall _root_.lbfgs_atLeastRLinear_of_tendsto_uniqueGlobalMinimizer_of_strongConvex (f : Point → ℝ) (A : LBFGSMethod n f) (m : ℝ) (xStar : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (hMin : IsMinOn f Set.univ xStar)
    (hTendsto : Tendsto A atTop (nhds xStar)) :
    rAtLeastLinearConvergenceTo A xStar

end
end

-- No convergence assumption or positive stopping threshold is needed here.
#check @ExactLBFGSMethod.convergence_of_strongConvex
#check @ExactLBFGSMethod.suboptimalityContraction
