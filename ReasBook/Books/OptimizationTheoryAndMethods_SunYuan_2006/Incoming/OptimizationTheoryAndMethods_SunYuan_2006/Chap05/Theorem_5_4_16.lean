/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16.HalfStep
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
open scoped Topology
section Chapter05Theorem5416
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
open SunYuanBFGS

-- S-038-L57
recall _root_.bfgs_hasSuperlinearConvergenceTo_of_tendsto_minimizer_and_summable_dist (D : Set Point)
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : GeneralQuasiNewtonMethod f)
    (hBFGS : A.IsFullStepBFGSOn D)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (h_summable : Summable (fun k ↦ ‖A k - h.xStar‖)) :
    HasSuperlinearConvergenceTo A h.xStar

end Chapter05Theorem5416
end

#check @bfgs_hasQSuperlinearConvergenceTo_of_tendsto_minimizer_and_summable_dist
#check @bfgs_hasSuperlinearConvergenceTo_of_tendsto_minimizer_and_squareSummable_dist

-- Without a step rule, even the quadratic with identity Hessian fails.
#check @SunYuan.HalfStep.bfgs_counterexample
