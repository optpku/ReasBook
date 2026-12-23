/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped LeastSquares Matrix.Norms.L2Operator
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- S-054-L67
recall _root_.trustRegionLevenbergMarquardt_qQuadraticConvergence_of_tendsto (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hAcceptedStepsSolveSubproblems : run.AcceptedStepsSolveSubproblems)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hHessianRegular : NeighborhoodLipschitzEstimateAt (fun y : Point ↦ G[r](y)) xStar)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0) :
    HasQuadraticConvergenceTo run xStar

end
end

#check @trustRegionLevenbergMarquardt_quadratic_of_zero_residual
#check @TrustRegionLevenbergMarquardtAlgorithm.stationary_of_tendsto
#check @TrustRegionLevenbergMarquardtAlgorithm.superlinear_iff_stepResidual
#check @TrustRegionLevenbergMarquardtAlgorithm.quadratic_iff_stepResidual
#check @TrustRegionLevenbergMarquardtAlgorithm.superlinear_of_exact
#check @TrustRegionLevenbergMarquardtAlgorithm.quadratic_of_exact
#check @GaussNewton.quadratic_iff_of_gradient_remainder
#check @GaussNewton.quadratic_iff_of_zero
#check @InexactLM.counterexample
#check @CauchyLM.counterexample
#check @HolderLM.counterexample
#check @HolderLM.not_linear_at_limit
