/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_10
import Mathlib.Tactic.Recall

noncomputable section
open Filter Matrix
open scoped Matrix.Norms.Frobenius Matrix.Norms.L2Operator
open scoped LeastSquares
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- S-057-L121
#check @_root_.trustRegionLevenbergMarquardt_gaussNewtonGradient_tendsto_zero
example (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (M1 M2 : ℝ)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hHessianBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖hessianMatrixAt (nonlinearLeastSquaresObjective r) x‖ ≤ M1)
    (hGramBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖gaussNewtonNormalMatrix r x‖ ≤ M2) :
    Tendsto (fun k : ℕ ↦ g[r](run k)) atTop (nhds 0) := by
  apply _root_.trustRegionLevenbergMarquardt_gaussNewtonGradient_tendsto_zero <;> assumption

-- S-057-L144
#check @_root_.trustRegionLevenbergMarquardt_objectiveGradient_tendsto_zero
example (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (M1 M2 : ℝ)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hHessianBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖hessianMatrixAt (nonlinearLeastSquaresObjective r) x‖ ≤ M1)
    (hGramBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖gaussNewtonNormalMatrix r x‖ ≤ M2) :
    Tendsto
      (fun k : ℕ ↦ gradient (nonlinearLeastSquaresObjective r) (run k))
      atTop
      (nhds 0) := by
  apply _root_.trustRegionLevenbergMarquardt_objectiveGradient_tendsto_zero <;> assumption

end
end
