/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_6
import ReasLib.Optimization.LeastSquares.LocalEstimates

open scoped Matrix.Norms.Elementwise

-- The residual Jacobian, normal matrix, and correction matrix use the Chapter 7
-- least-squares differential data.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Exercise_7_3.lean
(7.2.7) Neighborhood Lipschitz control of the residual Jacobian gives a fixed-basepoint
max-entry estimate for its Gauss–Newton Gram matrix. -/
#check (_root_.LeastSquares.localDifferenceEstimateAt_normalMatrix :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar),
    LocalDifferenceEstimateAt (gaussNewtonNormalMatrix r) xStar)

/- (7.2.8) Neighborhood Lipschitz control of the residual-weighted correction matrix gives a
fixed-basepoint max-entry estimate for the same field. -/
#check (_root_.LeastSquares.localDifferenceEstimateAt_correctionMatrix :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : NeighborhoodLipschitzEstimateAt (leastSquaresCorrectionMatrix r) xStar),
    LocalDifferenceEstimateAt (leastSquaresCorrectionMatrix r) xStar)

/- (7.2.9) A fixed-basepoint max-entry estimate for the Gauss–Newton normal matrix and its positive
definiteness on a ball give a fixed-basepoint estimate for the nonsingular inverse. -/
#check (_root_.LeastSquares.localDifferenceEstimateAt_inv_normalMatrix :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n))
    (hRegular : LocalDifferenceEstimateAt (gaussNewtonNormalMatrix r) xStar)
    (hPosDef :
      ∃ δ : {δ : ℝ // 0 < δ},
        ∀ x : EuclideanSpace ℝ (Fin n),
          x ∈ Metric.ball xStar δ.1 →
            (gaussNewtonNormalMatrix r x).PosDef),
    LocalDifferenceEstimateAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussNewtonNormalMatrix r x)⁻¹) xStar)
