/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_5
import Mathlib.Tactic.Recall

noncomputable section
open Matrix
section
variable {m n : ℕ}
local notation "StepVector" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- S-055-L46
recall _root_.dampedLeastSquaresStep_isMoreDampedLeastSquaresStep (J : JacobianMatrix) (r : ResidualVector) (μ : ℝ) (hμ : 0 < μ) :
    IsMoreDampedLeastSquaresStep J r (1 : Fin n → ℝ) μ
      (-((Jᵀ * J + μ • (1 : MatrixN))⁻¹).toEuclideanLin
        (trustRegionLevenbergMarquardtGradient J r))

end
end
