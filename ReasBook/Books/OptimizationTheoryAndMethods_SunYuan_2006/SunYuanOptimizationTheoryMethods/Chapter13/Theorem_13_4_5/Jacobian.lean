/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1

noncomputable section

section

variable {ambientDim constraintDim tangentDim : ℕ}

namespace AdaptivePenaltyNullSpaceMethod

/-- The continuous linear map represented by the recorded Jacobian matrix at `x`. -/
def constraintJacobianLinearization
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    EuclideanSpace ℝ (Fin ambientDim) →L[ℝ] EuclideanSpace ℝ (Fin constraintDim) :=
  (Matrix.toEuclideanLin (method.constraintJacobianAt x).transpose).toContinuousLinearMap

/-- Unfolding `method.constraintJacobianLinearization x` gives the recorded Jacobian
linearization as a continuous linear map. -/
theorem constraintJacobianLinearization_eq
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (x : EuclideanSpace ℝ (Fin ambientDim)) :
    method.constraintJacobianLinearization x =
      (Matrix.toEuclideanLin (method.constraintJacobianAt x).transpose).toContinuousLinearMap :=
  rfl

end AdaptivePenaltyNullSpaceMethod

end
