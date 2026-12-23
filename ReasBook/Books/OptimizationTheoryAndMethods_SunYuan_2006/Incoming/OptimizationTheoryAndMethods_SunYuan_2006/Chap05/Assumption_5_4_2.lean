/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import Mathlib.Tactic.Recall

noncomputable section
open scoped Matrix.Norms.L2Operator
section Chapter05Assumption542
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
namespace HasQuasiNewtonStrongLocalMinimizerAssumptions

-- S-028-L176, S-028-L180, S-028-L183. The Lipschitz bound in the
-- assumptions is only available on the specified ball. The derivative of
-- the gradient is required to obey a linear estimate throughout the new domain.
#check @HasQuasiNewtonStrongLocalMinimizerAssumptions.toHasScaledQuasiNewtonLocalAssumptions
noncomputable example {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    HasScaledQuasiNewtonLocalAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
  h.toHasScaledQuasiNewtonLocalAssumptions



-- S-028-L194
recall _root_.HasQuasiNewtonStrongLocalMinimizerAssumptions.hasLocalLipschitzHessianMatrixAt {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    HasLocalLipschitzHessianMatrixAt f (quasiNewtonHessianMatrix f) h.xStar

end HasQuasiNewtonStrongLocalMinimizerAssumptions
end Chapter05Assumption542
end
