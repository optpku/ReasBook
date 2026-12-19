/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_4
import ReasLib.Optimization.InexactNewton.Superlinear

open Filter
section InexactNewtonMethod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- S-013-L48
#check @_root_.IsInexactNewtonSequence.residual_isLittleO_iff_superlinear
example (F : E → E) (xStar : E) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (_hη_lt_one : η < 1)
    (x s r : ℕ → E) (ηSeq : ℕ → ℝ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (_hη_bound : HasInexactNewtonForcingBound ηSeq η)
    (hx : Tendsto x atTop (nhds xStar)) :
    ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖) ↔
      HasSuperlinearConvergenceTo x xStar := by
  exact h_inexact.residual_isLittleO_iff_superlinear h_regular hx

end InexactNewtonMethod
