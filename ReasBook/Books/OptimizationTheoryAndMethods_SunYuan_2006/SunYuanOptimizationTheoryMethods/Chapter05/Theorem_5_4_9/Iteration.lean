/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Convergence
import ReasLib.Optimization.QuasiNewton.Iteration

noncomputable section

section JacobianQuasiNewtonIterationOwner

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.JacobianQuasiNewtonIteration

#check @_root_.JacobianQuasiNewtonSmallStartConvergence

#check @_root_.JacobianQuasiNewtonSmallStartConvergence.nonempty_iteration

#check @_root_.JacobianQuasiNewtonSmallStartConvergence.to_exists_and_forall

end JacobianQuasiNewtonIterationOwner
