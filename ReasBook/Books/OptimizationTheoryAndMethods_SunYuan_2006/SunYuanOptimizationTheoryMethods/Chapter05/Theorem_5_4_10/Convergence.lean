/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Iteration
import ReasLib.Optimization.QuasiNewton.Iteration

noncomputable section

section InverseJacobianQuasiNewtonConvergence

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.InverseJacobianQuasiNewtonSmallStartConvergence

namespace InverseJacobianQuasiNewtonSmallStartConvergence

#check @_root_.InverseJacobianQuasiNewtonSmallStartConvergence.toJacobian

#check @_root_.InverseJacobianQuasiNewtonSmallStartConvergence.nonempty_iteration

#check @_root_.InverseJacobianQuasiNewtonSmallStartConvergence.to_exists_and_forall

end InverseJacobianQuasiNewtonSmallStartConvergence

end InverseJacobianQuasiNewtonConvergence
