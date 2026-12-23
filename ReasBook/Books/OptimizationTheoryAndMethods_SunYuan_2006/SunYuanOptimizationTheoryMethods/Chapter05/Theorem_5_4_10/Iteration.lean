/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Iteration
import ReasLib.Optimization.QuasiNewton.Iteration

noncomputable section

section InverseJacobianQuasiNewtonIterationOwner

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.InverseJacobianQuasiNewtonIteration

namespace JacobianQuasiNewtonIteration

#check @_root_.JacobianQuasiNewtonIteration.inverse_inDom

#check @_root_.JacobianQuasiNewtonIteration.inverse_step_eq

#check @_root_.JacobianQuasiNewtonIteration.inverse_update_mem

#check @_root_.JacobianQuasiNewtonIteration.inverse_stepSpec

#check @_root_.JacobianQuasiNewtonIteration.toInverseIteration

end JacobianQuasiNewtonIteration

namespace InverseJacobianQuasiNewtonIteration

#check @_root_.InverseJacobianQuasiNewtonIteration.toJacobian

#check @_root_.InverseJacobianQuasiNewtonIteration.stepSpec

end InverseJacobianQuasiNewtonIteration

end InverseJacobianQuasiNewtonIterationOwner
