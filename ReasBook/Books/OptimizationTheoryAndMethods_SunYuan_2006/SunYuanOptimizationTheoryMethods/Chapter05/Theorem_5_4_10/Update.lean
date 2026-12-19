/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Update
import Mathlib.Topology.Algebra.Module.Equiv
import ReasLib.Optimization.QuasiNewton.JacobianUpdate

noncomputable section

section InverseJacobianQuasiNewtonUpdate

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.inverseQuasiNewtonNextIterate

#check @_root_.inverseQuasiNewtonSigma

#check @_root_.inverseQuasiNewtonNextIterate_eq_quasiNewtonNextIterate_inverse

#check @_root_.SupportsLocalWellDefinedInverseJacobianIteration

#check @_root_.SatisfiesInverseAdditiveLocalUpdateBound

#check @_root_.SatisfiesInverseSigmaLocalUpdateBound

#check @_root_.jacobianDomOfInverse

#check @_root_.jacobianUpdateOfInverse

end InverseJacobianQuasiNewtonUpdate
