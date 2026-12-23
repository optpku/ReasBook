/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import ReasLib.Optimization.QuasiNewton.JacobianUpdate

noncomputable section

section JacobianQuasiNewtonUpdate

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.JacobianUpdateFunction

#check @_root_.quasiNewtonNextIterate

#check @_root_.quasiNewtonSigma

#check @_root_.SupportsLocalWellDefinedJacobianIteration

#check @_root_.SatisfiesAdditiveLocalUpdateBound

#check @_root_.SatisfiesSigmaLocalUpdateBound

end JacobianQuasiNewtonUpdate
