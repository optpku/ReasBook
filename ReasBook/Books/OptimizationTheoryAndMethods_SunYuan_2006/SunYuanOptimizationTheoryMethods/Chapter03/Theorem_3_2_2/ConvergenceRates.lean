/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.Basic
import ReasLib.Analysis.Convergence.QRate

open Filter

section Convergence

variable {E : Type*} [NormedAddCommGroup E]

#check @_root_.HasLinearConvergenceTo

#check @_root_.HasEventuallyLinearConvergenceTo

#check @_root_.HasSuperlinearConvergenceTo

#check @_root_.HasQuadraticConvergenceTo

end Convergence
