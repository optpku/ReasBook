/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import ReasLib.Analysis.Calculus.RightDirectionalDerivative
noncomputable section

section Chapter14OneSidedDirectionalDeriv

universe u v

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

#check @_root_.HasOneSidedDirectionalDerivAt

#check @_root_.oneSidedDirectionalDeriv

#check @_root_.HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq

end Chapter14OneSidedDirectionalDeriv
