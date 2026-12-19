/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LBFGS

/-! # Sun–Yuan, Algorithm 5.7.1. Two-loop recursion
The correction pairs are stored in chronological order and applied in reverse
order in the first loop.
-/

#check @LBFGS.rho
#check @LBFGS.CorrectionPair
#check @LBFGS.backwardLoop
#check @LBFGS.forwardLoop
#check @LBFGS.twoLoop
#check @LBFGS.twoLoop_singleton
#check @LBFGS.rho_eq_dotProduct
