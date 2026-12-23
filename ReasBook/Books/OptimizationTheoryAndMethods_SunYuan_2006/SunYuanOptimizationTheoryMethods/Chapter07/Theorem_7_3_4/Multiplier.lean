/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import ReasLib.Optimization.LeastSquares.TrustRegion

open Matrix

section

variable {m n : ℕ}

#check @_root_.IsLevenbergMarquardtTrustRegionMultiplier

#check @_root_.isLevenbergMarquardtTrustRegionMultiplier_iff

end
