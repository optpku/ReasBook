/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_3_1
import ReasLib.LinearAlgebra.ThirdOrderTensor
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

namespace ThirdOrderTensor

#check @_root_.ThirdOrderTensor.Flattened

#check @_root_.ThirdOrderTensor.flatten

#check @_root_.ThirdOrderTensor.fullFrobeniusNorm

recall _root_.ThirdOrderTensor.fullFrobeniusNorm_eq_flatten_norm (T : ThirdOrderTensor n) :
    T.fullFrobeniusNorm = ‖flatten T‖

end ThirdOrderTensor

end
