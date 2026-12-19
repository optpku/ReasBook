/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_6_3
import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Chap14.Lemma_14_1_6
import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Chap14.Lemma_14_6_1

namespace SunYuan

alias convexOn_univ_locallyLipschitzAt := convexOn_univ_locallyLipschitzAt_fin

variable {m : ℕ}

local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)

theorem convex_subdifferential (g : ValuePoint → ℝ) (y : ValuePoint) :
    Convex ℝ (SunYuan.subdifferential g y) :=
  convex_strongDualSubdifferential (fun x ↦ (g x : EReal)) y

theorem isClosed_subdifferential (g : ValuePoint → ℝ) (y : ValuePoint) :
    IsClosed (SunYuan.subdifferential g y) :=
  _root_.isClosed_subdifferential (fun x ↦ (g x : EReal)) y

end SunYuan
