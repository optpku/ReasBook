/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1

namespace EuclideanSpace

variable {m : ℕ}

noncomputable abbrev sunYuanL1Norm (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  EuclideanSpace.l1Norm c

theorem sunYuanL1Norm_eq_sum_abs (c : EuclideanSpace ℝ (Fin m)) :
    c.sunYuanL1Norm = ∑ i, |c i| :=
  l1Norm_eq_sum_abs c

end EuclideanSpace
