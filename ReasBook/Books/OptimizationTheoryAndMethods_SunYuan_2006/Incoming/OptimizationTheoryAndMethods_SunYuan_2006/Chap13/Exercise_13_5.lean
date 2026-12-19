/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.PosSemidef.ConvexCombination

section

variable {ι : Type*} [Fintype ι]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Exercise_13_5.lean
The textbook presents two finite real symmetric matrix quadratic forms with
respective nonnegativity sets covering the entire vector space. The cover gives
pointwise disjunctive nonnegativity, so closedness of the sets is unnecessary.
-/
#check (_root_.Matrix.exists_posSemidef_convexCombination_of_nonneg_on_cover :
  ∀ (C D : Matrix ι ι ℝ), C.IsSymm → D.IsSymm →
    ∀ (A B : Set (ι → ℝ)), A ∪ B = Set.univ →
      (∀ x ∈ A, 0 ≤ dotProduct x (C.mulVec x)) →
      (∀ x ∈ B, 0 ≤ dotProduct x (D.mulVec x)) →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (t • C + (1 - t) • D).PosSemidef)

end
