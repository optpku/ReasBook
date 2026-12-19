/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib

@[expose] public section

namespace Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Compat.lean: coordinate expansion with rows in the outer sum. -/
/-- Coordinate expansion of a row-vector/matrix/vector product. -/
theorem dot_mulVec_eq_sum_sum_row {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (v : m → R) (A : Matrix m n R) (w : n → R) :
    dotProduct v (A.mulVec w) = ∑ i, ∑ j, v i * A i j * w j := by
  rw [dot_mulVec_eq_sum_sum]
  exact Finset.sum_comm

end Matrix
