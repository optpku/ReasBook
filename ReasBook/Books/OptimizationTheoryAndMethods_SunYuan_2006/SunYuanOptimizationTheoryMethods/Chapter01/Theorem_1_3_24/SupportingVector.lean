/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_24

/-!
Reusable supporting-vector bridge for Chapter01 Theorem 1.3.24.
-/

section Theorem1324SupportingVector

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The source's oriented lower-half-space conclusion is the bridge/view form of
`existsSupportingHyperplaneAt_of_mem_frontier`: after choosing the sign of the supporting normal,
`closure S` lies in the anchored closed lower half-space through `xbar` in the same
finite-dimensional ambient setting as the source. -/
theorem existsNonzeroSupportingVectorOnClosure
    (S : Set E) (hS_convex : Convex ℝ S) (xbar : E) (hxbar : xbar ∈ frontier S) :
    ∃ p : E, p ≠ 0 ∧ closure S ⊆ closedLowerHalfSpace p ⟪p, xbar⟫ := by
  -- Reuse the already-proved frontier-to-closure supporting-vector bridge from the parent file.
  exact existsNonzeroSupportingVectorOnClosureAtFrontier S hS_convex xbar hxbar

end Theorem1324SupportingVector
