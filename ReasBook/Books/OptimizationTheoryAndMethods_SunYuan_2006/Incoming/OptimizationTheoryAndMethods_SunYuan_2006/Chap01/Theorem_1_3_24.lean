/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_3_23
import ReasLib.Analysis.InnerProductSpace.SupportingHyperplane

open Set
open scoped RealInnerProductSpace

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_24.lean
Chapter01 Theorem 1.3.24. A convex set admits a supporting hyperplane at each
frontier point. The textbook states the result in ℝ^n. The finite-dimensional
real inner-product formulation is invariant under linear isometry. Frontier
membership implies nonemptiness because the frontier is contained in the closure.
-/
#check (@_root_.InnerProductSpace.exists_supportingHyperplaneAt :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (S : Set E), Convex ℝ S → ∀ xbar : E, xbar ∈ frontier S →
        ∃ p : E, InnerProductSpace.IsSupportingHyperplaneAt S xbar p)

/- The oriented form chooses a nonzero normal with the closure on the closed
lower side. Both `mem_closedLowerHalfSpace_iff` and `mem_halfSpace_iff` express
membership at offset α by the inequality ⟪p, x⟫ ≤ α. When the interior is
nonempty, Hahn–Banach separation and continuity give the bound on the closure.
When the interior is empty, the closure is contained in the proper affine span,
and the bound holds with equality throughout the closure. -/
#check (@_root_.InnerProductSpace.exists_supporting_normal_on_closure :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (S : Set E), Convex ℝ S → ∀ xbar : E, xbar ∈ frontier S →
        ∃ p : E, p ≠ 0 ∧ closure S ⊆ halfSpace p ⟪p, xbar⟫)

#check (@_root_.AffineSubspace.exists_nonzero_normal_of_ne_top :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (A : AffineSubspace ℝ E) (xbar : E), xbar ∈ A → A ≠ ⊤ →
        ∃ p : E, p ≠ 0 ∧ ∀ x ∈ A, ⟪p, x - xbar⟫ = (0 : ℝ))
