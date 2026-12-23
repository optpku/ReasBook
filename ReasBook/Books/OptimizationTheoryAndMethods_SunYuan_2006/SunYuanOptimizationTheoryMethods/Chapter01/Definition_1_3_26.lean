/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_3_23
import ReasLib.Analysis.InnerProductSpace.HyperplaneSeparation
import Mathlib.Tactic.Recall

-- Semantic recall hits verified for this item: mathlib has separation theorems such as
-- `separate_convex_open_set` and `geometric_hahn_banach_open_open`, but no canonical owner for
-- the source's normalLevelSet-separation vocabulary. This file reuses the chapter owners
-- `normalLevelSet`, `closedUpperHalfSpace`, `closedLowerHalfSpace`, `openUpperHalfSpace`, and
-- `openLowerHalfSpace` from `Definition_1_3_23`, whose primitive data is just a normal vector
-- and a level in a real inner-product space.

open Set
open scoped RealInnerProductSpace

section Chapter01Definition1326

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check @_root_.separates

#check @_root_.properlySeparates

#check @_root_.strictlySeparates

#check @_root_.stronglySeparates

#check @_root_.separates_iff

recall _root_.properlySeparates_iff {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    properlySeparates S₁ S₂ p α ↔
      separates S₁ S₂ p α ∧ ∃ x ∈ S₁ ∪ S₂, x ∉ normalLevelSet p α

/-- The source's “some point lies off the normalLevelSet” clause is equivalent to saying that
`S₁ ∪ S₂` is not contained in `normalLevelSet p α`. -/
theorem properlySeparates_iff_not_subset_hyperplane
    {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    properlySeparates S₁ S₂ p α ↔
      separates S₁ S₂ p α ∧ ¬ (S₁ ∪ S₂ ⊆ normalLevelSet p α) :=
  by
    rw [show normalLevelSet p α = innerProductLevelSet p α from
      Set.ext (fun _ ↦ mem_innerProductLevelSet_iff_inner_left.symm)]
    exact properlySeparates_iff_not_subset

#check @_root_.strictlySeparates_iff

#check @_root_.stronglySeparates_iff

end Chapter01Definition1326
