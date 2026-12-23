/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Set
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Semantic recall hits verified for this item: `Convex`, `convex_iff_add_mem`, and
-- `Convex.lineMap_mem`.

section Definition131

variable {n : ℕ}

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_1.lean
Chapter01 Definition 1.3.1: for `S : Set (EuclideanSpace ℝ (Fin n))`, the
statement that `S` is convex is formalized by `Convex ℝ S`.
-/
#check (_root_.Convex ℝ : Set (EuclideanSpace ℝ (Fin n)) → Prop)

/- Weighted-combination characterization of convexity on `ℝ^n`. -/
#check (_root_.convex_iff_smul_add_sub_mem (E := EuclideanSpace ℝ (Fin n)) :
  ∀ S : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ S ↔
      ∀ ⦃x₁ x₂ : EuclideanSpace ℝ (Fin n)⦄, x₁ ∈ S → x₂ ∈ S →
        ∀ ⦃α : ℝ⦄, α ∈ Set.Icc (0 : ℝ) 1 → α • x₁ + (1 - α) • x₂ ∈ S)

end Definition131
