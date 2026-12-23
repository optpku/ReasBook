/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped Pointwise

-- Semantic recall hits verified for this item: `Convex.inter`, `Convex.add`, and `Convex.sub`.

section Theorem134

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_4.lean
Chapter01 Theorem 1.3.4: if `S₁, S₂ ⊆ ℝ^n` are convex, then their intersection, pointwise sum,
and pointwise difference are convex. The Mathlib lemmas `Convex.inter`, `Convex.add`, and
`Convex.sub` are specialized here to `EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.Convex.inter : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))},
  Convex ℝ S₁ → Convex ℝ S₂ → Convex ℝ (S₁ ∩ S₂))

#check (_root_.Convex.add : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))},
  Convex ℝ S₁ → Convex ℝ S₂ → Convex ℝ (S₁ + S₂))

#check (_root_.Convex.sub : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))},
  Convex ℝ S₁ → Convex ℝ S₂ → Convex ℝ (S₁ - S₂))

end Theorem134
