/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Semantic recall hits verified for this item:
-- `ConvexOn.continuousOn`, `ConvexOn.subset`.

section Theorem1312

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_12.lean
Chapter01 Theorem 1.3.12: if `S ⊆ D ⊆ ℝ^n`, `S` is open and convex, and `f` is convex on
`D`, then `f` is continuous on `S`. This is the canonical composite of mathlib's
`ConvexOn.subset` and `ConvexOn.continuousOn`, specialized here to `EuclideanSpace ℝ (Fin n)`. -/
#check (_root_.ConvexOn.continuousOn_of_open_convex_subset (E := EuclideanSpace ℝ (Fin n)) :
  ∀ {D S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    S ⊆ D → IsOpen S → Convex ℝ S → ConvexOn ℝ D f → ContinuousOn f S)

end Theorem1312
