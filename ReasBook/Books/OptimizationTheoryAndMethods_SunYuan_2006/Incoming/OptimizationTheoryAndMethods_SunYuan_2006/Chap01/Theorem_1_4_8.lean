/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.PiL2

section Chapter01Theorem148

variable {n : ℕ}

-- Semantic recall hits verified for this item: `IsMinOn.of_isLocalMinOn_of_convexOn` is the
-- canonical owner for the convex case, while `StrictConvexOn.eq_of_isMinOn` is the canonical
-- uniqueness lemma for the strict-convex companion.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_4_8.lean
Chapter01 Theorem 1.4.8 (1): let `S ⊆ ℝⁿ` be a nonempty convex set, let `f : ℝⁿ → ℝ`, and
let `xStar ∈ S` be a local minimizer of `f` on `S`. If `f` is convex on `S`, then `xStar` is a
global minimizer of `f` on `S`. This is the direct Euclidean-space specialization of the canonical
mathlib owner theorem `IsMinOn.of_isLocalMinOn_of_convexOn`; the source hypothesis `S.Nonempty`
is redundant once `xStar ∈ S`.
-/
#check (_root_.IsMinOn.of_isLocalMinOn_of_convexOn :
  ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)},
    xStar ∈ S → IsLocalMinOn f S xStar → ConvexOn ℝ S f → IsMinOn f S xStar)

/- Chapter01 Theorem 1.4.8 (2): under the same source hypotheses, if `f` is strictly convex on
`S`, then `xStar` is the unique global minimizer on `S`, equivalently `f xStar < f x` for every
`x ∈ S` with `x ≠ xStar`. The source assumptions `S.Nonempty` and `Convex ℝ S` are absorbed by
`hxStar : xStar ∈ S` and `hf : StrictConvexOn ℝ S f`. -/
#check (_root_.StrictConvexOn.lt_of_isLocalMinOn :
  ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)},
    xStar ∈ S → StrictConvexOn ℝ S f → IsLocalMinOn f S xStar →
      x ∈ S → x ≠ xStar → f xStar < f x)

end Chapter01Theorem148
