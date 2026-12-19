/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

section Theorem1318

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_18.lean
Chapter01 Theorem 1.3.18. If `f : EuclideanSpace ℝ (Fin n) → ℝ` is convex on `S ⊆ ℝ^n`,
then each lower level set `{x ∈ S | f x ≤ α}` is convex. The check specializes mathlib's
`ConvexOn.convex_le` to this real Euclidean setting.
-/
#check (ConvexOn.convex_le :
  ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    ConvexOn ℝ S f → ∀ α : ℝ, Convex ℝ {x ∈ S | f x ≤ α})

end Theorem1318
