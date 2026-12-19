/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.PiL2

section Chapter08Theorem8217

variable {n : ℕ}

/- Chapter08 Theorem 8.2.17 (1): each local minimizer of a convex programming problem is a
global minimizer on the feasible set. -/
#check
  (_root_.IsMinOn.of_isLocalMinOn_of_convexOn (E := EuclideanSpace ℝ (Fin n)) (β := ℝ) :
    ∀ {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
      {xStar : EuclideanSpace ℝ (Fin n)},
      xStar ∈ S → IsLocalMinOn f S xStar → ConvexOn ℝ S f → IsMinOn f S xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Theorem_8_2_17.lean
Chapter08 Theorem 8.2.17 (2): for a convex programming problem, the set of feasible global
minimizers is convex. -/
#check
  (@_root_.ConvexOn.convex_constrained_problem_solutions ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance :
    ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ConvexOn ℝ S f → Convex ℝ {x : EuclideanSpace ℝ (Fin n) | x ∈ S ∧ IsMinOn f S x})

end Chapter08Theorem8217
