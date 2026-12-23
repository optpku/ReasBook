/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Constraints.FeasibleSet

-- Semantic recall hits verified for this item: `Convex.inter`, `Convex.linear_preimage`,
-- `convex_singleton`, `EuclideanQuadrant.convex`, and `Matrix.toEuclideanLin`.
-- The coordinatewise nonnegativity constraint is the standard Euclidean quadrant set in mathlib.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_13.lean
Chapter 1, Exercise 1.13: The feasible set of a matrix equality with coordinatewise
nonnegativity constraints is convex. -/
#check (_root_.Matrix.convex_eq_and_nonneg :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)),
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) |
      Matrix.toEuclideanLin A x = b ∧ ∀ i : Fin n, 0 ≤ x i})
