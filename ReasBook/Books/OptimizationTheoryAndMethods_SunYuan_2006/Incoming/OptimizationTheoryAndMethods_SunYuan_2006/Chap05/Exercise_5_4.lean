/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_9
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import ReasLib.Optimization.QuasiNewton.StrongConvexCurvature

open scoped Gradient

universe u

-- Domain sampling:
-- * primary domain: strong convexity and gradient secant curvature
-- * sampled canonical declarations:
--   `StrongConvexOn`,
--   `StrongConvexOn.gradientStrongMonotone_univ`,
--   `satisfiesCurvatureCondition`,
--   `secantCurvature_pos_of_step_nonzero_of_lowerLevelHessianLowerBound`
-- * source-facing layer here: `secantCurvature_pos_of_strongConvex`
-- * core/canonical owner: `StrongConvexOn Set.univ m f`
-- * bridge/view layer here: the Euclidean `dotProduct` reformulation of the Chapter 5 curvature
--   owner `satisfiesCurvatureCondition`
-- * primitive data: the strong convexity modulus `m`, the gradient data for `f`, a base point
--   `xk`, and a nonzero step `sk`
-- * derived API here: the Euclidean pointwise secant-curvature positivity statement in `ℝ^n`

#check (@_root_.QuasiNewton.curvature_of_strongConvex :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (m : ℝ) (xk sk : Point),
    0 < m → StrongConvexOn Set.univ m f → (∀ x : Point, HasGradientAt f (∇ f x) x) →
    sk ≠ 0 → satisfiesCurvatureCondition sk (∇ f (xk + sk) - ∇ f xk))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Exercise_5_4.lean
Chapter05 Exercise 5.4: if `f` is strongly convex and
`yk = ∇ f (xk + sk) - ∇ f xk`, then `y_kᵀ s_k > 0`, written in the Euclidean model as
`0 < dotProduct (∇ f (xk + sk) - ∇ f xk) sk` for every nonzero step `sk`. This is the
Euclidean bridge from the Chapter 5 curvature owner to the textbook scalar pairing. -/
#check (@_root_.QuasiNewton.dotProduct_pos_of_strongConvex :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ) (xk sk : EuclideanSpace ℝ (Fin n)),
    0 < m → StrongConvexOn Set.univ m f →
    (∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt f (∇ f x) x) →
    sk ≠ 0 → 0 < dotProduct (∇ f (xk + sk) - ∇ f xk) sk)
