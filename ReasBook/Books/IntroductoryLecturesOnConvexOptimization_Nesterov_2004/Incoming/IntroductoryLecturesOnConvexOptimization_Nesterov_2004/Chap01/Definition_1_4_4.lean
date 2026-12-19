/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

variable {n : ℕ}

/-
Definition 1.4.4 lies in the finite-dimensional Euclidean inner-product-space domain.

For vectors in `EuclideanSpace ℝ (Fin n)`, the canonical `InnerProductSpace` and `Norm`
structures supply the real inner product `inner ℝ` and inherited norm `‖·‖` on `ℝⁿ`.
Mathlib's `EuclideanSpace.inner_eq_star_dotProduct` gives the coordinate inner product
with the factors in reverse order after specializing to ℝ, and `EuclideanSpace.norm_eq`
gives the square root of the sum of squared coordinate norms. The real-specialized
`euclideanSpace_inner_eq_sum_mul` gives the dot product in the usual order, and
`euclideanSpace_norm_eq_sqrt_sum_sq` uses the squares of the coordinates themselves,
since squaring a real absolute value gives the square of the original value.
-/

#check (inner ℝ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
#check (‖·‖ : EuclideanSpace ℝ (Fin n) → ℝ)

#check
  (EuclideanSpace.inner_eq_star_dotProduct :
    ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = y ⬝ᵥ x)

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_4.lean
Definition 1.4.4 identifies the real Euclidean inner product with the coordinate dot product.
-/
#check
  (_root_.euclideanSpace_inner_eq_sum_mul :
    ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = x ⬝ᵥ y)

#check
  (EuclideanSpace.norm_eq :
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = Real.sqrt (∑ i, ‖x i‖ ^ 2))

#check
  (_root_.euclideanSpace_norm_eq_sqrt_sum_sq :
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = Real.sqrt (∑ i, (x i) ^ 2))
