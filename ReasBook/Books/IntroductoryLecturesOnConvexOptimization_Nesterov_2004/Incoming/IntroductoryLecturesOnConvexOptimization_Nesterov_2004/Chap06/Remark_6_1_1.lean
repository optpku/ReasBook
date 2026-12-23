/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.PrefixIterates
import ReasLib.Analysis.Seminorm.QuadraticDistance

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Remark_6_1_1.lean
Remark 6.1.1. In the composite fast gradient method (6.1.19), initialization at
`x₀ = v₀` and the update rules put `x_k` and `y_k` in the convex hull of `v₀, ..., v_k`.
The bound `‖v_k - xStar‖² ≤ 2 * D`, with `D = d(xStar)`, then gives boundedness of
the union of the three ranges by the boundedness result of Proposition 6.8.
For the Euclidean prox choice, `quadraticDistanceTo` specializes the centered seminorm
penalty to the ambient norm via `normSeminorm`. The squared-distance estimate then
bounds `‖v_k - xStar‖` by `‖x₀ - xStar‖`.
-/
#check (_root_.ReasLib.Analysis.Convex.bounded_iterates_of_sqDist_bound :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ) (x y v : ℕ → E) (xStar : E) (_ : x 0 = v 0)
    (_ : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1))
    (_ : ∀ k : ℕ,
      y k = (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v k)
    (_ : ∀ k : ℕ, ‖v k - xStar‖ ^ (2 : ℕ) ≤ 2 * D),
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y))

#check (_root_.ReasLib.Analysis.Convex.x_mem_prefix_convexHull_of_update :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : ℕ → E) (_ : x 0 = v 0)
    (_ : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1)),
    ∀ k : ℕ, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))

#check (_root_.ReasLib.Analysis.Convex.y_mem_prefix_convexHull_of_update :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y v : ℕ → E) (_ : x 0 = v 0)
    (_ : ∀ k : ℕ,
      x (k + 1) =
        (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v (k + 1))
    (_ : ∀ k : ℕ,
      y k = (1 - (2 / ((k : ℝ) + 2))) • x k + (2 / ((k : ℝ) + 2)) • v k),
    ∀ k : ℕ, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))

#check (_root_.Seminorm.quadraticDistanceTo :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], Seminorm ℝ E → E → E → ℝ)

#check (_root_.Seminorm.quadraticDistanceTo_apply :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (x0 x : E),
    p.quadraticDistanceTo x0 x = (1 / 2 : ℝ) * p (x - x0) ^ (2 : ℕ))

#check (_root_.quadraticDistanceTo :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], E → E → ℝ)

#check (_root_.quadraticDistanceTo_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x0 x : E),
    quadraticDistanceTo x0 x = (1 / 2 : ℝ) * ‖x - x0‖ ^ (2 : ℕ))

#check (_root_.two_mul_quadraticDistanceTo :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x0 x : E),
    2 * quadraticDistanceTo x0 x = ‖x - x0‖ ^ (2 : ℕ))

#check (_root_.euclidean_prox_radius_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x0 xStar : E) (v : ℕ → E)
    (_ : ∀ k : ℕ, ‖v k - xStar‖ ^ (2 : ℕ) ≤ 2 * quadraticDistanceTo x0 xStar) (k : ℕ),
    ‖v k - xStar‖ ≤ ‖x0 - xStar‖)
