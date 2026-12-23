/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.BoundedHull

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_8.lean
Proposition 6.8. The scalar `D` is the value of the source quantity `d(xStar)`.

Proof sketch: the estimate `‖v k - xStar‖² ≤ 2 * D` gives a uniform closed ball centered
at `xStar` containing every `v k`. Since each `x k` and `y k` lies in the convex hull of the
finite prefix `v 0, ..., v k`, convexity of that closed ball implies the same uniform bound for
`x k` and `y k`. Therefore the union of the three ranges is bounded.
-/
#check (_root_.ReasLib.Analysis.Convex.isBounded_union_range_of_prefix_convexHull_of_sqDist_le :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (xStar : E) (D : ℝ) (v x y : ℕ → E)
      (hx : ∀ k, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
      (hy : ∀ k, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
      (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D),
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y))

#check (_root_.ReasLib.Analysis.Convex.convexHull_prefix_range_subset :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (k : ℕ),
    convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)) ⊆ convexHull ℝ (Set.range v))

#check (_root_.Metric.range_subset_closedBall_of_norm_sub_sq_le :
  ∀ {E : Type u} [SeminormedAddCommGroup E]
    (xStar : E) (D : ℝ) (v : ℕ → E)
      (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D),
    Set.range v ⊆ Metric.closedBall xStar (Real.sqrt (2 * D)))

#check (_root_.ReasLib.Analysis.Convex.isBounded_union_range_of_prefix_convexHull :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v x y : ℕ → E)
      (hx : ∀ k, x k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
      (hy : ∀ k, y k ∈ convexHull ℝ (Set.range (fun i : Fin (k + 1) ↦ v i)))
      (hv : Bornology.IsBounded (Set.range v)),
    Bornology.IsBounded (Set.range v ∪ Set.range x ∪ Set.range y))

#check (_root_.Metric.isBounded_range_of_norm_sub_sq_le :
  ∀ {E : Type u} [SeminormedAddCommGroup E]
    (xStar : E) (D : ℝ) (v : ℕ → E)
      (hv : ∀ k, ‖v k - xStar‖ ^ 2 ≤ 2 * D),
    Bornology.IsBounded (Set.range v))
