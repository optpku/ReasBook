/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.CrossPolytopeBall

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_1_1_6.lean

Proposition 3.1.1.6 lies in the chapter's finite-dimensional `ℓ₁`-geometry / convex-hull
domain.

The closed ball `(EuclideanSpace.l1Seminorm n).closedBall x₀ r` has center
`x₀ : EuclideanSpace ℝ (Fin n)` and radius `r : ℝ`. In positive dimension and for
`r ≥ 0`, it is the convex hull of the signed standard-basis vertices about `x₀`.
The condition `0 < n` excludes the case where the signed-vertex set is empty while
the closed ball contains its center.

This entry checks `EuclideanSpace.l1ClosedBall_eq_convexHull_signedBasis` from
`ReasLib.Analysis.Convex.CrossPolytopeBall`.
-/
#check (_root_.EuclideanSpace.l1ClosedBall_eq_convexHull_signedBasis :
  ∀ {n : ℕ} (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r),
    (EuclideanSpace.l1Seminorm n).closedBall x₀ r =
      convexHull ℝ
        (Set.range (fun i : Fin n ↦ x₀ + r • EuclideanSpace.single i (1 : ℝ)) ∪
          Set.range (fun i : Fin n ↦ x₀ - r • EuclideanSpace.single i (1 : ℝ))))
