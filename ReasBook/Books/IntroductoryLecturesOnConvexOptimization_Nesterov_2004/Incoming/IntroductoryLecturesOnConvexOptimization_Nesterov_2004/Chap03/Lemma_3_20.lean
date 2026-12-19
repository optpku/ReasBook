/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_6
import ReasLib.Analysis.Convex.Ellipsoid.Support

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_20.lean
Lemma 3.20. For a symmetric positive-definite matrix `A`, the linear functional
`x ↦ ⟪c, x⟫` attains its maximum on the centered ellipsoid `affineEllipsoid A⁻¹ 0`,
equivalently on `{x | ⟪A x, x⟫ ≤ 1}`, and the maximum is `√⟪c, A⁻¹ c⟫`.

Compactness of the ellipsoid and continuity of the linear functional give a maximizer.
For a nonzero direction the quadratic constraint is active. The first-order Lagrangian
condition identifies the maximizer as a scalar multiple of `A⁻¹ c`, with the scalar
determined by the boundary equation. The support value is also the dual norm of `c`
for the primal norm `x ↦ √⟪A x, x⟫`. -/
#check (_root_.isGreatest_inner_image_centeredEllipsoid :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : EuclideanSpace ℝ (Fin n)),
    IsGreatest
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' affineEllipsoid A⁻¹ 0)
      (Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c))))
