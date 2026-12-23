/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_8_5

import ReasLib.Analysis.Convex.Ellipsoid.CenterCut

open MeasureTheory Matrix
open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_7.lean
Lemma 3.2.7 gives containment of the closed center cut and a volume bound for the ellipsoid
method. The shape matrix, center and cut direction determine the update by a center shift and
a rank-one correction. Containment uses the normalized inverse quadratic form and the halfspace
inequality. The volume bound uses the determinant ratio of the two shapes. -/
#check (_root_.centerCutEllipsoid_subset_updatedEllipsoid_and_volume_le :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (xBar g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n),
    E₊(H, xBar, g) ⊆ E(H₊(H, g), x̄₊(H, xBar, g)) ∧
      ((volume (E(H₊(H, g), x̄₊(H, xBar, g)))).toReal ≤
        Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) *
          (volume (E(H, xBar))).toReal))
