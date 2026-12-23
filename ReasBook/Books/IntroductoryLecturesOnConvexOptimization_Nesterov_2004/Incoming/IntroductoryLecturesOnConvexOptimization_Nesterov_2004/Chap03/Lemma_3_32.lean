/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7

open MeasureTheory Matrix
open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_32.lean
Lemma 3.32 uses the ellipsoid update from Lemma 3.2.7. The original ellipsoid
`affineEllipsoid H xBar` is defined by the inverse quadratic form with shape matrix `H`
and center `xBar`. Its closed center cut `centerCutEllipsoid H xBar g` intersects it
with the halfspace `inner ℝ g (x − xBar) ≤ 0`. The update shifts the center by
`updatedEllipsoidCenter` and applies a rank-one shape update by `updatedEllipsoidMatrix`.
For positive-definite `H`, a nonzero normal `g`, and dimension `n > 1`, the updated
ellipsoid contains the entire cut and has volume at most `(1 - 1 / (n + 1)^2)^(n / 2)`
times the original volume. -/
#check (_root_.centerCutEllipsoid_subset_updatedEllipsoid_and_volume_le :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (xBar g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n),
    E₊(H, xBar, g) ⊆ E(H₊(H, g), x̄₊(H, xBar, g)) ∧
      ((volume (E(H₊(H, g), x̄₊(H, xBar, g)))).toReal ≤
        Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) *
          (volume (E(H, xBar))).toReal))
