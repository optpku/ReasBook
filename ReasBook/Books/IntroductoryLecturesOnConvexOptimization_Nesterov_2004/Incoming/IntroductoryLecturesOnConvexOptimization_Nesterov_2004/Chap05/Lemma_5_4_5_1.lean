/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_20
import ReasLib.Analysis.Convex.Ellipsoid.Support

open scoped EllipsoidNotation RealInnerProductSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_4_5_1.lean
Lemma 5.4.5.1 gives a half-space containment test for the ellipsoid `E(H, v)`,
whose points satisfy `⟪H⁻¹ (x - v), x - v⟫ ≤ 1`. Its center belongs to the
ellipsoid by `center_mem_affineEllipsoid`, and `mem_affineEllipsoid_iff`
gives the quadratic membership test. Translating by `v` reduces the bound
to the centered ellipsoid `E(H, 0)`, where
`isGreatest_inner_image_centeredEllipsoid` gives the attained support value
`√⟪a, H a⟫`. With nonnegative center slack `b - ⟪a, v⟫`, comparing this
value to the slack is equivalent to the squared quadratic criterion.

For a nonzero direction `a`, the maximizing point is `v + H a / √⟪a, H a⟫`
in vector notation. Its displacement satisfies the boundary equation
`⟪H⁻¹ (x - v), x - v⟫ = 1`. The upper bound also follows from
Cauchy–Schwarz for the inner product induced by `H⁻¹`.
-/
#check (_root_.affine_le_on_affineEllipsoid_iff :
  ∀ {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (b : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    0 ≤ b - ⟪a, v⟫ → H.PosDef →
      ((∀ x ∈ E(H, v), ⟪a, x⟫ ≤ b) ↔
        ⟪a, H.toEuclideanLin a⟫ ≤ (b - ⟪a, v⟫) ^ (2 : ℕ)))
