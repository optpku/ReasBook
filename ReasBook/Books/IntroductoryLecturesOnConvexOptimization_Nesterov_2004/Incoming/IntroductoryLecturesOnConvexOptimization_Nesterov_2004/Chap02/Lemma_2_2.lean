/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_4

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_2.lean
If the real-valued objective `f` is C¹ and convex on the Euclidean set `Q`, then for any
affine map `g` between Euclidean spaces, `f ∘ g` is C¹ and convex on `g ⁻¹' Q`.
The Euclidean specialization in `Definition_2_4` uses automatic continuity of affine
maps from finite-dimensional spaces to apply `ConvexC1On.comp_continuousAffineMap`.
The shared theorem pulls back differentiability via `ContDiffOn.comp` and convexity
via `ConvexOn.comp_affineMap`.
-/
#check (_root_.ConvexC1On.comp_affineMap :
  ∀ {m n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → ℝ},
    ConvexC1On Q f →
    (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) →
    ConvexC1On (g ⁻¹' Q) (f ∘ g))
