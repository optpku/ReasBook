/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_2
import ReasLib.Analysis.Convex.ClosedWithTopFunction.Affine

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_7.lean
Theorem 3.7. If a `WithTop ℝ`-valued function `φ` is closed and convex on `S ⊆ ℝᵐ`
and `g : ℝⁿ → ℝᵐ` is affine, then `x ↦ φ (g x)` is closed and convex on `g ⁻¹' S`.
Every such affine map is continuous, so the continuous affine pullback theorem applies.
The statement holds for arbitrary `S`, including empty and unbounded sets. -/
#check (@_root_.ClosedConvexOn.comp_affineMap :
  ∀ {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ},
    ClosedConvexOn S φ →
    ∀ (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)),
      ClosedConvexOn (g ⁻¹' S) (φ ∘ g))
