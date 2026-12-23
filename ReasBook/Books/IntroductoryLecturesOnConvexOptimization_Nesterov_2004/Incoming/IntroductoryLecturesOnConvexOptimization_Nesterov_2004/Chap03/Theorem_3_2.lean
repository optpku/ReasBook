/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_2
import ReasLib.Analysis.Convex.Function

/- Theorem 3.2 compares the two-point Jensen upper bound on an arbitrary subset of a module
with the forward affine-ray secant lower bound. On a convex set this also characterizes
`ConvexOn`. Specializing to `𝕜 = ℝ` and `E = EuclideanSpace ℝ (Fin n)` recovers the textbook
statement on `ℝⁿ`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_2.lean -/
#check (@_root_.segment_inequality_iff_affine_ray_inequality :
    ∀ {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
      [AddCommGroup E] [Module 𝕜 E]
      (s : Set E) (f : E → 𝕜),
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃α : 𝕜⦄, α ∈ Set.Icc (0 : 𝕜) 1 →
        α • x + (1 - α) • y ∈ s →
          f (α • x + (1 - α) • y) ≤ α * f x + (1 - α) * f y) ↔
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃β : 𝕜⦄, 0 ≤ β →
        y + β • (y - x) ∈ s →
          f (y + β • (y - x)) ≥ f y + β * (f y - f x)))

#check (@_root_.convexOn_iff_affine_ray_inequality :
    ∀ {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
      [AddCommGroup E] [Module 𝕜 E]
      (s : Set E) (f : E → 𝕜) (_ : Convex 𝕜 s),
    ConvexOn 𝕜 s f ↔
    (∀ ⦃x y : E⦄, x ∈ s → y ∈ s →
      ∀ ⦃β : 𝕜⦄, 0 ≤ β →
        y + β • (y - x) ∈ s →
          f (y + β • (y - x)) ≥ f y + β * (f y - f x)))
