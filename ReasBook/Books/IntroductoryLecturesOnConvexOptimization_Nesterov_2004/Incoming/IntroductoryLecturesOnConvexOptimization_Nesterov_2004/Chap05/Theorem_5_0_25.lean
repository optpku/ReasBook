/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_8
import ReasLib.Analysis.Convex.RecessionRay

universe u

open scoped LevelSetNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_0_25.lean
Theorem 5.0.25: a negative affine upper bound along a forward recession ray forces the
objective to be unbounded below on the whole space.
-/
#check (@_root_.Function.not_bddBelow_range_of_negative_recession_ray :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {x d : E} {σ : ℝ},
    σ < 0 → (∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x + t * σ) →
      ¬ BddBelow (Set.range f))

/- In the horizontal case (slope zero), the forward ray stays in the lower sublevel
set at the base-point value. In a normed space a nonzero direction also forces that
sublevel set to be unbounded and infinite. -/
#check (@_root_.Function.ray_mapsTo_sublevel_of_nonincreasing :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {x d : E},
    (∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) →
      Set.MapsTo (fun t : ℝ ↦ x + t • d) (Set.Ici (0 : ℝ)) (𝓛[f]((f x))))

#check (@_root_.Function.sublevel_not_bounded_of_nonzero_horizontal_ray :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x d : E},
    d ≠ 0 → (∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) →
      ¬ Bornology.IsBounded (𝓛[f]((f x)) : Set E))

#check (@_root_.Function.sublevel_infinite_of_nonzero_horizontal_ray :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x d : E},
    d ≠ 0 → (∀ t : ℝ, 0 ≤ t → f (x + t • d) ≤ f x) →
      Set.Infinite (𝓛[f]((f x)) : Set E))
