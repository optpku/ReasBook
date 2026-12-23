/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_4.lean
The textbook class `𝓕¹(Q)` consists of the functions that are continuously differentiable and
convex on the feasible set `Q`. The concave counterpart is obtained by negating the function.
The Euclidean class `ConvexC1SeminormSmoothOn p L Q f` further imposes gradient-Lipschitz
control. For the lower supporting-plane inequality in Euclidean space, use
`ConvexOn.lower_tangent_plane` with the convexity projection `convexC1On_convexOn hf`,
two points in `Q`, and within-set differentiability at the base point.
-/
#check (_root_.ConvexC1On :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], Set E → (E → ℝ) → Prop)

scoped[ConvexC1] notation "𝓕¹(" Q ")" => setOf (ConvexC1On Q)
open scoped ConvexC1

variable {Q : Set E} {f : E → ℝ}

/-- The textbook class notation `𝓕¹(Q)` is the source-facing set view of the owner predicate
`ConvexC1On Q`. -/
theorem mem_F1_iff : f ∈ 𝓕¹(Q) ↔ ConvexC1On Q f :=
  Iff.rfl

/-- In Euclidean spaces, affine precomposition preserves membership in `ConvexC1On`. This is the
source-facing finite-dimensional specialization of `ConvexC1On.comp_continuousAffineMap`. -/
theorem ConvexC1On.comp_affineMap
    {m n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ConvexC1On Q f)
    (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ConvexC1On (g ⁻¹' Q) (f ∘ g) := by
  simpa using hf.comp_continuousAffineMap ⟨g, g.continuous_of_finiteDimensional⟩
