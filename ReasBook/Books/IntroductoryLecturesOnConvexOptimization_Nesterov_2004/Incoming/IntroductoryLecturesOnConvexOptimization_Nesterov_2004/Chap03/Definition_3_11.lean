/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_3

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_11.lean
Definition 3.11 uses the chapter's earlier directional-derivative interface in `Definition_3_1_3`,
which imports `Definition_3_1_3_1`. For an `EReal`-valued function `f` on a real module,
`HasDirectionalDerivAt f x p d` requires finite values at `x` and along the ray `x + α • p`
for all sufficiently small positive `α`. It requires the scalar restriction
`α ↦ extendedRealRealPart f (x + α • p)` to have derivative `d` at zero within `Set.Ici 0`,
as expressed by `HasDerivWithinAt`. Directional differentiability at `x` along `p` is equivalent
to the existence of such a real derivative value `d`.
-/
#check (_root_.HasDirectionalDerivAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → E → E → ℝ → Prop)

#check (_root_.DirectionallyDifferentiableAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → E → E → Prop)

#check (_root_.directionallyDifferentiableAt_iff_exists_hasDirectionalDerivAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E},
    DirectionallyDifferentiableAt f x p ↔ ∃ d : ℝ, HasDirectionalDerivAt f x p d)
