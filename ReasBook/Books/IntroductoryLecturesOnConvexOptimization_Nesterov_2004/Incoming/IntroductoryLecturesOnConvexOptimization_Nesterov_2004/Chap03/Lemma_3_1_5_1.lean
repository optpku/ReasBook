/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_6

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_5_1.lean
Lemma 3.1.5.1. If the constrained subdifferential of the `WithTop ℝ`-valued objective `f`
is nonempty at every point of the feasible set `Q`, then `f` is finite on `Q`.
Membership in `∂[Q] f(x)` already includes `x ∈ dom f`, so pointwise nonemptiness
gives `Q ⊆ dom f`. -/
#check (@_root_.subset_dom_of_constrainedSubdifferential_nonempty :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {f : V → WithTop ℝ},
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → Q ⊆ dom f)

/- The convexity consequence from `Lemma_3_6` requires a convex feasible set `Q` and
pointwise nonemptiness of the constrained subdifferential on `Q`. -/
#check (@_root_.convexOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    Convex ℝ Q → (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → ConvexOn ℝ Q (withTopRealPart f))

/- The lower-semicontinuity consequence from `Lemma_3_6` holds on an arbitrary feasible
set `Q` where the constrained subdifferential is nonempty at every point. -/
#check (@_root_.lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → LowerSemicontinuousOn (withTopRealPart f) Q)
