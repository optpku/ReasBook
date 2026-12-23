/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

open scoped WithTopConvexAnalysis

universe u

/- The Chapter 3 entry uses the same specialization of Mathlib's `ConvexOn`.
`ReasLib.Analysis.Convex.WithTopFunction` defines the effective domain `dom f` as the set of points
where `f x < ⊤`, and `withTopRealPart f` gives the finite real representative on that domain. -/

section

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable (f : X → WithTop ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_16.lean
Definition 5.0.16 defines convexity of an `ℝ ∪ {+∞}`-valued function by convexity of its
effective domain and Jensen's inequality for its finite real representative on that domain. -/
#check (_root_.ConvexOn ℝ (dom f) (withTopRealPart f) : Prop)

end

section

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/- A convex `ℝ ∪ {+∞}`-valued function has convex effective domain by the first projection of
`ConvexOn`. -/
#check (_root_.And.left :
    ∀ {f : X → WithTop ℝ}, ConvexOn ℝ (dom f) (withTopRealPart f) → Convex ℝ (dom f))

/- For a convex `ℝ ∪ {+∞}`-valued function, Jensen's inequality on the effective domain
specializes to the weights `1 - t` and `t` for `t ∈ [0, 1]`. The interval bounds ensure
that both weights are nonnegative, and `sub_add_cancel 1 t` gives their sum. -/
#check (_root_.ConvexOn.withTopRealPart_combo_le :
    ∀ {f : X → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
      {x y : X} (hx : x ∈ dom f) (hy : y ∈ dom f)
      {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
    withTopRealPart f ((1 - t) • x + t • y) ≤
      (1 - t) * withTopRealPart f x + t * withTopRealPart f y)

end
