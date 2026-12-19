/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_6.lean
Theorem 3.6 records three closure laws for closed convex `WithTop ℝ`-valued functions
on feasible sets. The textbook `ℝⁿ` setting is a specialization of the real module
equipped with a topology used by the `ClosedConvexOn` API cited in Theorem 3.1.5.
Scaling by a nonnegative real scalar preserves closed convexity on a closed feasible
set. Closedness of the feasible set is required for the full scaling law because
scaling by zero on a nonclosed feasible set can destroy ambient closedness of the
constrained epigraph. The pointwise sum and maximum of two closed convex functions
are closed and convex on the intersection of their feasible sets. -/
#check (_root_.ClosedConvexOn.nonneg_smul :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ} {β : ℝ},
    ClosedConvexOn Q f → 0 ≤ β → IsClosed Q → ClosedConvexOn Q ((β : WithTop ℝ) • f))

#check (_root_.ClosedConvexOn.add_inter :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ},
    ClosedConvexOn Q₁ f₁ → ClosedConvexOn Q₂ f₂ →
      ClosedConvexOn (Q₁ ∩ Q₂) (f₁ + f₂))

#check (_root_.ClosedConvexOn.max_inter :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q₁ Q₂ : Set X} {f₁ f₂ : X → WithTop ℝ},
    ClosedConvexOn Q₁ f₁ → ClosedConvexOn Q₂ f₂ →
      ClosedConvexOn (Q₁ ∩ Q₂) (f₁ ⊔ f₂))
