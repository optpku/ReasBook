/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import ReasLib.Analysis.Convex.ClosedWithTopFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_5.lean
Theorem 3.1.5 gives closure rules for extended-real-valued functions on feasible sets.
Part (1) includes zero scaling on arbitrary feasible sets. It records convexity and lower
semicontinuity of the scaled finite real part on the original feasible set. The full
`ClosedConvexOn` scaling result also assumes that the feasible set is closed, since zero
scaling on a nonclosed feasible set can destroy ambient closedness of the constrained epigraph.
Parts (2) and (3) give closed convexity of the pointwise sum and maximum on the intersection
of the feasible sets. -/
#check (_root_.ClosedConvexOn.nonneg_smul_convexOn_lowerSemicontinuousOn :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ} {β : ℝ},
    ClosedConvexOn Q f → 0 ≤ β →
      ConvexOn ℝ Q (withTopRealPart ((β : WithTop ℝ) • f)) ∧
      LowerSemicontinuousOn (withTopRealPart ((β : WithTop ℝ) • f)) Q)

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

#check (_root_.ClosedConvexOn.nonneg_smul :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ} {β : ℝ},
    ClosedConvexOn Q f → 0 ≤ β → IsClosed Q → ClosedConvexOn Q ((β : WithTop ℝ) • f))
