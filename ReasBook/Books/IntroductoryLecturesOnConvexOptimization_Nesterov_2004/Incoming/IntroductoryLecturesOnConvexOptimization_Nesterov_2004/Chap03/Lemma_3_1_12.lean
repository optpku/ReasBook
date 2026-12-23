/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_12
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5
import ReasLib.Analysis.Convex.WithTopFunction.WeightedAdd
import ReasLib.Analysis.Convex.ClosedWithTopFunction
import ReasLib.Analysis.Convex.WithTopDirectionalDerivative
import ReasLib.Analysis.Convex.Subdifferential.WithTopLocalization
import ReasLib.Analysis.Convex.Subdifferential.WithTopInterior
import ReasLib.Analysis.Convex.Subdifferential.WithTopSum

open scoped Pointwise Topology WithTopConvexAnalysis
open WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_12.lean
Nesterov, Lemma 3.1.12. The weighted sum is formed on the common effective domain
and takes the value `⊤` elsewhere, including when one or both weights vanish.
Its effective domain and interior are the corresponding intersections. For
nonnegative weights its finite real part is convex and lower semicontinuous on
that domain. At each interior point its vector subdifferential is the Minkowski
sum of the scaled subdifferentials. Strictly positive weights identify the
restricted and pointwise sums and give ambient closedness of the epigraph. -/
#check (_root_.WithTopConvexAnalysis.subdifferential_weightedAdd_eq :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f₁ f₂ : V → WithTop ℝ} {α₁ α₂ : ℝ},
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 ≤ α₁ → 0 ≤ α₂ →
    ∀ {x : V}, x ∈ interior (dom (weightedAdd α₁ α₂ f₁ f₂)) →
      ∂ (weightedAdd α₁ α₂ f₁ f₂)(x) = α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x))

#check (@_root_.WithTopConvexAnalysis.weightedAdd :
  ∀ {X : Type u}, ℝ → ℝ → (X → WithTop ℝ) → (X → WithTop ℝ) → X → WithTop ℝ)

#check (_root_.WithTopConvexAnalysis.dom_weightedAdd :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ},
    dom (weightedAdd α₁ α₂ f₁ f₂) = dom f₁ ∩ dom f₂)

#check (_root_.WithTopConvexAnalysis.interior_dom_weightedAdd :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ} [TopologicalSpace X],
    interior (dom (weightedAdd α₁ α₂ f₁ f₂)) = interior (dom f₁) ∩ interior (dom f₂))

#check (_root_.WithTopConvexAnalysis.weightedAdd_nonneg_convexOn_lowerSemicontinuousOn :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {α₁ α₂ : ℝ}
    (f₁ f₂ : X → WithTop ℝ),
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 ≤ α₁ → 0 ≤ α₂ →
      ConvexOn ℝ (dom f₁ ∩ dom f₂) (withTopRealPart (weightedAdd α₁ α₂ f₁ f₂)) ∧
      LowerSemicontinuousOn (withTopRealPart (weightedAdd α₁ α₂ f₁ f₂)) (dom f₁ ∩ dom f₂))

#check (_root_.ClosedConvexFunction.nonneg_weighted_add :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {α₁ α₂ : ℝ}
    {f₁ f₂ : X → WithTop ℝ},
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 ≤ α₁ → 0 ≤ α₂ →
      ClosedConvexFunction ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))

#check (_root_.ClosedConvexFunction.weightedAdd :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {α₁ α₂ : ℝ}
    (f₁ f₂ : X → WithTop ℝ),
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 < α₁ → 0 < α₂ →
      ClosedConvexFunction (weightedAdd α₁ α₂ f₁ f₂))

#check (_root_.WithTopConvexAnalysis.weightedAdd_eq_pointwise_of_pos :
  ∀ {X : Type u} {α₁ α₂ : ℝ} (f₁ f₂ : X → WithTop ℝ),
    0 < α₁ → 0 < α₂ →
      weightedAdd α₁ α₂ f₁ f₂ = ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))

#check (_root_.withTopEffectiveDomain_nonneg_weighted_add_eq_inter_of_pos :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ},
    0 < α₁ → 0 < α₂ →
      dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂) = dom f₁ ∩ dom f₂)

#check (_root_.interior_effectiveDomain_nonneg_weighted_add_eq_of_pos :
  ∀ {X : Type u} {f₁ f₂ : X → WithTop ℝ} {α₁ α₂ : ℝ} [TopologicalSpace X],
    0 < α₁ → 0 < α₂ →
      interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) =
        interior (dom f₁) ∩ interior (dom f₂))

#check (_root_.subdifferential_nonneg_weighted_add_eq_of_pos :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f₁ f₂ : V → WithTop ℝ} {α₁ α₂ : ℝ},
    ClosedConvexFunction f₁ → ClosedConvexFunction f₂ → 0 < α₁ → 0 < α₂ →
    ∀ {x : V}, x ∈ interior (dom ((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂)) →
      ∂ (((α₁ : WithTop ℝ) • f₁ + (α₂ : WithTop ℝ) • f₂))(x) =
        α₁ • ∂ f₁(x) + α₂ • ∂ f₂(x))
