/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Corollary_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopRegularity

open scoped WithTopConvexAnalysis

universe u

/- A function on the feasible set `Q₁` is represented by an ambient `WithTop ℝ`-valued
extension `f` with effective domain `dom f ⊆ Q₁`. Properness means that `dom f` is nonempty.
The regularity conclusions concern the finite real representative `withTopRealPart f` on `Q₁`. -/
#check (@_root_.WithTopConvexAnalysis.convexOn_lsc_of_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q₁ : Set E} {f : E → WithTop ℝ},
    Convex ℝ Q₁ → dom f ⊆ Q₁ → (dom f).Nonempty →
    (∀ x ∈ Q₁, (∂[Q₁] f(x)).Nonempty) →
    ConvexOn ℝ Q₁ (withTopRealPart f) ∧ LowerSemicontinuousOn (withTopRealPart f) Q₁)

#check (@_root_.WithTopConvexAnalysis.constrained_nonempty_of_eq_convexHull :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q₁ : Set E} {f : E → WithTop ℝ} {Y : E → Set E} {x : E},
    x ∈ Q₁ → (∀ x ∈ Q₁, (Y x).Nonempty) →
    (∀ x ∈ Q₁, ∂[Q₁] f(x) = convexHull ℝ (Y x)) → (∂[Q₁] f(x)).Nonempty)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_24.lean
Proposition 3.24. If `Q₁` is convex, the ambient extension `f` is proper with `dom f ⊆ Q₁`,
and at each feasible `x` the constrained subdifferential equals the convex hull of the
nonempty set `Y x`, then the finite real representative is convex and lower semicontinuous
on `Q₁`. -/
#check (@_root_.WithTopConvexAnalysis.convexOn_lsc_of_eq_convexHull :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q₁ : Set E} {f : E → WithTop ℝ} (Y : E → Set E),
    Convex ℝ Q₁ → dom f ⊆ Q₁ → (dom f).Nonempty →
    (∀ x ∈ Q₁, (Y x).Nonempty) → (∀ x ∈ Q₁, ∂[Q₁] f(x) = convexHull ℝ (Y x)) →
    ConvexOn ℝ Q₁ (withTopRealPart f) ∧ LowerSemicontinuousOn (withTopRealPart f) Q₁)
