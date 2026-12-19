/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_1_1.lean
Theorem 5.1.1. If `f₁` and `f₂` are self-concordant on `dom₁` and `dom₂` with constants
`M₁` and `M₂`, then for positive weights `α` and `β` the weighted sum
`(α : ℝ) • f₁ + (β : ℝ) • f₂` is self-concordant on `dom₁ ∩ dom₂` with constant
`max (M₁ / √α) (M₂ / √β)`. The diagonal Fréchet and line derivative formulations agree on
the open domains by `IsSelfConcordantOnWith.iff_canonical`. -/
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.weightedSum :
  ∀ {dom₁ dom₂ : Set E} {M₁ M₂ : NNReal} {f₁ f₂ : E → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom₁ M₁ f₁ →
    ConvexAnalysis.IsSelfConcordantOnWith dom₂ M₂ f₂ →
    ∀ (α β : NNRealˣ),
      ConvexAnalysis.IsSelfConcordantOnWith (dom₁ ∩ dom₂)
        (max (M₁ / NNReal.sqrt α) (M₂ / NNReal.sqrt β))
        ((α : ℝ) • f₁ + (β : ℝ) • f₂))

#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.add :
  ∀ {dom₁ dom₂ : Set E} {M₁ M₂ : NNReal} {f₁ f₂ : E → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom₁ M₁ f₁ →
    ConvexAnalysis.IsSelfConcordantOnWith dom₂ M₂ f₂ →
    ConvexAnalysis.IsSelfConcordantOnWith (dom₁ ∩ dom₂) (max M₁ M₂) (f₁ + f₂))

namespace IsSelfConcordantOnWith

/-- The sum of two functions satisfying the line-derivative self-concordance bound is
self-concordant on the intersection of their domains with the maximum of their constants. -/
theorem add
    {dom₁ dom₂ : Set E} {M₁ M₂ : NNReal} {f₁ f₂ : E → ℝ}
    (h₁ : IsSelfConcordantOnWith dom₁ M₁ f₁)
    (h₂ : IsSelfConcordantOnWith dom₂ M₂ f₂) :
    IsSelfConcordantOnWith (dom₁ ∩ dom₂) (max M₁ M₂) (f₁ + f₂) :=
  iff_canonical.mpr ((iff_canonical.mp h₁).add (iff_canonical.mp h₂))

end IsSelfConcordantOnWith
