/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance

open Set

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsSelfConcordantBarrierOnWith

/-- The legacy barrier predicate is closed under pointwise addition on the intersection,
with the sum of the two barrier parameters. -/
theorem add
    {dom₁ dom₂ : Set E} {ν₁ ν₂ : NNReal} {F₁ F₂ : E → ℝ}
    (h₁ : IsSelfConcordantBarrierOnWith dom₁ ν₁ F₁)
    (h₂ : IsSelfConcordantBarrierOnWith dom₂ ν₂ F₂) :
    IsSelfConcordantBarrierOnWith (dom₁ ∩ dom₂) (ν₁ + ν₂) (F₁ + F₂) := by
  exact iff_canonical.mpr
    (_root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith.add
      (iff_canonical.mp h₁) (iff_canonical.mp h₂))

end IsSelfConcordantBarrierOnWith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_3_2.lean
Theorem 5.3.2: the pointwise sum of a `ν₁`-self-concordant barrier `F₁` on `dom₁` and a
`ν₂`-self-concordant barrier `F₂` on `dom₂` is a `(ν₁ + ν₂)`-self-concordant barrier on
the intersection domain `dom₁ ∩ dom₂`. -/
#check (@_root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith.add :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom₁ dom₂ : Set E} {ν₁ ν₂ : NNReal} {F₁ F₂ : E → ℝ},
    ConvexAnalysis.IsSelfConcordantBarrierOnWith dom₁ ν₁ F₁ →
    ConvexAnalysis.IsSelfConcordantBarrierOnWith dom₂ ν₂ F₂ →
    ConvexAnalysis.IsSelfConcordantBarrierOnWith (dom₁ ∩ dom₂) (ν₁ + ν₂) (F₁ + F₂))

end
