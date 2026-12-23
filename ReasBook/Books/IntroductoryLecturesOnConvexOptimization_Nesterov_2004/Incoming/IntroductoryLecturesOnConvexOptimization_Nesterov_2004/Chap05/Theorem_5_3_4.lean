/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4
import ReasLib.Analysis.Convex.SelfConcordance.SublevelBarrier

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_3_4.lean
Theorem 5.3.4: if `f` is self-concordant on `dom` with constant `M_f` and if `f x ≥ f^*` on
`dom`, then for every `ν ≥ 1 + M_f^2 (β - f^*)` the scaled logarithmic barrier
`x ↦ -ν log (β - f x)` is a `ν`-self-concordant barrier on the strict level-set domain
`{x ∈ dom | f x < β}`. -/
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.smul_sublevelLogBarrier :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf ν : NNReal} {f : E → ℝ} {β fStar : ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f →
      (∀ ⦃x : E⦄, x ∈ dom → fStar ≤ f x) →
      1 + (Mf : ℝ) ^ (2 : ℕ) * (β - fStar) ≤ (ν : ℝ) →
      ConvexAnalysis.IsSelfConcordantBarrierOnWith
        {x : E | x ∈ dom ∧ f x < β} ν ((ν : ℝ) • _root_.sublevelLogBarrier f β))
