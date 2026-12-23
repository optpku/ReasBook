/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_1
import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier

open Set

universe u

export ConvexAnalysis (strictConstrainedEpigraph mem_strictConstrainedEpigraph_iff
  epigraphLogBarrier epigraphLogBarrier_apply)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_3_5.lean
If `f` is a `ν`-self-concordant barrier on `dom`, the epigraph barrier
`(x, t) ↦ f x - log (t - f x)` has parameter `ν + 1` on the strict epigraph
`{(x, t) | x ∈ dom ∧ f x < t}`, transported to `WithLp 2 (E × ℝ)` by `WithLp.ofLp`. -/
#check (@_root_.ConvexAnalysis.epigraphLogBarrier_isSelfConcordantBarrierOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {f : E → ℝ},
    ConvexAnalysis.IsSelfConcordantBarrierOnWith dom ν f →
      ConvexAnalysis.IsSelfConcordantBarrierOnWith
        ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' strictConstrainedEpigraph dom f)
        (ν + 1)
        (epigraphLogBarrier f ∘ WithLp.ofLp))

/-- Theorem 5.3.5 in the chapter's barrier predicate: the epigraph logarithmic barrier
of a `ν`-self-concordant barrier has parameter `ν + 1` on its strict epigraph. -/
theorem epigraphLogBarrier_isSelfConcordantBarrierOnWith
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantBarrierOnWith dom ν f) :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' strictConstrainedEpigraph dom f)
      (ν + 1)
      (epigraphLogBarrier f ∘ WithLp.ofLp) :=
  IsSelfConcordantBarrierOnWith.iff_canonical.mpr
    (ConvexAnalysis.epigraphLogBarrier_isSelfConcordantBarrierOnWith
      (IsSelfConcordantBarrierOnWith.iff_canonical.mp h))
