/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_1
import ReasLib.Analysis.Convex.BarrierExponential

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsSelfConcordantBarrierOnWith

/-- Corollary 5.3.3: along the segment from `x` to `y` inside the domain of a
`ν`-self-concordant barrier, the barrier value at `x + α • (y - x)` is bounded above by
`F x - ν log (1 - α)` for every `α ∈ [0, 1)`. -/
theorem segment_upper_bound_log_one_sub
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F)
    {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    F (x + α • (y - x)) ≤ F x - (ν : ℝ) * Real.log (1 - α) :=
  (IsSelfConcordantBarrierOnWith.iff_canonical.mp hF).segment_upper_bound_log_one_sub hx hy hα

end IsSelfConcordantBarrierOnWith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Corollary_5_3_3.lean
The logarithmic upper bound along a segment in the domain of a self-concordant barrier.
-/
#check (@_root_.IsSelfConcordantBarrierOnWith.segment_upper_bound_log_one_sub :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {F : E → ℝ},
    IsSelfConcordantBarrierOnWith dom ν F →
    ∀ {x y : E}, x ∈ dom → y ∈ dom → ∀ {α : ℝ}, α ∈ Set.Ico (0 : ℝ) 1 →
      F (x + α • (y - x)) ≤ F x - (ν : ℝ) * Real.log (1 - α))
