/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_8_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_5
import ReasLib.Analysis.Convex.NegativeLogEpigraph
import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier

/- In Definition 5.4.8.5, the epigraph of the negative logarithm is restricted to the
positive ray. Its interior replaces the weak height inequality with a strict one.
A boundary point can be moved downward in the second coordinate, and continuity of
the negative logarithm on the positive ray makes the strict epigraph open. -/
#check (@_root_.mem_interior_constrainedEpigraph_negLog_iff :
  ∀ {x t : ℝ}, (x, t) ∈ interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
    (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))) ↔ 0 < x ∧ -Real.log x < t)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_8_2.lean
Theorem 5.4.8.2. The function `F₁(x, t) = -log x - log (log x + t)` is a
`2`-self-concordant barrier on the interior of the epigraph from Definition 5.4.8.5,
transported to the Hilbert product by `WithLp.ofLp`. The scalar barrier of
Example 5.3.1.3 has parameter `1`, and the epigraph lift of Theorem 5.3.5
adds `1` on the strict epigraph. -/
#check (_root_.ConvexAnalysis.epigraphLogBarrier_negLog_isSelfConcordantBarrierOnWith :
  ConvexAnalysis.IsSelfConcordantBarrierOnWith
    ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹'
      interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
        (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))))
    (2 : NNReal)
    (ConvexAnalysis.epigraphLogBarrier (fun x : ℝ ↦ -Real.log x) ∘ WithLp.ofLp))

example :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹'
        interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
          (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))))
      (2 : NNReal)
      (epigraphLogBarrier (fun x : ℝ ↦ -Real.log x) ∘ WithLp.ofLp) :=
  IsSelfConcordantBarrierOnWith.iff_canonical.mpr
    ConvexAnalysis.epigraphLogBarrier_negLog_isSelfConcordantBarrierOnWith
