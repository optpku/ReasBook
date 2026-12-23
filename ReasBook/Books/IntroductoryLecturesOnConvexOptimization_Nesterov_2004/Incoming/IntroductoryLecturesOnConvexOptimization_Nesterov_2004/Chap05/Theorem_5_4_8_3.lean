/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_3
import ReasLib.Analysis.Convex.NegativeLogEpigraph
import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_8_3.lean
Theorem 5.4.8.3. The exponential epigraph is `Q₂ = {(x, t) ∈ ℝ² | t ≥ e^x}`.
The base set in its constrained epigraph definition is `Set.univ`, so the closed
membership test is just the epigraph inequality, which is strict in the interior.

The function `F₂(x, t) = -log t - log (log t - x)` is a `2`-self-concordant barrier
on that interior, viewed on the L² product `WithLp 2 (ℝ × ℝ)` through `WithLp.ofLp`.
The signed quarter-turn `(x, t) ↦ (t, -x)` pulls back the negative-logarithm
epigraph barrier of Theorem 5.4.8.2. It identifies the two interior domains by
preimage and gives the stated formula for the pulled-back objective. -/
#check (_root_.ConvexAnalysis.expEpigraphBarrier_isSelfConcordantBarrierOnWith :
  _root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith
    ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹' interior ConvexAnalysis.expEpigraph)
    (2 : NNReal)
    (fun z : WithLp 2 (ℝ × ℝ) ↦ ConvexAnalysis.expEpigraphBarrier z.ofLp))

#check (_root_.IsSelfConcordantBarrierOnWith.iff_canonical.mpr
    _root_.ConvexAnalysis.expEpigraphBarrier_isSelfConcordantBarrierOnWith :
  _root_.IsSelfConcordantBarrierOnWith
    ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹' interior ConvexAnalysis.expEpigraph)
    (2 : NNReal)
    (fun z : WithLp 2 (ℝ × ℝ) ↦ ConvexAnalysis.expEpigraphBarrier z.ofLp))
