/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.BarrierExponential
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_7_15.lean
Theorem 5.4.7.15 states that the exponential transform `x ↦ exp (-F x / p)` of a
`ν`-self-concordant barrier `F` is concave on its domain for every positive scale `p ≥ ν`.
The forward theorem in Lemma 5.3.1 uses `IsSelfConcordantBarrierOnWith.iff_canonical`
to identify the source and shared barrier predicates on the same domain, parameter, and function.
-/
#check (@_root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith.concaveOn_exp_neg_div :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {p : NNRealˣ} {F : E → ℝ},
    _root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith dom ν F →
      ν ≤ (p : NNReal) → ConcaveOn ℝ dom (_root_.barrierExponentialTransform p F))
