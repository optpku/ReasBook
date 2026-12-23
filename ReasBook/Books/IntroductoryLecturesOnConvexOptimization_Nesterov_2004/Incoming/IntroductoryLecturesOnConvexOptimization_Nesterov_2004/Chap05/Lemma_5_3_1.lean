/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import ReasLib.Analysis.Convex.BarrierExponential

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_3_1.lean
For a standard self-concordant function and a positive barrier parameter, the barrier
condition is equivalent to concavity of the exponential transform on the domain.
-/
#check (@_root_.ConvexAnalysis.isSelfConcordantBarrierOnWith_iff_concaveOn_exp_neg_div :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {F : E → ℝ},
    ConvexAnalysis.IsStandardSelfConcordantOn dom F → 0 < (ν : ℝ) →
      (ConvexAnalysis.IsSelfConcordantBarrierOnWith dom ν F ↔
        ConcaveOn ℝ dom (fun x ↦ Real.exp (-(F x / (ν : ℝ))))))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The exponential transform of a self-concordant barrier with parameter `ν` is concave on
its domain for every positive scale `p ≥ ν`. -/
theorem IsSelfConcordantBarrierOnWith.concaveOn_exp_neg_div
    {dom : Set E} {ν : NNReal} {p : NNRealˣ} {F : E → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F) (hνp : ν ≤ (p : NNReal)) :
    ConcaveOn ℝ dom (barrierExponentialTransform p F) :=
  (IsSelfConcordantBarrierOnWith.iff_canonical.mp hF).concaveOn_exp_neg_div hνp

/-- For a standard self-concordant function and a positive barrier parameter `ν`, the
`ν)-barrier condition is equivalent to concavity of `x ↦ exp (-(F x / ν))`. -/
theorem isSelfConcordantBarrierOnWith_iff_concaveOn_exp_neg_div
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (hν : 0 < (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith dom ν F ↔
      ConcaveOn ℝ dom (fun x ↦ Real.exp (-(F x / (ν : ℝ)))) :=
  IsSelfConcordantBarrierOnWith.iff_canonical.trans
    (ConvexAnalysis.isSelfConcordantBarrierOnWith_iff_concaveOn_exp_neg_div
      ((IsSelfConcordantOnWith.iff_canonical (Mf := 1)).mp hFsc) hν)
