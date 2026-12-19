/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_1
import ReasLib.Analysis.Convex.BarrierExponential

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_3_7.lean
Theorem 5.3.7 characterizes a self-concordant barrier by the logarithmic lower Taylor bound
and positivity of its logarithm argument. The exponential concavity criterion of Lemma 5.3.1
gives the tangent-plane inequality for the negative exponential transform. Its gradient and
the positivity of the exponential give the logarithmic comparison. Conversely, exponentiating
the logarithmic comparison recovers the tangent-plane inequality and hence concavity. -/
#check (@_root_.ConvexAnalysis.isSelfConcordantBarrierOnWith_iff_log_taylor_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {ν : NNReal} {F : E → ℝ},
    _root_.ConvexAnalysis.IsStandardSelfConcordantOn dom F → 0 < (ν : ℝ) →
    (_root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith dom ν F ↔
      ∀ {x y : E} (hx : x ∈ dom) (hy : y ∈ dom),
        let t := 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)
        0 < t ∧ F y ≥ F x - (ν : ℝ) * Real.log t))

/-- Theorem 5.3.7: for a standard self-concordant function `F`, being a
`ν`-self-concordant barrier is equivalent to the logarithmic lower Taylor bound
`F(y) ≥ F(x) - ν log (1 - ν⁻¹ ⟪∇ F(x), y - x⟫)` on the domain, together with the required
positivity of the logarithm argument. -/
theorem isSelfConcordantBarrierOnWith_iff_logarithmic_taylor_lower_bound
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (hν : 0 < (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith dom ν F ↔
      ∀ {x y : E} (hx : x ∈ dom) (hy : y ∈ dom),
        let t := 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)
        0 < t ∧ F y ≥ F x - (ν : ℝ) * Real.log t := by
  have hstd := (_root_.IsSelfConcordantOnWith.iff_canonical (Mf := 1)).mp hFsc
  exact _root_.IsSelfConcordantBarrierOnWith.iff_canonical.trans
    (_root_.ConvexAnalysis.isSelfConcordantBarrierOnWith_iff_log_taylor_lower_bound hstd hν)

end
