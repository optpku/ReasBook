/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1

import ReasLib.Analysis.Convex.SelfConcordance

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Corollary_5_1_3.lean
Corollary 5.1.3, positive rescaling of self-concordant functions. -/
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.pos_smul :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {dom : Set V} {Mf : NNReal} {f : V → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f → ∀ α : NNRealˣ,
      ConvexAnalysis.IsSelfConcordantOnWith dom (Mf / NNReal.sqrt α) ((α : ℝ) • f))

namespace IsSelfConcordantOnWith

/-- Corollary 5.1.3: if `f` is self-concordant on `dom` with constant `Mf`, then for every
positive scalar `α` the rescaled function `(α : ℝ) • f` is self-concordant on the same domain
with constant `Mf / √α`. -/
theorem pos_smul
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantOnWith dom Mf f) (α : NNRealˣ) :
    IsSelfConcordantOnWith dom (Mf / NNReal.sqrt α) ((α : ℝ) • f) := by
  exact iff_canonical.mpr
    (ConvexAnalysis.IsSelfConcordantOnWith.pos_smul (iff_canonical.mp h) α)

end IsSelfConcordantOnWith

end
