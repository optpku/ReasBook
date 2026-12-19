/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_3_0_1.lean
Definition 5.3.0.1. A function on an open convex domain in a complete real inner-product space is
standard self-concordant exactly when it is self-concordant with constant `M_f = 1`. The
qualitative predicate `IsSelfConcordantOn` only requires some nonnegative constant. -/
#check (@_root_.ConvexAnalysis.IsStandardSelfConcordantOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    Set E → (E → ℝ) → Prop)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (dom : Set E) (f : E → ℝ)

/- The textbook phrase “exactly a self-concordant function with constant `M_f = 1`” is
the quantitative predicate from Definition 5.1.1 specialized to `1` by definitional equality. -/
#check (Iff.rfl : IsStandardSelfConcordantOn dom f ↔ IsSelfConcordantOnWith dom 1 f)

#check (@_root_.IsSelfConcordantOnWith.iff_canonical E _ _ _ dom f 1 :
  IsStandardSelfConcordantOn dom f ↔ ConvexAnalysis.IsStandardSelfConcordantOn dom f)

end
