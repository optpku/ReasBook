/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_2
import ReasLib.Analysis.Convex.SelfConcordance.Affine

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The source proof applies Corollary 5.1.2 to the standard self-concordant function `F` with
-- quadratic-affine perturbation data `α = 0`, `a = c`, and `A = 0`. The zero operator is
-- positive semidefinite, and `quadraticAffineObjective_zero_operator` identifies this
-- specialization with the linear term `x ↦ inner ℝ c x`.
/-- Theorem 5.3.1: if `F` is standard self-concordant on `dom`, then the linear perturbation
`x ↦ ⟪c, x⟫ + F(x)` is standard self-concordant on `dom`. This is the self-concordance part of
the textbook statement for a self-concordant barrier. -/
theorem selfConcordantBarrier_add_linear_isStandardSelfConcordantOn
    (dom : Set E) (F : E → ℝ) (c : E) (hF : IsStandardSelfConcordantOn dom F) :
    IsStandardSelfConcordantOn dom (fun x ↦ inner ℝ c x + F x) := by
  have hCanonical : ConvexAnalysis.IsSelfConcordantOnWith dom 1 F :=
    IsSelfConcordantOnWith.iff_canonical.mp hF
  exact IsSelfConcordantOnWith.iff_canonical.mpr (hCanonical.add_inner c)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_3_1.lean
The self-concordance part of the textbook barrier result specializes this preservation law
to constant `1`. -/
#check (@_root_.ConvexAnalysis.IsSelfConcordantOnWith.add_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f → ∀ c : E,
      ConvexAnalysis.IsSelfConcordantOnWith dom Mf (fun x ↦ inner ℝ c x + f x))

end
