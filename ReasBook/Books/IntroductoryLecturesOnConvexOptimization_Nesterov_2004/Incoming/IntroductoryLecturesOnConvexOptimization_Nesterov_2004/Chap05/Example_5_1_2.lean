/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Calculus.Gradient.QuadraticAffine
import ReasLib.Analysis.Convex.SelfConcordance.Quadratic

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_2.lean
Example 5.1.2. For a scalar offset `α`, a linear coefficient `a`, and a positive bounded
operator `A`, the objective `x ↦ α + ⟪a, x⟫ + (1 / 2) ⟪A x, x⟫` is self-concordant on
the whole space with constant zero. Its Hessian is the constant operator `A`, and the
quadratic restriction to each affine line has vanishing third derivative. -/
#check (@_root_.ConvexAnalysis.quadraticAffineObjective_isSelfConcordantOnWith_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (α : ℝ) (a : E) (A : E →L[ℝ] E), A.IsPositive →
    ConvexAnalysis.IsSelfConcordantOnWith (Set.univ : Set E) 0 (quadraticAffineObjective α a A))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A positive bounded operator gives a quadratic-affine objective that is self-concordant
with constant zero on the whole space in the line-derivative formulation. -/
theorem quadraticAffineObjective_isSelfConcordantOnWith_zero
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsSelfConcordantOnWith (Set.univ : Set E) 0 (quadraticAffineObjective α a A) :=
  IsSelfConcordantOnWith.iff_canonical.mpr
    (ConvexAnalysis.quadraticAffineObjective_isSelfConcordantOnWith_zero α a A hA)
