/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import ReasLib.Analysis.Convex.SelfConcordance.Quadratic

-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (α : ℝ) (a : E)

/- Example 5.1.1 lies in the Chapter 5 self-concordance domain.

Sampled owner-style declarations:
* `IsSelfConcordantOnWith`
* `quadraticAffineObjective`
* `quadraticAffineObjective_zero_operator`
* `quadraticAffineObjective_isSelfConcordantOnWith_zero`

Best owner abstraction:
* source-facing: the affine objective `x ↦ α + ⟪a, x⟫`
* core/canonical: `quadraticAffineObjective α a A`
* bridge/view: the specialization `A = 0`

Primitive data:
* the offset `α`
* the linear term `a`

Derived API:
* the affine self-concordance statement, obtained by specializing the chapter owner theorem to the
  zero quadratic part

This item adds no new mathematics beyond the chapter owner theorem
`quadraticAffineObjective_isSelfConcordantOnWith_zero`, so the file keeps only the specialization
check and does not introduce a parallel wrapper theorem. -/

#check
  (show IsSelfConcordantOnWith (Set.univ : Set E) 0 (fun x ↦ α + inner ℝ a x) from by
    simpa only [quadraticAffineObjective_zero_operator] using
      IsSelfConcordantOnWith.iff_canonical.symm.mp
        (ConvexAnalysis.quadraticAffineObjective_isSelfConcordantOnWith_zero
          α a (0 : E →L[ℝ] E) ContinuousLinearMap.isPositive_zero))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_1.lean
Example 5.1.1 is the zero-quadratic specialization of
`ConvexAnalysis.quadraticAffineObjective_isSelfConcordantOnWith_zero`. -/
#check (_root_.ConvexAnalysis.quadraticAffineObjective_isSelfConcordantOnWith_zero
  α a (0 : E →L[ℝ] E) ContinuousLinearMap.isPositive_zero :
  ConvexAnalysis.IsSelfConcordantOnWith (Set.univ : Set E) 0
    (quadraticAffineObjective α a (0 : E →L[ℝ] E)))
