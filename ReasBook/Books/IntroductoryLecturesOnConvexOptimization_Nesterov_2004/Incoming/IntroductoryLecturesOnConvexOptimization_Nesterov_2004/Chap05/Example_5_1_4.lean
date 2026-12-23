/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4

import ReasLib.Analysis.Convex.SelfConcordance.QuadraticBarrier

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_4.lean
Example 5.1.4. For a positive bounded operator `A` on a real Hilbert space, the barrier
`-log φ` is standard self-concordant on the positivity set of the concave affine-quadratic
potential `φ(x) = α + ⟪a, x⟫ - (1 / 2) ⟪A x, x⟫`. This positivity set is the strict
sublevel at zero of `f = quadraticAffineObjective (-α) (-a) A`, with slack `-f x = φ(x)`.

The positive Hessian of `f` makes its slack-normalized second directional derivative
`ω₂` nonnegative, and its third directional derivative vanishes. With `ω₁` the
gradient pairing of `f` divided by the slack, the squared barrier local norm is
`ω₁² + ω₂` and the barrier's third directional derivative is `2 ω₁³ + 3 ω₁ ω₂`.
The normalized cubic bound and the Hessian lower bound by the squared barrier gradient
pairing give the constant-one bound and convexity, respectively. -/
#check (@_root_.ConvexAnalysis.negLog_concaveQuadratic_isStandardSelfConcordantOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (α : ℝ) (a : E) (A : E →L[ℝ] E), A.IsPositive →
    ConvexAnalysis.IsStandardSelfConcordantOn
      {x : E | 0 < α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x}
      (fun x ↦ -Real.log (α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x)))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a positive bounded operator `A`, the logarithmic barrier of the concave
affine-quadratic potential is standard self-concordant on its positivity set in the
line-derivative formulation. -/
theorem logAffineQuadraticBarrier_isStandardSelfConcordantOn
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : A.IsPositive) :
    IsStandardSelfConcordantOn
      {x : E | 0 < α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x}
      (fun x ↦ -Real.log (α + inner ℝ a x - (1 / 2 : ℝ) * inner ℝ (A x) x)) :=
  IsSelfConcordantOnWith.iff_canonical.mpr
    (ConvexAnalysis.negLog_concaveQuadratic_isStandardSelfConcordantOn α a A hA)
