/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import ReasLib.Analysis.Calculus.Gradient.Affine

open scoped Gradient

universe u

#check (_root_.ContinuousAffineMap.gradient_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E →ᴬ[ℝ] ℝ),
    ∇ (f : E → ℝ) = fun _ : E ↦ (InnerProductSpace.toDual ℝ E).symm f.contLinear)

#check (_root_.ContinuousAffineMap.contDiff_one_and_gradient_lipschitz_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E →ᴬ[ℝ] ℝ),
    ContDiff ℝ 1 (f : E → ℝ) ∧ LipschitzWith 0 (∇ (f : E → ℝ)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_5_6.lean
Proposition 1.5.6: the affine function `x ↦ α + ⟪a, x⟫` belongs to the class `C^{1,1}_0`
of Definition 1.5.2. It is `C¹` and its gradient is globally `0`-Lipschitz. The theorem states
the real Hilbert-space form of the textbook result on `ℝⁿ`. -/
#check (_root_.contDiff_one_and_gradient_lipschitz_zero_const_add_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (α : ℝ) (a : E),
    ContDiff ℝ 1 (fun x : E ↦ α + inner ℝ a x) ∧
      LipschitzWith 0 (∇ (fun x : E ↦ α + inner ℝ a x)))
