/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_3
import ReasLib.Analysis.Normed.Operator.SignedRowStack

open scoped BigOperators

universe u v

/- The signed stack `Â[a]` uses the same row data as the max-absolute-value optimization
objective. Its coordinates are the functionals `aᵢ` and `-aᵢ` on the two copies of the finite index
type. -/
#check (_root_.ContinuousLinearMap.signedRowStack :
  ∀ {ι : Type v} [Fintype ι] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (ι → StrongDual ℝ E) → E →L[ℝ] PiLp 1 (fun _ : ι ⊕ ι ↦ ℝ))

/- The finite ℓ¹ norm at `x` counts each absolute row evaluation twice. -/
#check (_root_.ContinuousLinearMap.signedRowStack_norm_apply :
  ∀ {ι : Type v} [Fintype ι] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → StrongDual ℝ E) (x : E),
    ‖_root_.ContinuousLinearMap.signedRowStack a x‖ = 2 * ∑ j, |a j x|)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_21.lean
The operator norm of `Â[a]` is twice the supremum of the sum of the absolute row evaluations
over the unit sphere. -/
#check (_root_.ContinuousLinearMap.signedRowStack_opNorm_eq :
  ∀ {ι : Type v} [Fintype ι] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → StrongDual ℝ E),
    ‖_root_.ContinuousLinearMap.signedRowStack a‖ =
      2 * sSup ((fun x : E ↦ ∑ j, |a j x|) '' Metric.sphere (0 : E) 1))

/- For a nonempty row family, the operator norm is bounded below by twice the largest row norm
and above by twice the sum of the row norms. -/
#check (_root_.ContinuousLinearMap.signedRowStack_opNorm_bounds :
  ∀ {ι : Type v} [Fintype ι] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → StrongDual ℝ E) [Nonempty ι],
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ‖a j‖) ≤
        ‖_root_.ContinuousLinearMap.signedRowStack a‖ ∧
      ‖_root_.ContinuousLinearMap.signedRowStack a‖ ≤ 2 * ∑ j, ‖a j‖)
