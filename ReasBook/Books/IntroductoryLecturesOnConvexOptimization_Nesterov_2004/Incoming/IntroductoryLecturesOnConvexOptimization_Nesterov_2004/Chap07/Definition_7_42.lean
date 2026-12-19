/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_27
import ReasLib.Analysis.Convex.MaxInnerSmoothing

open scoped BigOperators RealInnerProductSpace

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_42.lean
Definition 7.42 smooths the finite maximum of inner products `x ↦ max_i ⟪a i, x⟫`.
For a nonempty finite family in a real inner-product space and a positive parameter `μ`,
it evaluates the Chapter 6 log-sum-exp potential `η μ` on the score vector
`WithLp.toLp 2 (fun i ↦ ⟪a i, x⟫)`. The formula works for arbitrary finite index types
and ambient real inner-product spaces. Proposition 7.21 uses this smoothing in its Hessian bound. -/
#check (_root_.smoothMaxInnerApproximation : ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
  (ι → E) → {μ : ℝ // 0 < μ} → E → ℝ)

/- The smoothing is the Chapter 6 potential evaluated on the inner-product scores. -/
#check (_root_.smoothMaxInnerApproximation_def : ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (μ : {μ : ℝ // 0 < μ}),
  smoothMaxInnerApproximation a μ =
    fun x ↦ η μ (WithLp.toLp 2 fun i ↦ ⟪a i, x⟫))

/- The coordinate formula for the potential gives the pointwise log-sum-exp formula. -/
#check (_root_.smoothMaxInnerApproximation_apply : ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (μ : {μ : ℝ // 0 < μ}) (x : E),
  smoothMaxInnerApproximation a μ x =
    (μ : ℝ) * Real.log (∑ i : ι, Real.exp (⟪a i, x⟫ / (μ : ℝ))))

/- The pointwise formula gives the textbook smoothing as a function equality. -/
#check (_root_.smoothMaxInnerApproximation_eq_logSumExp : ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (μ : {μ : ℝ // 0 < μ}),
  smoothMaxInnerApproximation a μ =
    fun x ↦ (μ : ℝ) * Real.log (∑ i : ι, Real.exp (⟪a i, x⟫ / (μ : ℝ))))
