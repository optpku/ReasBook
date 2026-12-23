/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_23
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import ReasLib.Analysis.Convex.MaxInnerSmoothing

open scoped BigOperators SupportFunction

universe u v

/- The support function of a finite range, written `ξ[Set.range a]`, is evaluated by the
maximum inner-product score. The unshifted smoothing applies `η μ` to the same scores and
uses the cardinality of the finite index type, including repeated vectors, in its error bound.
Reindexing the scores along an equivalence with `Fin n` preserves both evaluations. -/

section

variable {ι : Type u} [Fintype ι]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.smoothMaxInnerApproximation : (ι → E) → {μ : ℝ // 0 < μ} → E → ℝ)

#check (_root_.smoothMaxInnerApproximation_def :
  ∀ (a : ι → E) (μ : {μ : ℝ // 0 < μ}),
    smoothMaxInnerApproximation a μ =
      fun x ↦ η μ (WithLp.toLp 2 fun i ↦ inner ℝ (a i) x))

#check (_root_.smoothMaxInnerApproximation_apply :
  ∀ (a : ι → E) (μ : {μ : ℝ // 0 < μ}) (x : E),
    smoothMaxInnerApproximation a μ x =
      (μ : ℝ) * Real.log (∑ i : ι, Real.exp (inner ℝ (a i) x / (μ : ℝ))))

end

#check (_root_.SupportFunction.support_function_primal_range_toReal_eq_sup_inner :
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ι → E) (x : E),
    (ξ[Set.range a] x).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ inner ℝ (a i) x))

#check (_root_.SupportFunction.support_function_primal_range_toReal_eq_coordinateMaximum_scores :
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] (e : ι ≃ Fin n) (a : ι → E) (x : E),
    (ξ[Set.range a] x).toReal =
      coordinateMaximum (WithLp.toLp 2 fun j : Fin n ↦ inner ℝ (a (e.symm j)) x))

#check (_root_.smoothMaxInnerApproximation_eq_eta_reindexed_scores :
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (e : ι ≃ Fin n) (a : ι → E) (μ : {μ : ℝ // 0 < μ}) (x : E),
    smoothMaxInnerApproximation a μ x =
      η μ (WithLp.toLp 2 fun j : Fin n ↦ inner ℝ (a (e.symm j)) x))

#check (_root_.eta_centeredByCoordinateMaximum_bounds :
  ∀ {n : ℕ} [NeZero n] (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin n)),
    0 ≤ η μ (centeredByCoordinateMaximum u) ∧
      η μ (centeredByCoordinateMaximum u) ≤ (μ : ℝ) * Real.log (n : ℝ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_19.lean
For a finite nonempty family in a real inner-product space, the log-sum-exp smoothing with
positive parameter `μ` lies between the real support value and that value plus
`μ log (Fintype.card ι)` in every direction.

Proof sketch: let `M = (ξ[Set.range a] x).toReal`, equivalently
`M = max_i ⟪aᵢ, x⟫`. Every summand `exp (⟪aᵢ, x⟫ / μ)` is at most `exp (M / μ)`, so the whole
sum is at most `Fintype.card ι * exp (M / μ)`, which gives the upper bound after applying
`μ * log`. Since the finite maximum is attained, one summand is exactly `exp (M / μ)`, so the
sum is at least that term, yielding the lower bound.
-/
#check (_root_.SupportFunction.support_function_primal_range_toReal_smoothing_bounds :
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (μ : {μ : ℝ // 0 < μ}) (x : E),
    (ξ[Set.range a] x).toReal ≤ smoothMaxInnerApproximation a μ x ∧
      smoothMaxInnerApproximation a μ x ≤
        (ξ[Set.range a] x).toReal + (μ : ℝ) * Real.log (Fintype.card ι))
