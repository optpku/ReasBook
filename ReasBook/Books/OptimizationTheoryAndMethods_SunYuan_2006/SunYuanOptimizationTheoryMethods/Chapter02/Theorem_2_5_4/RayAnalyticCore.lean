/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- A gradient-vector witness for `f` at the ray point `x + t • d` differentiates the
line-search objective `α ↦ f (x + α • d)` with derivative `⟪g0, d⟫`. -/
theorem HasGradientVectorAt.deriv_lineSearchObjective_apply
    {x d g0 : E} {t : ℝ}
    (hGrad : HasGradientVectorAt f g0 (x + t • d)) :
    deriv (LineSearch.profile f x d) t = inner ℝ g0 d := by
  -- Differentiate the affine search ray and compose it with the recorded Fréchet derivative.
  change deriv (f ∘ fun s : ℝ ↦ x + s • d) t = inner ℝ g0 d
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDualMap_apply_apply] using
    (hGrad.hasFDerivAt.comp_hasDerivAt t hRay).deriv

/-- Helper for Chapter02 Theorem 2.5.4: differentiability of the line-search objective at the
base point makes the right secant quotient converge to the base directional derivative. -/
lemma lineSearchObjective_secantQuotient_tendsto_baseDeriv_right
    {x u : E}
    (hGrad : HasGradientVectorAt f (g x) x) :
    Tendsto
      (fun t : ℝ ↦ ((f (x + t • u) - f x) / t))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (inner ℝ (g x) u)) := by
  have hLine : HasDerivAt (LineSearch.profile f x u) (inner ℝ (g x) u) 0 := by
    -- Differentiate the scalar search profile directly at the base point `x`.
    change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • u) (inner ℝ (g x) u) 0
    have hRay : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
    have hGradAt :
        HasFDerivAt f (InnerProductSpace.toDualMap ℝ E (g x)) (x + (0 : ℝ) • u) := by
      simpa [zero_smul] using hGrad.hasFDerivAt
    simpa [InnerProductSpace.toDualMap_apply_apply, zero_smul] using
      hGradAt.comp_hasDerivAt 0 hRay
  -- Rewrite the generic slope limit into the chapter's secant-quotient normal form.
  simpa [LineSearch.profile_apply, LineSearch.profile_zero, div_eq_mul_inv, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using hLine.tendsto_slope_zero_right

/-- Helper for Chapter02 Theorem 2.5.4: if `x` carries the gradient vector `g0` and
`⟪g0, d⟫ < 0`, then the line-search objective strictly decreases along sufficiently small
positive steps in the direction `d`. -/
lemma gradientVectorNeg_inner_existsLocalDecrease_lineSearchObjective
    {x d g0 : E}
    (hGrad : HasGradientVectorAt f g0 x)
    (hneg : inner ℝ g0 d < 0) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ →
      LineSearch.profile f x d α < LineSearch.profile f x d 0 := by
  let φ : ℝ → ℝ := fun α ↦ LineSearch.profile f x d α - LineSearch.profile f x d 0
  have hLine : HasDerivAt (LineSearch.profile f x d) (inner ℝ g0 d) 0 := by
    -- Differentiate the search ray directly at the base point `x`.
    change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • d) (inner ℝ g0 d) 0
    have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hGradAt : HasFDerivAt f (InnerProductSpace.toDualMap ℝ E g0) (x + (0 : ℝ) • d) := by
      simpa [zero_smul] using hGrad.hasFDerivAt
    simpa [InnerProductSpace.toDualMap_apply_apply, zero_smul]
      using hGradAt.comp_hasDerivAt 0 hRay
  have hφ : HasDerivAt φ (inner ℝ g0 d) 0 := by
    simpa [φ] using hLine.sub_const (LineSearch.profile f x d 0)
  have hφ0 : φ 0 = 0 := by
    simp [φ, LineSearch.profile_zero]
  rcases exists_posInterval_lt_zero_of_hasDerivAt_neg_zero hφ hneg hφ0 with ⟨δ, hδ, hlt⟩
  refine ⟨δ, hδ, ?_⟩
  intro α hα hαδ
  -- Reinterpret the negativity of the scalar slice as strict objective decrease.
  simpa [φ, sub_lt_iff_lt_add] using hlt α hα hαδ

/-- Helper for Chapter02 Theorem 2.5.4: a positive real sequence converging to `0` also converges
to the right-neighborhood filter `𝓝[>] 0`. -/
lemma positiveAcceptedSteps_tendsto_nhdsGT_zero
    {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (nhds (0 : ℝ)))
    (hβ_pos : ∀ n : ℕ, 0 < β n) :
    Tendsto β atTop (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
  -- Record the usual convergence together with eventual positivity in the within-filter form.
  exact tendsto_nhdsWithin_iff.mpr ⟨hβ, Filter.Eventually.of_forall hβ_pos⟩

end Theorem254
