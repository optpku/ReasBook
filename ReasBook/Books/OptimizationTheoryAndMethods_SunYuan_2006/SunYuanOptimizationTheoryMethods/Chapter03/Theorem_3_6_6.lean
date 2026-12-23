/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ForcingBound
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ResidualAsymptotics
import Mathlib.Topology.MetricSpace.Lipschitz

open Filter Asymptotics
open scoped Topology

section InexactNewtonMethod

variable {n : ℕ}

-- Semantic recall: the generic Chapter 3.6 owners `IsRegularZero` and
-- `IsInexactNewtonSequence` already live upstream on intrinsic normed-space declarations.
-- This file keeps the bounded-forcing and convergence-rate owners intrinsic, then specializes
-- the labeled source theorem to `ℝⁿ`.

/-- Helper for the Section 3.6 inexact-Newton convergence package: bounded forcing with `η < 1`
already gives
convergence of the inexact Newton iterates to the regular zero. -/
lemma tendstoOfForcingBounded
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      Tendsto x atTop (nhds xStar) := by
  let t : ℝ := (η + 1) / 2
  have hη_lt_t : η < t := by
    -- Choose the midpoint between `η` and `1` to apply Theorem 3.6.2.
    dsimp [t]
    linarith
  have ht_lt_one : t < 1 := by
    -- The midpoint still lies below `1`.
    dsimp [t]
    linarith
  rcases inexactNewton_converges_linearly F xStar η t h_regular hη_nonneg hη_lt_t ht_lt_one with
    ⟨ε0, hε0_pos, hconv⟩
  refine ⟨ε0 / 2, by positivity, ?_⟩
  intro x s r ηSeq hx0 h_inexact hη_bound
  have hx0_le : ‖x 0 - xStar‖ ≤ ε0 := by
    -- The strict small-ball hypothesis is strengthened to the closed-ball hypothesis required
    -- by the source-norm linear convergence theorem.
    have hx0_half : ‖x 0 - xStar‖ ≤ ε0 / 2 := le_of_lt hx0
    linarith
  -- The source-norm convergence package already records the ambient `Tendsto` field.
  exact (hconv x s r ηSeq hx0_le h_inexact hη_bound.le).tendsto

/-- Helper for the Section 3.6 inexact-Newton convergence package: the near-root function/error
norm comparison from
Lemma 3.6.3 becomes an eventual bound along any sequence converging to the regular zero. -/
lemma regularZero_eventuallyFunctionNormBounds
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (nhds xStar)) :
    let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
    let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
    ∀ᶠ k in atTop,
      (1 / α) * ‖x k - xStar‖ ≤ ‖F (x k)‖ ∧
        ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
  let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
  let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
  rcases
      (show ∃ δ > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin n)⦄, ‖y - xStar‖ < δ →
        (1 / α) * ‖y - xStar‖ ≤ ‖F y‖ ∧ ‖F y‖ ≤ α * ‖y - xStar‖ by
          simpa [β, α] using
            norm_image_bounds_near_root_of_invertible_fderiv F xStar h_regular) with
    ⟨δ, hδ, hδbound⟩
  have hxBall : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar δ := by
    -- Convergence to `xStar` eventually places the iterates inside the comparison ball.
    exact hx.eventually (Metric.ball_mem_nhds xStar hδ)
  filter_upwards [hxBall] with k hk
  have hkNorm : ‖x k - xStar‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hk
  -- Inside the small ball, Lemma 3.6.3 gives the two-sided comparison directly.
  exact hδbound hkNorm

/-- Helper for the Section 3.6 inexact-Newton convergence package: along a sequence converging to
a regular zero, the
function-value norm is eventually bounded by a constant multiple of the source norm induced by
`fderiv ℝ F xStar`. -/
lemma regularZero_functionNorm_isBigO_sourceNorm_of_tendsto
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (nhds xStar)) :
    ((fun k ↦ ‖F (x k)‖) =O[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) := by
  let A := fderiv ℝ F xStar
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hα_nonneg : 0 ≤ α := by
    -- Both competitors in the defining `max` are nonnegative.
    positivity
  have hμ_nonneg : 0 ≤ μ := by
    -- The source/ambient comparison constant is an operator norm maximum.
    dsimp [μ]
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hcomparison :
      ∀ᶠ k in atTop,
        (1 / α) * ‖x k - xStar‖ ≤ ‖F (x k)‖ ∧
          ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
    simpa [A, α, β] using regularZero_eventuallyFunctionNormBounds F xStar h_regular hx
  refine IsBigO.of_bound (α * μ) ?_
  filter_upwards [hcomparison] with k hk
  have hkAmbient :
      ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
    -- The global source/ambient comparison from Theorem 3.6.2 controls the current error.
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar h_regular (x k - xStar)
  have hkBound :
      ‖F (x k)‖ ≤ (α * μ) * ‖A (x k - xStar)‖ := by
    calc
      ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := hk.2
      _ ≤ α * (μ * ‖A (x k - xStar)‖) := by
        gcongr
      _ = (α * μ) * ‖A (x k - xStar)‖ := by ring
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] using hkBound

/-- Helper for the Section 3.6 inexact-Newton convergence package: once the local Chapter 3.6.2
estimates hold at `x k`,
the next source-norm error is controlled by the explicit residual term plus a drift term
proportional to the current source norm. -/
lemma inexactNewton_sourceNorm_step_bound_by_residual
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (x s r : ℕ → EuclideanSpace ℝ (Fin n)) (ηSeq : ℕ → ℝ) (k : ℕ)
    (h_regular : IsRegularZero F xStar)
    (hγ_nonneg : 0 ≤ γ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (h_local :
      (fderiv ℝ F (x k)).IsInvertible ∧
      ‖fderiv ℝ F (x k) - fderiv ℝ F xStar‖ ≤ γ ∧
      ‖(fderiv ℝ F (x k)).inverse - (fderiv ℝ F xStar).inverse‖ ≤ γ ∧
      ‖F (x k) - F xStar - fderiv ℝ F xStar (x k - xStar)‖ ≤ γ * ‖x k - xStar‖)
    (hambient :
      ‖x k - xStar‖ ≤
        max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ *
          ‖fderiv ℝ F xStar (x k - xStar)‖) :
    ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖ ≤
      (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) * ‖r k‖ +
        ((1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
          (2 * max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ)) *
          ‖fderiv ℝ F xStar (x k - xStar)‖ := by
  let A := fderiv ℝ F xStar
  let B := fderiv ℝ F (x k)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  let e : EuclideanSpace ℝ (Fin n) := x k - xStar
  let z : EuclideanSpace ℝ (Fin n) := r k + (B - A) e - (F (x k) - F xStar - A e)
  have hμ_nonneg : 0 ≤ μ := by
    -- The comparison constant is again a maximum of operator norms.
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hAinv : A.IsInvertible := h_regular.2.2
  have hBinv : B.IsInvertible := h_local.1
  have h_root : F xStar = 0 := h_regular.1
  have hstep :
      x (k + 1) - xStar = B.inverse z := by
    -- Rewrite the next error through the exact bracket identity from Theorem 3.6.2.
    have hbracket : B (x (k + 1) - xStar) = z := by
      simpa [A, B, e, z] using
        inexact_newton_step_bracket_identity F xStar x s r ηSeq k h_root h_inexact
    have hstep' : B.inverse (B (x (k + 1) - xStar)) = B.inverse z := congrArg B.inverse hbracket
    simpa [hBinv.inverse_apply_self] using hstep'
  have hremainder :
      ‖F (x k) - F xStar - A e‖ ≤ γ * ‖e‖ := by
    -- The fourth local estimate is exactly the remainder term needed in the bracket bound.
    simpa [A, e] using h_local.2.2.2
  have hderivTerm :
      ‖(B - A) e‖ ≤ γ * ‖e‖ := by
    -- The derivative drift is controlled by the operator-norm perturbation estimate.
    calc
      ‖(B - A) e‖ ≤ ‖B - A‖ * ‖e‖ := (B - A).le_opNorm e
      _ ≤ γ * ‖e‖ := by
        gcongr
        exact h_local.2.1
  have hzTriangle :
      ‖z‖ ≤ ‖r k‖ + ‖(B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
    -- Split the bracket into the residual, derivative-drift, and remainder pieces.
    have hz₁ :
        ‖z‖ ≤ ‖r k + (B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
      simpa [z] using norm_sub_le (r k + (B - A) e) (F (x k) - F xStar - A e)
    have hz₂ :
        ‖r k + (B - A) e‖ ≤ ‖r k‖ + ‖(B - A) e‖ := norm_add_le _ _
    linarith
  have hzRaw :
      ‖z‖ ≤ ‖r k‖ + γ * ‖e‖ + γ * ‖e‖ := by
    -- Insert the local derivative and remainder controls into the triangle estimate.
    nlinarith [hzTriangle, hderivTerm, hremainder]
  have hγAmbient :
      γ * ‖e‖ ≤ γ * (μ * ‖A e‖) :=
    mul_le_mul_of_nonneg_left hambient hγ_nonneg
  have hzBound :
      ‖z‖ ≤ ‖r k‖ + (2 * μ * γ) * ‖A e‖ := by
    -- Convert the two ambient-error terms into source-norm terms.
    calc
      ‖z‖ ≤ ‖r k‖ + γ * ‖e‖ + γ * ‖e‖ := hzRaw
      _ ≤ ‖r k‖ + γ * (μ * ‖A e‖) + γ * (μ * ‖A e‖) := by
        nlinarith [hγAmbient]
      _ = ‖r k‖ + (2 * μ * γ) * ‖A e‖ := by ring
  have hprefactor :
      ‖A (B.inverse z)‖ ≤ (1 + μ * γ) * ‖z‖ :=
    source_inverse_prefactor_bound A B μ γ hAinv rfl hγ_nonneg h_local.2.2.1 z
  have hpref_nonneg : 0 ≤ 1 + μ * γ := by
    nlinarith
  -- Apply the prefactor bound and the explicit bracket estimate.
  calc
    ‖A (x (k + 1) - xStar)‖ = ‖A (B.inverse z)‖ := by
      rw [hstep]
    _ ≤ (1 + μ * γ) * ‖z‖ := hprefactor
    _ ≤ (1 + μ * γ) * (‖r k‖ + (2 * μ * γ) * ‖A e‖) := by
      exact mul_le_mul_of_nonneg_left hzBound hpref_nonneg
    _ = (1 + μ * γ) * ‖r k‖ + ((1 + μ * γ) * (2 * μ * γ)) * ‖A e‖ := by
      ring
    _ = (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) * ‖r k‖ +
          ((1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
            (2 * max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ)) *
            ‖fderiv ℝ F xStar (x k - xStar)‖ := by
      simp [A, μ, e]

/-- Helper for the Section 3.6 inexact-Newton convergence package: a residual that is little-`o`
of the source norm forces
the next source-norm error to be little-`o` of the current source-norm error. -/
lemma inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    {x s r : ℕ → EuclideanSpace ℝ (Fin n)} {ηSeq : ℕ → ℝ}
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hx : Tendsto x atTop (nhds xStar))
    (hres : (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) :
    (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
      fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hμ_nonneg : 0 ≤ μ := by
    -- The source/ambient comparison constant is nonnegative.
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  refine IsLittleO.of_bound ?_
  intro c hc
  let γ : ℝ := min 1 (c / (4 * (μ + 1) ^ (2 : ℕ)))
  have hμ_add_one_pos : 0 < μ + 1 := by
    linarith
  have hden_pos : 0 < 4 * (μ + 1) ^ (2 : ℕ) := by
    positivity
  have hratio_pos : 0 < c / (4 * (μ + 1) ^ (2 : ℕ)) := by
    exact div_pos hc hden_pos
  have hγ_pos : 0 < γ := by
    -- Choose a positive `γ` small enough that the drift coefficient is below `c / 2`.
    dsimp [γ]
    exact lt_min zero_lt_one hratio_pos
  have hγ_nonneg : 0 ≤ γ := le_of_lt hγ_pos
  have hγ_le_one : γ ≤ 1 := by
    dsimp [γ]
    exact min_le_left _ _
  have hγ_le_ratio : γ ≤ c / (4 * (μ + 1) ^ (2 : ℕ)) := by
    dsimp [γ]
    exact min_le_right _ _
  have hdriftCoeff :
      (1 + μ * γ) * (2 * μ * γ) ≤ c / 2 := by
    have hleft :
        (1 + μ * γ) * (2 * μ * γ) ≤ (1 + μ) * (2 * μ * γ) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hγ_le_one hμ_nonneg
    have hmid :
        (1 + μ) * (2 * μ * γ) ≤ 2 * (μ + 1) ^ (2 : ℕ) * γ := by
      have hpoly : μ * (μ + 1) ≤ (μ + 1) ^ (2 : ℕ) := by
        nlinarith
      nlinarith
    have hright :
        2 * (μ + 1) ^ (2 : ℕ) * γ ≤ c / 2 := by
      have hmul :
          (2 * (μ + 1) ^ (2 : ℕ)) * γ ≤
            (2 * (μ + 1) ^ (2 : ℕ)) * (c / (4 * (μ + 1) ^ (2 : ℕ))) := by
        exact mul_le_mul_of_nonneg_left hγ_le_ratio (by positivity)
      have hrewrite :
          (2 * (μ + 1) ^ (2 : ℕ)) * (c / (4 * (μ + 1) ^ (2 : ℕ))) = c / 2 := by
        field_simp [hμ_add_one_pos.ne']
        ring
      exact hrewrite ▸ hmul
    exact le_trans hleft (le_trans hmid hright)
  rcases regular_zero_local_gamma_estimates F xStar γ h_regular hγ_pos with
    ⟨δ, hδ, hlocal⟩
  have hxBall : ∀ᶠ k in atTop, ‖x k - xStar‖ < δ := by
    -- Convergence to the root eventually places every iterate inside the local `γ`-ball.
    exact hx.eventually (Metric.ball_mem_nhds xStar hδ)
  have hresSmall :
      ∀ᶠ k in atTop,
        ‖r k‖ ≤ (c / (2 * (1 + μ * γ))) * ‖A (x k - xStar)‖ := by
    have hscale_pos : 0 < c / (2 * (1 + μ * γ)) := by
      have hden : 0 < 2 * (1 + μ * γ) := by
        nlinarith
      exact div_pos hc hden
    -- Ask the little-`o` residual bound for the precise `c / (2 * (1 + μγ))` tolerance.
    simpa [A] using hres.def hscale_pos
  filter_upwards [hxBall, hresSmall] with k hkBall hkRes
  have hkAmbient :
      ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
    -- The ambient error is controlled by the source norm at every iterate.
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar h_regular (x k - xStar)
  have hkStep :
      ‖A (x (k + 1) - xStar)‖ ≤
        (1 + μ * γ) * ‖r k‖ +
          ((1 + μ * γ) * (2 * μ * γ)) * ‖A (x k - xStar)‖ := by
    -- Feed the local `γ`-ball estimates into the explicit residual-plus-drift step bound.
    simpa [A, μ] using
      inexactNewton_sourceNorm_step_bound_by_residual F xStar γ x s r ηSeq k h_regular
        hγ_nonneg h_inexact (hlocal hkBall) hkAmbient
  have hkResidual :
      (1 + μ * γ) * ‖r k‖ ≤ (c / 2) * ‖A (x k - xStar)‖ := by
    have hpref_nonneg : 0 ≤ 1 + μ * γ := by
      nlinarith
    have hmul :=
      mul_le_mul_of_nonneg_left hkRes hpref_nonneg
    have hrewrite :
        (1 + μ * γ) * (c / (2 * (1 + μ * γ)) * ‖A (x k - xStar)‖) =
          (c / 2) * ‖A (x k - xStar)‖ := by
      field_simp
    exact hrewrite ▸ hmul
  have hkDrift :
      ((1 + μ * γ) * (2 * μ * γ)) * ‖A (x k - xStar)‖ ≤
        (c / 2) * ‖A (x k - xStar)‖ := by
    exact mul_le_mul_of_nonneg_right hdriftCoeff (norm_nonneg _)
  -- The residual and drift contributions each consume half of the target tolerance `c`.
  have hkFinal :
      ‖A (x (k + 1) - xStar)‖ ≤ c * ‖A (x k - xStar)‖ := by
    calc
      ‖A (x (k + 1) - xStar)‖ ≤
          (1 + μ * γ) * ‖r k‖ +
            ((1 + μ * γ) * (2 * μ * γ)) * ‖A (x k - xStar)‖ := hkStep
      _ ≤ (c / 2) * ‖A (x k - xStar)‖ + (c / 2) * ‖A (x k - xStar)‖ := by
        gcongr
      _ = c * ‖A (x k - xStar)‖ := by ring
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] using hkFinal

/-- Helper for the Section 3.6 inexact-Newton convergence package: source-norm superlinearity
transports to the ambient
Euclidean norm using the global source/ambient comparison at the regular zero. -/
lemma regularZero_ambient_isLittleO_of_sourceNorm_isLittleO
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hsource :
      (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) :
    (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hnextBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop]
        fun k ↦ ‖A (x (k + 1) - xStar)‖ := by
    -- The ambient next-step error is bounded by the source norm of the same error.
    refine IsBigO.of_bound μ <| Filter.Eventually.of_forall ?_
    intro k
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar h_regular
      (x (k + 1) - xStar)
  have hcurrBigO :
      (fun k ↦ ‖A (x k - xStar)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- The source norm is bounded above by the ambient norm at the root derivative.
    refine IsBigO.of_bound μ <| Filter.Eventually.of_forall ?_
    intro k
    simpa [A, μ] using (source_norm_equiv_of_regular_zero F xStar h_regular (x k - xStar)).2
  exact (hnextBigO.trans_isLittleO hsource).trans_isBigO hcurrBigO

/-- Helper for the Section 3.6 inexact-Newton convergence package: package the Lemma 3.6.3
comparison constant used in the
book proof after `(3.6.33)`. With this choice, the proof-side linear-closeout hypothesis is the
smallness condition `regularZeroComparisonConstant F xStar * η < 1`. -/
noncomputable def regularZeroComparisonConstant
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
  let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
  α ^ (2 : ℕ)

/-- Helper for Chapter03 Theorem 3.6.6: the source/ambient comparison constant `μ` from
Theorem 3.6.2 is bounded by the near-root comparison constant `α` from Lemma 3.6.3. -/
lemma sourceNormConstant_le_regularZeroComparisonBase
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    let A := fderiv ℝ F xStar
    let β : ℝ := ‖A.inverse‖
    let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
    let μ : ℝ := max ‖A‖ ‖A.inverse‖
    μ ≤ α := by
  let A := fderiv ℝ F xStar
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hβ_nonneg : 0 ≤ β := by
    -- The inverse norm is nonnegative by definition.
    dsimp [β]
    exact norm_nonneg _
  have hhalf_nonneg : 0 ≤ 1 / (2 * β) := by
    positivity
  have hA_le : ‖A‖ ≤ α := by
    -- The first competitor in `α` dominates `‖A‖`.
    calc
      ‖A‖ ≤ ‖A‖ + 1 / (2 * β) := by linarith
      _ ≤ α := le_max_left _ _
  have hβ_le : ‖A.inverse‖ ≤ α := by
    -- The second competitor in `α` dominates `‖A.inverse‖`.
    calc
      ‖A.inverse‖ ≤ 2 * β := by
        dsimp [β]
        nlinarith
      _ ≤ α := le_max_right _ _
  -- Taking the maximum preserves these two one-sided bounds.
  exact max_le hA_le hβ_le

/-- Helper for Chapter03 Theorem 3.6.6: the smallness hypothesis
`regularZeroComparisonConstant F xStar * η < 1` lets one choose a source-norm contraction factor
`t` with `η < t < 1` and `μ² * t < 1`. -/
lemma existsSourceContractionFactorOfForcingSmall
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1)
    (hη_small : regularZeroComparisonConstant F xStar * η < 1) :
    ∃ t, η < t ∧ t < 1 ∧
      (max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖) ^ (2 : ℕ) * t < 1 := by
  let A := fderiv ℝ F xStar
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hα_nonneg : 0 ≤ α := by
    -- Both competitors in the defining `max` are nonnegative.
    positivity
  have hμ_nonneg : 0 ≤ μ := by
    -- The source/ambient comparison constant is a maximum of two norms.
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hμ_le_α : μ ≤ α := by
    -- Compare the Chapter 3.6.2 and Lemma 3.6.3 constants once.
    simpa [A, β, α, μ] using sourceNormConstant_le_regularZeroComparisonBase F xStar
  have hμ_sq_le_α_sq : μ ^ (2 : ℕ) ≤ α ^ (2 : ℕ) := by
    nlinarith
  have hα_small : α ^ (2 : ℕ) * η < 1 := by
    -- Expand the statement-side comparison constant to expose the scalar inequality.
    simpa [regularZeroComparisonConstant, A, β, α] using hη_small
  have hμ_small : μ ^ (2 : ℕ) * η < 1 := by
    have hmul :
        μ ^ (2 : ℕ) * η ≤ α ^ (2 : ℕ) * η :=
      mul_le_mul_of_nonneg_right hμ_sq_le_α_sq hη_nonneg
    exact lt_of_le_of_lt hmul hα_small
  by_cases hμ_zero : μ = 0
  · let t : ℝ := (η + 1) / 2
    have hη_lt_t : η < t := by
      -- The midpoint between `η` and `1` still lies strictly above `η`.
      dsimp [t]
      linarith
    have ht_lt_one : t < 1 := by
      -- The same midpoint remains below `1`.
      dsimp [t]
      linarith
    refine ⟨t, hη_lt_t, ht_lt_one, ?_⟩
    -- When `μ = 0`, the `μ² * t < 1` requirement is automatic.
    have hμ_expr_zero :
        max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ = 0 := by
      simpa [A, μ] using hμ_zero
    simp [t, hμ_expr_zero]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ_zero)
    have hμ_sq_pos : 0 < μ ^ (2 : ℕ) := by
      nlinarith
    let u : ℝ := min 1 (1 / μ ^ (2 : ℕ))
    have hη_lt_u : η < u := by
      have hη_lt_inv : η < 1 / μ ^ (2 : ℕ) := by
        exact (lt_div_iff₀ hμ_sq_pos).2 (by simpa [mul_comm] using hμ_small)
      exact lt_min hη_lt_one hη_lt_inv
    let t : ℝ := (η + u) / 2
    have hη_lt_t : η < t := by
      -- The midpoint between `η` and `u` lies strictly above `η`.
      dsimp [t]
      linarith
    have ht_lt_u : t < u := by
      -- The midpoint also lies strictly below `u`.
      dsimp [t]
      linarith
    have ht_lt_one : t < 1 := by
      -- Since `u ≤ 1`, the midpoint stays below `1`.
      exact lt_of_lt_of_le ht_lt_u (min_le_left _ _)
    have hμt_lt_one : μ ^ (2 : ℕ) * t < 1 := by
      have ht_lt_inv : t < 1 / μ ^ (2 : ℕ) :=
        lt_of_lt_of_le ht_lt_u (min_le_right _ _)
      have htmp : t * μ ^ (2 : ℕ) < 1 := (lt_div_iff₀ hμ_sq_pos).1 ht_lt_inv
      simpa [mul_comm] using htmp
    exact ⟨t, hη_lt_t, ht_lt_one, hμt_lt_one⟩

/-- Helper for Chapter03 Theorem 3.6.6: a global source-norm contraction with `μ² * t < 1`
packages into the ambient eventual-linear convergence owner. -/
lemma hasEventuallyLinearConvergenceTo_of_sourceLinear
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h_regular : IsRegularZero F xStar)
    (ht_nonneg : 0 ≤ t)
    (hlin : InexactNewtonLinearConvergence F xStar t x)
    (hsmall :
      (max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖) ^ (2 : ℕ) * t < 1) :
    HasEventuallyLinearConvergenceTo x xStar := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  let c : ℝ := (μ ^ (2 : ℕ) * t + 1) / 2
  have hμ_nonneg : 0 ≤ μ := by
    -- The comparison constant is again a maximum of operator norms.
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by
    -- Take the midpoint between the source-derived factor `μ² t` and `1`.
    dsimp [c]
    constructor
    · nlinarith [sq_nonneg μ]
    · nlinarith
  have hμ_sq_t_le_c : μ ^ (2 : ℕ) * t ≤ c := by
    -- The midpoint dominates its left endpoint.
    dsimp [c]
    nlinarith [sq_nonneg μ]
  refine ⟨hlin.tendsto, ?_⟩
  refine ⟨c, hc_mem, Filter.Eventually.of_forall ?_⟩
  intro k
  have hnextAmbient :
      ‖x (k + 1) - xStar‖ ≤ μ * ‖A (x (k + 1) - xStar)‖ := by
    -- Convert the next-step source norm back to the ambient norm.
    simpa [A, μ] using
      ambient_norm_le_source_norm_of_regular_zero F xStar h_regular (x (k + 1) - xStar)
  have hcurrSource :
      ‖A (x k - xStar)‖ ≤ μ * ‖x k - xStar‖ := by
    -- The source norm of the current error is bounded by the same comparison constant.
    simpa [A, μ] using (source_norm_equiv_of_regular_zero F xStar h_regular (x k - xStar)).2
  have hμt_nonneg : 0 ≤ μ * t := by
    nlinarith
  -- Chain the ambient/source comparisons through the source-norm contraction.
  calc
    ‖x (k + 1) - xStar‖ ≤ μ * ‖A (x (k + 1) - xStar)‖ := hnextAmbient
    _ ≤ μ * (t * ‖A (x k - xStar)‖) := by
      gcongr
      exact hlin.linearRate k
    _ = (μ * t) * ‖A (x k - xStar)‖ := by ring
    _ ≤ (μ * t) * (μ * ‖x k - xStar‖) := by
      gcongr
    _ = (μ ^ (2 : ℕ) * t) * ‖x k - xStar‖ := by
      ring
    _ ≤ c * ‖x k - xStar‖ := by
      gcongr

/-- Helper for Chapter03 Theorem 3.6.6: if the forcing sequence tends to `0`, then the residual
norm is little-`o` of the source norm induced by `fderiv ℝ F xStar`. -/
lemma inexactNewtonResidualIsLittleO_sourceNorm_ofForcingTendstoZero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    {x s r : ℕ → EuclideanSpace ℝ (Fin n)} {ηSeq : ℕ → ℝ} {η : ℝ}
    (h_regular : IsRegularZero F xStar)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hη_bound : HasInexactNewtonForcingBound ηSeq η)
    (hx : Tendsto x atTop (nhds xStar))
    (hη_zero : Tendsto ηSeq atTop (nhds 0)) :
    (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ := by
  have hηSeq_isLittleO :
      (fun k ↦ ηSeq k) =o[atTop] fun _ ↦ (1 : ℝ) := by
    -- Scalar convergence to `0` is the same as little-`o` of the constant `1`.
    rw [isLittleO_one_iff ℝ]
    simpa using hη_zero
  have h_forcing_mul_isLittleO :
      (fun k ↦ ηSeq k * ‖F (x k)‖) =o[atTop] fun k ↦ ‖F (x k)‖ := by
    -- Multiply the vanishing forcing factor by the ambient function-value norm.
    simpa using
      hηSeq_isLittleO.mul_isBigO (isBigO_refl (fun k ↦ ‖F (x k)‖) atTop)
  have hresFunction :
      (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖ := by
    -- The residual bound is `O(ηSeq k * ‖F (x k)‖)`, so the forcing decay makes it little-`o`.
    exact
      (h_inexact.residual_isBigO hη_bound.nonneg).trans_isLittleO h_forcing_mul_isLittleO
  -- Transport the function-value little-`o` estimate through the eventual function/source bound.
  exact hresFunction.trans_isBigO
    (regularZero_functionNorm_isBigO_sourceNorm_of_tendsto F xStar h_regular hx)

/-- Chapter03 Theorem 3.6.6 (1) / sun_yuan_otm_ch03_theorem_3_6_6_0189: under the regular-zero
and bounded-forcing hypotheses, if additionally
`regularZeroComparisonConstant F xStar * η < 1`, then every sufficiently near inexact Newton
sequence converges to `xStar` with eventual linear rate. -/
theorem inexactNewton_tendsto_root_and_eventually_linear_of_forcing_bounded
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1)
    (hη_small : regularZeroComparisonConstant F xStar * η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      HasEventuallyLinearConvergenceTo x xStar := by
  rcases existsSourceContractionFactorOfForcingSmall F xStar η hη_nonneg hη_lt_one hη_small with
    ⟨t, hη_lt_t, ht_lt_one, hsmall⟩
  have ht_nonneg : 0 ≤ t := le_trans hη_nonneg (le_of_lt hη_lt_t)
  rcases inexactNewton_converges_linearly F xStar η t h_regular hη_nonneg hη_lt_t ht_lt_one with
    ⟨ε0, hε0_pos, hconv⟩
  refine ⟨ε0 / 2, by positivity, ?_⟩
  intro x s r ηSeq hx0 h_inexact hη_bound
  have hx0_le : ‖x 0 - xStar‖ ≤ ε0 := by
    -- The source theorem uses a closed-ball hypothesis, so shrink the radius once.
    have hx0_half : ‖x 0 - xStar‖ ≤ ε0 / 2 := le_of_lt hx0
    linarith
  have hlin :
      InexactNewtonLinearConvergence F xStar t x :=
    hconv x s r ηSeq hx0_le h_inexact hη_bound.le
  -- Package the source-norm linear theorem into the ambient eventual-linear convergence owner.
  exact hasEventuallyLinearConvergenceTo_of_sourceLinear
    F xStar t h_regular ht_nonneg hlin hsmall

/-- Helper for Chapter03 Theorem 3.6.6: clause (2) says that under the regular-zero
and bounded-forcing hypotheses, if additionally `ηSeq ⟶ 0`, then every sufficiently near
inexact Newton sequence converges to `xStar` superlinearly. -/
theorem inexactNewton_tendsto_root_and_superlinear_of_forcing_tendsto_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      Tendsto ηSeq atTop (nhds 0) →
      HasSuperlinearConvergenceTo x xStar := by
  rcases tendstoOfForcingBounded F xStar η h_regular hη_nonneg hη_lt_one with
    ⟨ε, hε_pos, hconv⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro x s r ηSeq hx0 h_inexact hη_bound hη_zero
  have hx : Tendsto x atTop (nhds xStar) :=
    hconv x s r ηSeq hx0 h_inexact hη_bound
  have hres :
      (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ :=
    inexactNewtonResidualIsLittleO_sourceNorm_ofForcingTendstoZero
      F xStar h_regular h_inexact hη_bound hx hη_zero
  have hsource :
      (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ :=
    inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO F xStar h_regular h_inexact hx hres
  refine ⟨hx, ?_⟩
  -- Transport the source-norm little-`o` estimate back to the ambient Euclidean norm.
  exact regularZero_ambient_isLittleO_of_sourceNorm_isLittleO F xStar h_regular hsource

/-- Helper for Chapter03 Theorem 3.6.6: if the residuals are `O(‖F (x k)‖²)` and `fderiv ℝ F`
is locally Lipschitz near the regular zero, then the next ambient error is `O(‖x k - xStar‖²)`. -/
lemma inexactNewtonAmbientNext_isBigO_errorSq_ofResidualFunctionSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    (h_lipschitz :
      ∃ r > 0, ∃ γ : NNReal,
        LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    {x s r : ℕ → EuclideanSpace ℝ (Fin n)} {ηSeq : ℕ → ℝ} {η : ℝ}
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (_hη_bound : HasInexactNewtonForcingBound ηSeq η)
    (hx : Tendsto x atTop (nhds xStar))
    (hres2 : (fun k ↦ ‖r k‖) =O[atTop] (fun k ↦ ‖F (x k)‖ ^ (2 : Nat))) :
    (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] (fun k ↦ ‖x k - xStar‖ ^ (2 : Nat)) := by
  let A := fderiv ℝ F xStar
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  rcases h_regular.2.1 with ⟨S, hS_nhds, hS_contDiff⟩
  rcases Metric.eventually_nhds_iff_ball.mp hS_nhds with ⟨ρdiff, hρdiff, hρdiff_mem⟩
  rcases h_lipschitz with ⟨rLip, hrLip, γnn, hLip⟩
  let ⟨Cr, hCr⟩ := hres2.bound
  rcases regular_zero_local_gamma_estimates F xStar 1 h_regular zero_lt_one with
    ⟨ρinv, hρinv, hInvLocal⟩
  let ρ : ℝ := min rLip (min ρdiff ρinv)
  let Cres : ℝ := max Cr 0 * α ^ (2 : ℕ)
  let Cz : ℝ := Cres + (((3 : ℝ) / 2) * (γnn : ℝ))
  let C : ℝ := (β + 1) * Cz
  have hρ_pos : 0 < ρ := by
    -- Work on one ball where differentiability, Lipschitz control, and inverse control all hold.
    dsimp [ρ]
    exact lt_min hrLip (lt_min hρdiff hρinv)
  have hρ_le_rLip : ρ ≤ rLip := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρ_le_ρdiff : ρ ≤ ρdiff := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_ρinv : ρ ≤ ρinv := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hDiffBall :
      DifferentiableOn ℝ F (Metric.ball xStar ρ) := by
    have hsubset : Metric.ball xStar ρ ⊆ S := by
      intro y hy
      exact hρdiff_mem y (Metric.ball_subset_ball hρ_le_ρdiff hy)
    -- Restrict the regular-zero `C¹` witness to the common working ball.
    exact (hS_contDiff.mono hsubset).differentiableOn_one
  have hLipBall :
      LipschitzOnWith γnn (fderiv ℝ F) (Metric.ball xStar ρ) :=
    hLip.mono (Metric.ball_subset_ball hρ_le_rLip)
  have hxStarBall : xStar ∈ Metric.ball xStar ρ := by
    -- The root is inside every positive-radius ball centered at itself.
    simpa [Metric.mem_ball, dist_eq_norm] using hρ_pos
  have hcomparison :
      ∀ᶠ k in atTop, ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
    -- Lemma 3.6.3 gives the needed function/error comparison eventually along the convergent orbit.
    filter_upwards [regularZero_eventuallyFunctionNormBounds F xStar h_regular hx] with k hk
    exact hk.2
  have hresErrorSq :
      ∀ᶠ k in atTop, ‖r k‖ ≤ Cres * ‖x k - xStar‖ ^ (2 : Nat) := by
    filter_upwards [hCr, hcomparison] with k hkRes hkComp
    have hkRes0 :
        ‖r k‖ ≤ Cr * ‖F (x k)‖ ^ (2 : Nat) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hkRes
    have hkRes' :
        ‖r k‖ ≤ max Cr 0 * ‖F (x k)‖ ^ (2 : Nat) := by
      calc
        ‖r k‖ ≤ Cr * ‖F (x k)‖ ^ (2 : Nat) := hkRes0
        _ ≤ max Cr 0 * ‖F (x k)‖ ^ (2 : Nat) := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
    have hkFsq :
        ‖F (x k)‖ ^ (2 : Nat) ≤ α ^ (2 : Nat) * ‖x k - xStar‖ ^ (2 : Nat) := by
      calc
        ‖F (x k)‖ ^ (2 : Nat) ≤ (α * ‖x k - xStar‖) ^ (2 : Nat) := by
          gcongr
        _ = α ^ (2 : Nat) * ‖x k - xStar‖ ^ (2 : Nat) := by
          ring
    -- Replace `‖F (x k)‖²` by the ambient-error square using the eventual comparison constant.
    calc
      ‖r k‖ ≤ max Cr 0 * ‖F (x k)‖ ^ (2 : Nat) := hkRes'
      _ ≤ max Cr 0 * (α ^ (2 : Nat) * ‖x k - xStar‖ ^ (2 : Nat)) := by
        gcongr
      _ = Cres * ‖x k - xStar‖ ^ (2 : Nat) := by
        dsimp [Cres]
        ring
  have hxBall : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ρ := by
    -- Convergence to `xStar` eventually puts the iterates inside the common working ball.
    exact hx.eventually (Metric.ball_mem_nhds xStar hρ_pos)
  refine IsBigO.of_bound C ?_
  filter_upwards [hxBall, hresErrorSq] with k hkBall hkRes
  let B := fderiv ℝ F (x k)
  let e : EuclideanSpace ℝ (Fin n) := x k - xStar
  let z : EuclideanSpace ℝ (Fin n) := r k + (B - A) e - (F (x k) - F xStar - A e)
  have hkNorm : ‖x k - xStar‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hkBall
  have hkInvLocal := hInvLocal (lt_of_lt_of_le hkNorm hρ_le_ρinv)
  have hkLip : x k ∈ Metric.ball xStar rLip :=
    Metric.ball_subset_ball hρ_le_rLip hkBall
  have hBinvNorm : ‖B.inverse‖ ≤ β + 1 := by
    -- The inverse derivative stays within distance `1` of `A.inverse` on the working ball.
    calc
      ‖B.inverse‖ = ‖(B.inverse - A.inverse) + A.inverse‖ := by
        congr 1
        abel
      _ ≤ ‖B.inverse - A.inverse‖ + ‖A.inverse‖ := norm_add_le _ _
      _ ≤ β + 1 := by
        dsimp [β]
        nlinarith [hkInvLocal.2.2.1]
  have hderivDiff :
      ‖B - A‖ ≤ (γnn : ℝ) * ‖e‖ := by
    have hxStarLip : xStar ∈ Metric.ball xStar rLip := by
      simpa [Metric.mem_ball, dist_eq_norm] using hrLip
    -- The Lipschitz hypothesis turns derivative drift into one extra factor of `‖x k - xStar‖`.
    calc
      ‖B - A‖ = dist (fderiv ℝ F (x k)) (fderiv ℝ F xStar) := by
        simp [A, B, dist_eq_norm]
      _ ≤ (γnn : ℝ) * dist (x k) xStar := hLip.dist_le_mul (x k) hkLip xStar hxStarLip
      _ = (γnn : ℝ) * ‖e‖ := by
        simp [e, dist_eq_norm, norm_sub_rev]
  have hDrift :
      ‖(B - A) e‖ ≤ (γnn : ℝ) * ‖e‖ ^ (2 : Nat) := by
    calc
      ‖(B - A) e‖ ≤ ‖B - A‖ * ‖e‖ := (B - A).le_opNorm e
      _ ≤ ((γnn : ℝ) * ‖e‖) * ‖e‖ := by
        gcongr
      _ = (γnn : ℝ) * ‖e‖ ^ (2 : Nat) := by
        rw [pow_two]
        ring
  have hkTaylor :
      ‖F (x k) - F xStar - A e‖ ≤ ((γnn : ℝ) / 2) * ‖e‖ ^ (2 : Nat) := by
    have hxkInBall : xStar + e ∈ Metric.ball xStar ρ := by
      simpa [e, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hkBall
    have hTaylor :=
      quadraticRemainderBoundAlongSegment_of_fderiv_lipschitzOn
        (Metric.ball xStar ρ) F xStar e γnn
        Metric.isOpen_ball (convex_ball xStar ρ) hxStarBall hDiffBall hLipBall hxkInBall
    -- Evaluate the quadratic remainder exactly at `x k = xStar + e`.
    simpa [A, e, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hTaylor
  have hzTriangle :
      ‖z‖ ≤ ‖r k‖ + ‖(B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
    -- Split the textbook bracket into residual, derivative-drift, and Taylor-remainder pieces.
    have hz₁ :
        ‖z‖ ≤ ‖r k + (B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
      simpa [z] using norm_sub_le (r k + (B - A) e) (F (x k) - F xStar - A e)
    have hz₂ :
        ‖r k + (B - A) e‖ ≤ ‖r k‖ + ‖(B - A) e‖ := norm_add_le _ _
    linarith
  have hzBound :
      ‖z‖ ≤ Cz * ‖e‖ ^ (2 : Nat) := by
    calc
      ‖z‖ ≤ ‖r k‖ + ‖(B - A) e‖ + ‖F (x k) - F xStar - A e‖ := hzTriangle
      _ ≤ Cres * ‖e‖ ^ (2 : Nat) +
            (γnn : ℝ) * ‖e‖ ^ (2 : Nat) +
            (((γnn : ℝ) / 2) * ‖e‖ ^ (2 : Nat)) := by
          gcongr
      _ = Cz * ‖e‖ ^ (2 : Nat) := by
        dsimp [Cz]
        ring
  have hstep :
      x (k + 1) - xStar = B.inverse z := by
    -- Rewrite the next error by applying the local inverse derivative to the textbook bracket.
    have hbracket : B (x (k + 1) - xStar) = z := by
      simpa [A, B, e, z] using
        inexact_newton_step_bracket_identity F xStar x s r ηSeq k h_regular.1 h_inexact
    have hleft :
        B.inverse (B (x (k + 1) - xStar)) = x (k + 1) - xStar := by
      rw [hkInvLocal.1.inverse_apply_self]
    calc
      x (k + 1) - xStar = B.inverse (B (x (k + 1) - xStar)) := hleft.symm
      _ = B.inverse z := congrArg B.inverse hbracket
  have hFinal :
      ‖x (k + 1) - xStar‖ ≤ C * ‖x k - xStar‖ ^ (2 : Nat) := by
    -- The local inverse bound and the quadratic bracket estimate close the ambient error bound.
    calc
      ‖x (k + 1) - xStar‖ = ‖B.inverse z‖ := by
        rw [hstep]
      _ ≤ ‖B.inverse‖ * ‖z‖ := B.inverse.le_opNorm z
      _ ≤ (β + 1) * ‖z‖ := by
        gcongr
      _ ≤ (β + 1) * (Cz * ‖e‖ ^ (2 : Nat)) := by
        gcongr
      _ = C * ‖x k - xStar‖ ^ (2 : Nat) := by
        dsimp [C, e]
        ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hFinal

/-- Helper for Chapter03 Theorem 3.6.6: clause (3) says that under the
regular-zero, local Lipschitz-derivative, and
bounded-forcing hypotheses, if additionally `ηSeq = O(‖F (x k)‖)`, then every sufficiently near
inexact Newton sequence converges to `xStar` quadratically. -/
theorem inexactNewton_tendsto_root_and_quadratic_of_forcing_isBigO
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (h_lipschitz :
      ∃ r > 0, ∃ γ : NNReal,
        LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      (ηSeq =O[atTop] fun k ↦ ‖F (x k)‖) →
      HasQuadraticConvergenceTo x xStar := by
  rcases tendstoOfForcingBounded F xStar η h_regular hη_nonneg hη_lt_one with
    ⟨ε, hε_pos, hconv⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro x s r ηSeq hx0 h_inexact hη_bound hηBigO
  have hx : Tendsto x atTop (nhds xStar) :=
    hconv x s r ηSeq hx0 h_inexact hη_bound
  have hres2 :
      (fun k ↦ ‖r k‖) =O[atTop] (fun k ↦ ‖F (x k)‖ ^ (2 : Nat)) :=
    h_inexact.residual_isBigO_of_function_sq_of_forcing_isBigO hη_bound hηBigO
  refine ⟨hx, ?_⟩
  -- Upgrade the residual-square control to the ambient quadratic convergence owner.
  exact inexactNewtonAmbientNext_isBigO_errorSq_ofResidualFunctionSq
    F xStar h_regular h_lipschitz h_inexact hη_bound hx hres2

-- Auxiliary diagonal witness for the failure of the stronger linear-convergence claim without
-- the smallness side condition `regularZeroComparisonConstant F xStar * η < 1`: choose
-- `F (x₁, x₂) = (λ * x₁, λ⁻¹ * x₂)` with `η * λ^2 > 1` and alternate the residual so that the
-- source norm contracts by the factor `η` at every step while the ambient odd-step ratio is
-- `η * λ^2 > 1` infinitely often.
/-- Helper for Chapter03 Theorem 3.6.6: the concrete diagonal map
`x ↦ (2 * x₀, 2⁻¹ * x₁)` used in the counterexample to the printed stronger clause (1). -/
private noncomputable def diagonalCounterexampleMap :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![(2 : ℝ) * x 0, ((2 : ℝ)⁻¹) * x 1]

/-- Helper for Chapter03 Theorem 3.6.6: the alternating orbit whose even terms lie on the first
axis and whose odd terms lie on the second axis with odd/even norm ratio `3`. -/
private noncomputable def diagonalCounterexampleOrbit (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦
    if _ : k % 2 = 0 then
      WithLp.toLp 2 ![((3 : ℝ) / 4) ^ k * (ε / 2), 0]
    else
      WithLp.toLp 2 ![0, ((3 : ℝ) / 4) ^ k * (2 : ℝ) ^ (2 : ℕ) * (ε / 2)]

/-- Helper for Chapter03 Theorem 3.6.6: the Newton step associated to the explicit alternating
orbit is just the forward difference `x (k + 1) - x k`. -/
private noncomputable def diagonalCounterexampleStep (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ diagonalCounterexampleOrbit ε (k + 1) - diagonalCounterexampleOrbit ε k

/-- Helper for Chapter03 Theorem 3.6.6: the residual alternates between the two coordinate axes so
that the inexact Newton linear system is exact in each parity case. -/
private noncomputable def diagonalCounterexampleResidual (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦
    if _ : k % 2 = 0 then
      WithLp.toLp 2 ![0, ((3 : ℝ) / 4) ^ (k + 1) * (2 : ℝ) * (ε / 2)]
    else
      WithLp.toLp 2 ![((3 : ℝ) / 4) ^ (k + 1) * (2 : ℝ) * (ε / 2), 0]

/-- Helper for Chapter03 Theorem 3.6.6: the explicit counterexample uses the constant forcing
sequence `ηₖ = 3 / 4`. -/
private noncomputable def diagonalCounterexampleForcing : ℕ → ℝ := fun _ ↦ (3 : ℝ) / 4

/-- Helper for Chapter03 Theorem 3.6.6: the concrete diagonal map is the matrix action of the
diagonal matrix `diag(2, 2⁻¹)`. -/
private lemma diagonalCounterexampleMap_toEuclideanLin :
    diagonalCounterexampleMap =
      Matrix.toEuclideanLin ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]] := by
  funext x
  rw [← WithLp.toLp_ofLp 2 x]
  simp only [diagonalCounterexampleMap, Matrix.toEuclideanLin, Matrix.toLpLin_toLp]
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  · simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- Helper for Chapter03 Theorem 3.6.6: composing two Euclidean matrix actions agrees with the
matrix product action. -/
private lemma diagonalCounterexample_toEuclideanLin_mul_apply
    (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← WithLp.toLp_ofLp 2 v]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter03 Theorem 3.6.6: the derivative of the concrete diagonal map is the same
diagonal continuous linear map at every point. -/
private lemma diagonalCounterexampleMap_fderiv_eq
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ diagonalCounterexampleMap y =
      (Matrix.toEuclideanLin ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]]).toContinuousLinearMap := by
  let L :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]]).toContinuousLinearMap
  have hderiv :
      HasFDerivAt diagonalCounterexampleMap L y := by
    simpa [L, diagonalCounterexampleMap_toEuclideanLin] using L.hasFDerivAt
  simpa [L] using hderiv.fderiv

/-- Helper for Chapter03 Theorem 3.6.6: the Euclidean norm of a first-axis point is the absolute
value of its nonzero coordinate. -/
private lemma firstAxisPoint_norm_eq_abs (c : ℝ) :
    ‖WithLp.toLp 2 ![c, 0]‖ = |c| := by
  have hvec : (![c, 0] : Fin 2 → ℝ) = Pi.single 0 c := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  simp

/-- Helper for Chapter03 Theorem 3.6.6: the Euclidean norm of a second-axis point is the
absolute value of its nonzero coordinate. -/
private lemma secondAxisPoint_norm_eq_abs (c : ℝ) :
    ‖WithLp.toLp 2 ![0, c]‖ = |c| := by
  have hvec : (![(0 : ℝ), c] : Fin 2 → ℝ) = Pi.single 1 c := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  simp

/-- Helper for Chapter03 Theorem 3.6.6: the concrete diagonal map has a regular zero at the
origin. -/
private lemma diagonalCounterexampleRegularZero :
    IsRegularZero diagonalCounterexampleMap (0 : EuclideanSpace ℝ (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![((2 : ℝ)⁻¹), 0], ![0, (2 : ℝ)]]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hleft :
      (Matrix.toEuclideanLin A).toContinuousLinearMap ∘L
        (Matrix.toEuclideanLin B).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      ((Matrix.toEuclideanLin A).toContinuousLinearMap ∘L
          (Matrix.toEuclideanLin B).toContinuousLinearMap) x =
          Matrix.toEuclideanLin (A * B) x := by
            rw [ContinuousLinearMap.comp_apply]
            exact (diagonalCounterexample_toEuclideanLin_mul_apply A B x).symm
      _ = x := by simp [hAB]
  have hright :
      (Matrix.toEuclideanLin B).toContinuousLinearMap ∘L
        (Matrix.toEuclideanLin A).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      ((Matrix.toEuclideanLin B).toContinuousLinearMap ∘L
          (Matrix.toEuclideanLin A).toContinuousLinearMap) x =
          Matrix.toEuclideanLin (B * A) x := by
            rw [ContinuousLinearMap.comp_apply]
            exact (diagonalCounterexample_toEuclideanLin_mul_apply B A x).symm
      _ = x := by simp [hBA]
  have hInvertible :
      (Matrix.toEuclideanLin A).toContinuousLinearMap.IsInvertible := by
    exact ContinuousLinearMap.IsInvertible.of_inverse hleft hright
  refine ⟨by simp [diagonalCounterexampleMap], ⟨Set.univ, by simp, ?_⟩, ?_⟩
  · -- The concrete diagonal map is linear, hence `C¹` on every set.
    simpa [diagonalCounterexampleMap_toEuclideanLin] using
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.contDiff.contDiffOn : ContDiffOn ℝ 1
        ((Matrix.toEuclideanLin A).toContinuousLinearMap) Set.univ)
  · -- Rewrite the derivative to the constant diagonal map and use the explicit inverse.
    rw [diagonalCounterexampleMap_fderiv_eq (0 : EuclideanSpace ℝ (Fin 2))]
    simpa [A] using hInvertible

/-- Helper for Chapter03 Theorem 3.6.6: the concrete alternating orbit satisfies the inexact
Newton derivative, linear-system, residual-bound, and update identities. -/
private lemma diagonalCounterexampleInexactSequence (ε : ℝ) :
    IsInexactNewtonSequence diagonalCounterexampleMap
      (diagonalCounterexampleOrbit ε)
      (diagonalCounterexampleStep ε)
      (diagonalCounterexampleResidual ε)
      diagonalCounterexampleForcing := by
  let L :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]]).toContinuousLinearMap
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    -- The map is linear, so its derivative is the same diagonal operator at every iterate.
    have hHas : HasFDerivAt diagonalCounterexampleMap L (diagonalCounterexampleOrbit ε k) := by
      simpa [L, diagonalCounterexampleMap_toEuclideanLin] using
        (show
          HasFDerivAt
            (fun x : EuclideanSpace ℝ (Fin 2) ↦
              Matrix.toEuclideanLin ![![(2 : ℝ), 0], ![0, ((2 : ℝ)⁻¹)]] x)
            L
            (diagonalCounterexampleOrbit ε k) from
          L.hasFDerivAt)
    simpa [L, diagonalCounterexampleMap_fderiv_eq (diagonalCounterexampleOrbit ε k)] using hHas
  · intro k
    -- Split by parity and compute the diagonal action on the two-axis orbit explicitly.
    rw [diagonalCounterexampleMap_fderiv_eq (diagonalCounterexampleOrbit ε k)]
    by_cases hEven : k % 2 = 0
    · have hNext : ¬ (k + 1) % 2 = 0 := by omega
      apply WithLp.ofLp_injective
      ext i
      fin_cases i
      · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleStep,
          diagonalCounterexampleResidual, hEven, hNext, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec]
      · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleStep,
          diagonalCounterexampleResidual, hEven, hNext, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec]
        ring
    · have hNext : (k + 1) % 2 = 0 := by omega
      apply WithLp.ofLp_injective
      ext i
      fin_cases i
      · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleStep,
          diagonalCounterexampleResidual, hEven, hNext, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec]
        ring
      · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleStep,
          diagonalCounterexampleResidual, hEven, hNext, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec]
  · intro k
    -- In each parity case the residual norm is exactly `(3 / 4) * ‖F (x k)‖`.
    have habs : |(3 : ℝ) / 4| = (3 : ℝ) / 4 := by norm_num
    by_cases hEven : k % 2 = 0
    · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleResidual,
        diagonalCounterexampleForcing, hEven, firstAxisPoint_norm_eq_abs,
        secondAxisPoint_norm_eq_abs, habs, abs_mul, pow_succ, mul_left_comm,
        mul_comm]
    · simp [diagonalCounterexampleMap, diagonalCounterexampleOrbit, diagonalCounterexampleResidual,
        diagonalCounterexampleForcing, hEven, firstAxisPoint_norm_eq_abs,
        secondAxisPoint_norm_eq_abs, habs, abs_mul, pow_succ, mul_assoc, mul_left_comm,
        mul_comm]
  · intro k
    -- The step owner was defined as the forward difference, so the update is definitional.
    simp [diagonalCounterexampleStep, sub_eq_add_neg]

/-- Helper for Chapter03 Theorem 3.6.6: the constant forcing sequence `ηₖ = 3 / 4` is bounded by
`η = 3 / 4`. -/
private lemma diagonalCounterexampleForcingBound :
    HasInexactNewtonForcingBound diagonalCounterexampleForcing ((3 : ℝ) / 4) := by
  constructor <;> intro k <;> norm_num [diagonalCounterexampleForcing]

/-- Helper for Chapter03 Theorem 3.6.6: the even iterates lie on the first axis with norm
`(3 / 4)^(2m) * (ε / 2)`. -/
private lemma diagonalCounterexampleOrbit_even_norm
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ‖diagonalCounterexampleOrbit ε (2 * m)‖ =
      ((3 : ℝ) / 4) ^ (2 * m) * (ε / 2) := by
  have hEven : (2 * m) % 2 = 0 := by omega
  have hnonneg : 0 ≤ ((3 : ℝ) / 4) ^ (2 * m) * (ε / 2) := by positivity
  -- The even branch is a first-axis point with positive coordinate.
  simp [diagonalCounterexampleOrbit, hEven, firstAxisPoint_norm_eq_abs, abs_of_nonneg hnonneg]

/-- Helper for Chapter03 Theorem 3.6.6: the odd iterates have norm exactly three times the
preceding even iterate norm. -/
private lemma diagonalCounterexampleOrbit_odd_norm
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ‖diagonalCounterexampleOrbit ε (2 * m + 1)‖ =
      3 * (((3 : ℝ) / 4) ^ (2 * m) * (ε / 2)) := by
  have hOdd : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hnonneg : 0 ≤ ((3 : ℝ) / 4) ^ (2 * m + 1) * (2 : ℝ) ^ (2 : ℕ) * (ε / 2) := by
    positivity
  -- The odd branch is a second-axis point whose coordinate simplifies to `3` times the even one.
  calc
    ‖diagonalCounterexampleOrbit ε (2 * m + 1)‖ =
        ((3 : ℝ) / 4) ^ (2 * m + 1) * (2 : ℝ) ^ (2 : ℕ) * (ε / 2) := by
      simp [diagonalCounterexampleOrbit, secondAxisPoint_norm_eq_abs, abs_of_nonneg hnonneg]
    _ = 3 * (((3 : ℝ) / 4) ^ (2 * m) * (ε / 2)) := by ring

/-- Helper for Chapter03 Theorem 3.6.6: every odd iterate norm is exactly three times the
preceding even iterate norm. -/
private lemma diagonalCounterexampleOrbit_odd_step_ratio
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ‖diagonalCounterexampleOrbit ε (2 * m + 1)‖ =
      3 * ‖diagonalCounterexampleOrbit ε (2 * m)‖ := by
  rw [diagonalCounterexampleOrbit_odd_norm ε hε m,
    diagonalCounterexampleOrbit_even_norm ε hε m]

/-- Helper for Chapter03 Theorem 3.6.6: the explicit alternating orbit converges to the origin,
since every norm is bounded by a constant multiple of `(3 / 4)^k`. -/
private lemma diagonalCounterexampleOrbit_tendsto
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (diagonalCounterexampleOrbit ε) atTop
      (nhds (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hpow :
      Tendsto (fun k : ℕ ↦ ((3 : ℝ) / 4) ^ k) atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hbound :
      ∀ k : ℕ, ‖diagonalCounterexampleOrbit ε k‖ ≤ (2 * ε) * (((3 : ℝ) / 4) ^ k) := by
    intro k
    have habs : |(3 : ℝ) / 4| = (3 : ℝ) / 4 := by norm_num
    by_cases hEven : k % 2 = 0
    · have hnonneg : 0 ≤ ((3 : ℝ) / 4) ^ k * (ε / 2) := by positivity
      calc
        ‖diagonalCounterexampleOrbit ε k‖ = ((3 : ℝ) / 4) ^ k * (ε / 2) := by
          simp
            [diagonalCounterexampleOrbit, hEven, firstAxisPoint_norm_eq_abs, abs_of_nonneg hnonneg]
        _ ≤ (2 * ε) * (((3 : ℝ) / 4) ^ k) := by
          nlinarith
    · have hnonneg : 0 ≤ ((3 : ℝ) / 4) ^ k * (2 : ℝ) ^ (2 : ℕ) * (ε / 2) := by positivity
      calc
        ‖diagonalCounterexampleOrbit ε k‖ =
            ((3 : ℝ) / 4) ^ k * (2 : ℝ) ^ (2 : ℕ) * (ε / 2) := by
          simp [diagonalCounterexampleOrbit, hEven, secondAxisPoint_norm_eq_abs,
            abs_of_nonneg hnonneg]
        _ ≤ (2 * ε) * (((3 : ℝ) / 4) ^ k) := by
          ring_nf
          exact le_rfl
  have hmajor :
      Tendsto (fun k : ℕ ↦ (2 * ε) * (((3 : ℝ) / 4) ^ k)) atTop (nhds 0) := by
    simpa using Tendsto.const_mul (2 * ε) hpow
  have hnorm :
      Tendsto (fun k : ℕ ↦ ‖diagonalCounterexampleOrbit ε k‖) atTop (nhds 0) := by
    exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hmajor
  -- Convergence in norm is exactly convergence to `0` in Euclidean space.
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- Helper for Chapter03 Theorem 3.6.6: an eventual linear contraction yields a concrete tail
bound on the even subsequence. -/
private lemma HasEventuallyLinearConvergenceTo.eventualContraction_evenTail
    {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    (h : HasEventuallyLinearConvergenceTo x xStar) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ,
      ∀ m : ℕ, ‖x (2 * (m + N) + 1) - xStar‖ ≤ c * ‖x (2 * (m + N)) - xStar‖ := by
  rcases h.eventualContraction with ⟨c, hc, hcontract⟩
  rcases Filter.eventually_atTop.1 hcontract with ⟨N, hN⟩
  refine ⟨c, hc, N, ?_⟩
  intro m
  -- Reindex the eventual tail directly along the even subsequence.
  exact hN (2 * (m + N)) (by omega)

/-- Helper for Chapter03 Theorem 3.6.6: the alternating orbit cannot satisfy eventual linear
convergence, because every even-to-odd step multiplies the norm by `3`. -/
private lemma diagonalCounterexampleOrbit_failsEventualLinearConvergence
    (ε : ℝ) (hε : 0 < ε) :
    let x := diagonalCounterexampleOrbit ε
    ¬ HasEventuallyLinearConvergenceTo x (0 : EuclideanSpace ℝ (Fin 2)) := by
  -- Route correction: extract the `eventually_atTop` witness once, then specialize the resulting
  -- even-tail contraction at `m = 0` so the closeout only rewrites explicit orbit norms.
  dsimp
  intro hLinear
  rcases hLinear.eventualContraction_evenTail with ⟨c, hc, N, htail⟩
  have hstep :
      ‖diagonalCounterexampleOrbit ε (2 * N + 1)‖ ≤
        c * ‖diagonalCounterexampleOrbit ε (2 * N)‖ := by
    simpa using htail 0
  have hratio :
      ‖diagonalCounterexampleOrbit ε (2 * N + 1)‖ =
        3 * ‖diagonalCounterexampleOrbit ε (2 * N)‖ := by
    simpa using diagonalCounterexampleOrbit_odd_step_ratio ε hε N
  have heven_norm :
      ‖diagonalCounterexampleOrbit ε (2 * N)‖ =
        ((3 : ℝ) / 4) ^ (2 * N) * (ε / 2) := by
    simpa using diagonalCounterexampleOrbit_even_norm ε hε N
  have heven_pos : 0 < ‖diagonalCounterexampleOrbit ε (2 * N)‖ := by
    -- The explicit even-step norm is a positive geometric factor times `ε / 2`.
    rw [heven_norm]
    positivity
  -- Rewrite the specialized tail inequality to `3 * d ≤ c * d` and cancel the positive factor.
  rw [hratio] at hstep
  have hthree_le_c : 3 ≤ c := by
    nlinarith
  nlinarith [hc.2, hthree_le_c]

/-- Helper for Chapter03 Theorem 3.6.6: package the concrete diagonal counterexample properties
for the fixed witnesses `η = 3 / 4`, `λ = 2`, and `a = ε / 2`. -/
private lemma diagonalCounterexampleCore
    (ε : ℝ) (hε : 0 < ε) :
    IsRegularZero diagonalCounterexampleMap (0 : EuclideanSpace ℝ (Fin 2)) ∧
      IsInexactNewtonSequence diagonalCounterexampleMap
        (diagonalCounterexampleOrbit ε)
        (diagonalCounterexampleStep ε)
        (diagonalCounterexampleResidual ε)
        diagonalCounterexampleForcing ∧
      HasInexactNewtonForcingBound diagonalCounterexampleForcing ((3 : ℝ) / 4) ∧
      Tendsto (diagonalCounterexampleOrbit ε) atTop
        (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
      ¬ HasEventuallyLinearConvergenceTo (diagonalCounterexampleOrbit ε)
        (0 : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨diagonalCounterexampleRegularZero, diagonalCounterexampleInexactSequence ε,
    diagonalCounterexampleForcingBound, diagonalCounterexampleOrbit_tendsto ε hε,
    by
      simpa using diagonalCounterexampleOrbit_failsEventualLinearConvergence ε hε⟩

/-- Helper for Chapter03 Theorem 3.6.6: this packages the concrete diagonal witnesses showing
that the printed clause (1) fails without the additional smallness hypothesis
`regularZeroComparisonConstant F xStar * η < 1`. -/
private lemma printedClauseOneCounterexampleWitnesses
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ lam > 0, η * lam ^ (2 : ℕ) > 1 ∧ ∃ a, 0 < |a| ∧ |a| < ε ∧
      let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ WithLp.toLp 2 ![lam * x 0, lam⁻¹ * x 1]
      let xStar : EuclideanSpace ℝ (Fin 2) := 0
      let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
        if _ : k % 2 = 0 then
          WithLp.toLp 2 ![η ^ k * a, 0]
        else
          WithLp.toLp 2 ![0, η ^ k * lam ^ (2 : ℕ) * a]
      let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ x (k + 1) - x k
      let r : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
        if _ : k % 2 = 0 then
          WithLp.toLp 2 ![0, η ^ (k + 1) * lam * a]
        else
          WithLp.toLp 2 ![η ^ (k + 1) * lam * a, 0]
      let ηSeq : ℕ → ℝ := fun _ ↦ η
      IsRegularZero F xStar ∧
        IsInexactNewtonSequence F x s r ηSeq ∧
        HasInexactNewtonForcingBound ηSeq η ∧
        Tendsto x atTop (nhds xStar) ∧
        ¬ HasEventuallyLinearConvergenceTo x xStar := by
  refine ⟨(3 : ℝ) / 4, by norm_num, 2, by positivity, by norm_num, ε / 2, ?_, ?_, ?_⟩
  · have hhalf_pos : 0 < ε / 2 := by positivity
    simpa [abs_of_pos hhalf_pos] using hhalf_pos
  · have hhalf_lt : ε / 2 < ε := by linarith
    have hhalf_pos : 0 < ε / 2 := by positivity
    simpa [abs_of_pos hhalf_pos] using hhalf_lt
  · -- Package the fixed witnesses back into the theorem's explicit `let`-bound data.
    change
      IsRegularZero diagonalCounterexampleMap (0 : EuclideanSpace ℝ (Fin 2)) ∧
        IsInexactNewtonSequence diagonalCounterexampleMap
          (diagonalCounterexampleOrbit ε)
          (diagonalCounterexampleStep ε)
          (diagonalCounterexampleResidual ε)
          diagonalCounterexampleForcing ∧
        HasInexactNewtonForcingBound diagonalCounterexampleForcing ((3 : ℝ) / 4) ∧
        Tendsto (diagonalCounterexampleOrbit ε) atTop
          (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
        ¬ HasEventuallyLinearConvergenceTo (diagonalCounterexampleOrbit ε)
          (0 : EuclideanSpace ℝ (Fin 2))
    exact diagonalCounterexampleCore ε hε

/-- The first printed conclusion of Theorem 3.6.6 fails in the Euclidean norm.
A single nonsingular linear map and a fixed forcing bound admit counterexamples
starting arbitrarily close to its zero. The iterates still converge. -/
theorem exists_regularZero_not_eventuallyLinear_inexactNewton_with_formula :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x, F x = WithLp.toLp 2 ![(2 : ℝ) * x 0, ((2 : ℝ)⁻¹) * x 1]) ∧
      IsRegularZero F 0 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ x s r : ℕ → EuclideanSpace ℝ (Fin 2), ∃ ηSeq : ℕ → ℝ,
          ‖x 0‖ < ε ∧ IsInexactNewtonSequence F x s r ηSeq ∧
          HasInexactNewtonForcingBound ηSeq ((3 : ℝ) / 4) ∧
          Tendsto x atTop (𝓝 0) ∧ ¬ HasEventuallyLinearConvergenceTo x 0 := by
  refine ⟨diagonalCounterexampleMap, fun _ => rfl, diagonalCounterexampleRegularZero, ?_⟩
  intro ε hε
  refine ⟨diagonalCounterexampleOrbit ε, diagonalCounterexampleStep ε,
    diagonalCounterexampleResidual ε, diagonalCounterexampleForcing, ?_,
    (diagonalCounterexampleCore ε hε).2⟩
  have h := diagonalCounterexampleOrbit_even_norm ε hε 0
  simpa using h.trans_lt (by norm_num; linarith)

/-- Existence form, omitting the formula for the witness. -/
theorem exists_regularZero_not_eventuallyLinear_inexactNewton :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), IsRegularZero F 0 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ x s r : ℕ → EuclideanSpace ℝ (Fin 2), ∃ ηSeq : ℕ → ℝ,
          ‖x 0‖ < ε ∧ IsInexactNewtonSequence F x s r ηSeq ∧
          HasInexactNewtonForcingBound ηSeq ((3 : ℝ) / 4) ∧
          Tendsto x atTop (𝓝 0) ∧ ¬ HasEventuallyLinearConvergenceTo x 0 := by
  obtain ⟨F, _, h⟩ := exists_regularZero_not_eventuallyLinear_inexactNewton_with_formula
  exact ⟨F, h⟩

end InexactNewtonMethod
