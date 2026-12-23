/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ForcingBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.Basic

open Filter Asymptotics

section InexactNewtonMethod

variable {n : ℕ}

-- Domain sampling:
-- * `Theorem_3_6_2`: `IsRegularZero`
-- * `Algorithm_3_6_extra_2`: `IsInexactNewtonSequence`
-- * `Theorem_3_6_6.ForcingBound`: `HasInexactNewtonForcingBound`
-- * `Theorem_3_2_2.ConvergenceRates`: `HasSuperlinearConvergenceTo`
-- * `Mathlib.Analysis.Asymptotics.Lemmas`: `=o[atTop]`
--
-- Source/core/bridge triage:
-- * source-facing: the theorem's residual-vs-superlinear equivalence in the textbook setting
--   `F : ℝⁿ → ℝⁿ`
-- * core/canonical: `IsRegularZero`, `IsInexactNewtonSequence`,
--   `HasInexactNewtonForcingBound`, `HasSuperlinearConvergenceTo`, and the
--   asymptotic `=o` owner
-- * bridge/view: under the ambient convergence hypothesis `hx`, the source-side
--   `Q`-superlinear rate is expressed by the canonical owner
--   `HasSuperlinearConvergenceTo x xStar`

/-- Helper for Chapter03 Theorem 3.6.4: along any sequence converging to a regular zero,
Lemma 3.6.3 yields eventual two-sided comparison bounds between `‖F (x k)‖` and
`‖x k - xStar‖`. -/
private lemma regularZero_eventuallyFunctionNormBounds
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

/-- Helper for Chapter03 Theorem 3.6.4: along a sequence converging to a regular zero, the
function-value norm is eventually bounded by a constant multiple of the source norm induced by
`fderiv ℝ F xStar`. -/
private lemma regularZero_functionNorm_isBigO_sourceNorm_of_tendsto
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
  have hcomparison :
      ∀ᶠ k in atTop,
        (1 / α) * ‖x k - xStar‖ ≤ ‖F (x k)‖ ∧
          ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
    simpa [A, α, β] using regularZero_eventuallyFunctionNormBounds F xStar h_regular hx
  have hμ_nonneg : 0 ≤ μ := by
    -- The source/ambient comparison constant is an operator norm maximum.
    dsimp [μ]
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  refine IsBigO.of_bound (α * μ) ?_
  filter_upwards [hcomparison] with k hk
  have hkAmbient :
      ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
    -- The global regular-zero comparison turns the ambient error into the source norm.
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

/-- Helper for Chapter03 Theorem 3.6.4: once the local Chapter 3.6.2 estimates hold at `x k`,
the next source-norm error is bounded by an explicit residual term plus a drift term
proportional to the current source norm. -/
private lemma inexactNewton_sourceNorm_step_bound_by_residual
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
    -- Split the bracket into the residual, derivative drift, and remainder pieces.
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
    -- Convert the ambient-error terms in the bracket bound into source-norm terms.
    calc
      ‖z‖ ≤ ‖r k‖ + γ * ‖e‖ + γ * ‖e‖ := hzRaw
      _ ≤ ‖r k‖ + γ * (μ * ‖A e‖) + γ * (μ * ‖A e‖) := by
        nlinarith [hγAmbient]
      _ = ‖r k‖ + (2 * μ * γ) * ‖A e‖ := by ring
  have hprefactor :
      ‖A (B.inverse z)‖ ≤ (1 + μ * γ) * ‖z‖ :=
    source_inverse_prefactor_bound A B μ γ hAinv rfl hγ_nonneg h_local.2.2.1 z
  have hpref_nonneg : 0 ≤ 1 + μ * γ := by
    positivity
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

/-- Helper for Chapter03 Theorem 3.6.4: if the residuals are little-`o` of the source norm,
then the next source-norm error is little-`o` of the current source-norm error. -/
private lemma inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO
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
    -- Ask the little-`o` residual bound for the precise tolerance needed by the step estimate.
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
      positivity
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

/-- Helper for Chapter03 Theorem 3.6.4: source-norm superlinearity transports to the ambient
Euclidean norm using the global source/ambient comparison at the regular zero. -/
private lemma regularZero_ambient_isLittleO_of_sourceNorm_isLittleO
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

/-- Helper for Chapter03 Theorem 3.6.4: near a regular zero, the ambient error is eventually
bounded by a constant multiple of the function-value norm. -/
lemma regularZero_error_isBigO_functionNorm_of_tendsto
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto x atTop (nhds xStar)) :
    ((fun k ↦ ‖x k - xStar‖) =O[atTop] fun k ↦ ‖F (x k)‖) := by
  let A := fderiv ℝ F xStar
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  by_cases hμ : μ = 0
  · refine IsBigO.of_bound 0 <| Filter.Eventually.of_forall ?_
    intro k
    have hkZero : ‖x k - xStar‖ ≤ 0 := by
      -- If the comparison constant vanishes, the ambient error is identically zero.
      simpa [A, μ, hμ] using
        ambient_norm_le_source_norm_of_regular_zero F xStar h_regular (x k - xStar)
    simpa using hkZero
  have hμ_nonneg : 0 ≤ μ := by
    dsimp [μ]
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ)
  have hμ_le_α : μ ≤ α := by
    have hA_le : ‖A‖ ≤ α := by
      have hterm_nonneg : 0 ≤ 1 / (2 * β) := by
        positivity
      calc
        ‖A‖ ≤ ‖A‖ + 1 / (2 * β) := by
          linarith
        _ ≤ α := le_max_left _ _
    have hAinv_le : ‖A.inverse‖ ≤ α := by
      have hAinv_two : ‖A.inverse‖ ≤ 2 * ‖A.inverse‖ := by
        nlinarith [norm_nonneg A.inverse]
      calc
        ‖A.inverse‖ ≤ 2 * β := by
          simpa [β] using hAinv_two
        _ ≤ α := le_max_right _ _
    simpa [μ] using max_le hA_le hAinv_le
  have hα_pos : 0 < α := lt_of_lt_of_le hμ_pos hμ_le_α
  have hcomparison :
      ∀ᶠ k in atTop,
        (1 / α) * ‖x k - xStar‖ ≤ ‖F (x k)‖ ∧
          ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
    simpa [A, α, β] using regularZero_eventuallyFunctionNormBounds F xStar h_regular hx
  refine IsBigO.of_bound α ?_
  filter_upwards [hcomparison] with k hk
  have hkBound : ‖x k - xStar‖ ≤ α * ‖F (x k)‖ := by
    -- Multiply the lower comparison bound by `α` to solve for the ambient error.
    have hscaled := mul_le_mul_of_nonneg_left hk.1 hα_pos.le
    have hrewrite :
        α * ((1 / α) * ‖x k - xStar‖) = ‖x k - xStar‖ := by
      field_simp [hα_pos.ne']
    exact hrewrite ▸ hscaled
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] using hkBound

/-- Helper for Chapter03 Theorem 3.6.4: a residual estimate `‖r k‖ = o(‖F (x k)‖)` forces the
inexact Newton iterates to converge superlinearly to the regular zero. -/
lemma inexactNewton_qSuperlinear_of_residual_isLittleO
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    (x s r : ℕ → EuclideanSpace ℝ (Fin n)) (ηSeq : ℕ → ℝ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hx : Tendsto x atTop (nhds xStar))
    (hResidualLittleO : ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖)) :
    HasSuperlinearConvergenceTo x xStar := by
  have hFBigO :
      ((fun k ↦ ‖F (x k)‖) =O[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) :=
    regularZero_functionNorm_isBigO_sourceNorm_of_tendsto F xStar h_regular hx
  have hResidualSource :
      (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ := by
    -- First transport the ambient residual estimate to the source norm at the root derivative.
    exact hResidualLittleO.trans_isBigO hFBigO
  have hSource :
      (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ :=
    inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO F xStar h_regular h_inexact hx
      hResidualSource
  have hAmbient :
      (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    regularZero_ambient_isLittleO_of_sourceNorm_isLittleO F xStar h_regular hSource
  -- Package the given convergence and the ambient little-`o` rate into the canonical owner.
  exact ⟨hx, hAmbient⟩

/-- Helper for Chapter03 Theorem 3.6.4: superlinear convergence of the inexact Newton iterates
forces the residuals to be little-`o` of the function-value norm. -/
lemma inexactNewton_residual_isLittleO_of_qSuperlinear
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_regular : IsRegularZero F xStar)
    (x s r : ℕ → EuclideanSpace ℝ (Fin n)) (ηSeq : ℕ → ℝ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hSuper : HasSuperlinearConvergenceTo x xStar) :
    ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖) := by
  let A := fderiv ℝ F xStar
  have hErrorBigO :
      (fun k ↦ ‖x k - xStar‖) =O[atTop] fun k ↦ ‖F (x k)‖ :=
    regularZero_error_isBigO_functionNorm_of_tendsto F xStar h_regular hSuper.tendsto
  have hResidualError :
      (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
    refine IsLittleO.of_bound ?_
    intro c hc
    let γ : ℝ := min 1 (c / 4)
    have hγ_pos : 0 < γ := by
      -- Choose a local perturbation radius small enough to keep the two error terms below `c/2`.
      dsimp [γ]
      exact lt_min zero_lt_one (by positivity)
    have hγ_nonneg : 0 ≤ γ := le_of_lt hγ_pos
    have hγ_le_one : γ ≤ 1 := by
      dsimp [γ]
      exact min_le_left _ _
    have hγ_le_quarter : γ ≤ c / 4 := by
      dsimp [γ]
      exact min_le_right _ _
    have htwoγ_le : 2 * γ ≤ c / 2 := by
      nlinarith
    rcases regular_zero_local_gamma_estimates F xStar γ h_regular hγ_pos with
      ⟨δ, hδ, hlocal⟩
    have hxBall : ∀ᶠ k in atTop, ‖x k - xStar‖ < δ := by
      -- Superlinear convergence includes convergence to `xStar`, so the iterates are eventually
      -- inside the local comparison ball.
      exact hSuper.tendsto.eventually (Metric.ball_mem_nhds xStar hδ)
    have hnextSmall :
        ∀ᶠ k in atTop,
          ‖x (k + 1) - xStar‖ ≤ (c / (2 * (‖A‖ + 1))) * ‖x k - xStar‖ := by
      have hscale_pos : 0 < c / (2 * (‖A‖ + 1)) := by
        have hden_pos : 0 < 2 * (‖A‖ + 1) := by positivity
        exact div_pos hc hden_pos
      -- Ask the superlinear tail for the exact tolerance needed to absorb the next-step term.
      simpa [Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _)] using hSuper.isLittleO.def hscale_pos
    filter_upwards [hxBall, hnextSmall] with k hkBall hkNext
    let B := fderiv ℝ F (x k)
    let e : EuclideanSpace ℝ (Fin n) := x k - xStar
    let eNext : EuclideanSpace ℝ (Fin n) := x (k + 1) - xStar
    have hkLocal := hlocal hkBall
    have hremainder :
        ‖F (x k) - F xStar - A e‖ ≤ γ * ‖e‖ := by
      -- The local Taylor remainder is bounded by `γ * ‖e‖`.
      simpa [A, e] using hkLocal.2.2.2
    have hderivTerm :
        ‖(B - A) e‖ ≤ γ * ‖e‖ := by
      -- The derivative drift is controlled by the local operator-norm perturbation estimate.
      calc
        ‖(B - A) e‖ ≤ ‖B - A‖ * ‖e‖ := (B - A).le_opNorm e
        _ ≤ γ * ‖e‖ := by
          gcongr
          exact hkLocal.2.1
    have hnextTerm :
        ‖B eNext‖ ≤ (‖A‖ + γ) * ‖eNext‖ := by
      have hBeNext : B eNext = A eNext + (B - A) eNext := by
        calc
          B eNext = ((B - A) + A) eNext := by
            congr 1
            ext z
            abel
          _ = (B - A) eNext + A eNext := by rw [add_apply]
          _ = A eNext + (B - A) eNext := by abel
      -- Split the current derivative into the root derivative plus its perturbation.
      calc
        ‖B eNext‖ = ‖A eNext + (B - A) eNext‖ := by
          rw [hBeNext]
        _ ≤ ‖A eNext‖ + ‖(B - A) eNext‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖eNext‖ + ‖(B - A) eNext‖ := by
          gcongr
          exact A.le_opNorm eNext
        _ ≤ ‖A‖ * ‖eNext‖ + ‖B - A‖ * ‖eNext‖ := by
          gcongr
          exact (B - A).le_opNorm eNext
        _ ≤ ‖A‖ * ‖eNext‖ + γ * ‖eNext‖ := by
          gcongr
          exact hkLocal.2.1
        _ = (‖A‖ + γ) * ‖eNext‖ := by ring
    have hkNextBound :
        ‖B eNext‖ ≤ (c / 2) * ‖e‖ := by
      have hAadd_nonneg : 0 ≤ ‖A‖ + 1 := by positivity
      have hrewrite :
          (‖A‖ + 1) * ((c / (2 * (‖A‖ + 1))) * ‖e‖) = (c / 2) * ‖e‖ := by
        have hAadd_pos : 0 < ‖A‖ + 1 := by positivity
        field_simp [hAadd_pos.ne']
      calc
        ‖B eNext‖ ≤ (‖A‖ + γ) * ‖eNext‖ := hnextTerm
        _ ≤ (‖A‖ + 1) * ‖eNext‖ := by
          gcongr
        _ ≤ (‖A‖ + 1) * ((c / (2 * (‖A‖ + 1))) * ‖e‖) := by
          gcongr
        _ = (c / 2) * ‖e‖ := hrewrite
    have hrIdentity :
        r k = (F (x k) - F xStar - A e) - (B - A) e + B eNext := by
      -- Rearrange the exact bracket identity from Theorem 3.6.2 to solve for the residual.
      have hbracket : B eNext = r k + (B - A) e - (F (x k) - F xStar - A e) := by
        simpa [A, B, e, eNext] using
          inexact_newton_step_bracket_identity F xStar x s r ηSeq k h_regular.1 h_inexact
      calc
        r k = B eNext - (B - A) e + (F (x k) - F xStar - A e) := by
          rw [hbracket]
          abel
        _ = (F (x k) - F xStar - A e) - (B - A) e + B eNext := by
          abel
    have hkResidual :
        ‖r k‖ ≤ c * ‖e‖ := by
      calc
        ‖r k‖ = ‖(F (x k) - F xStar - A e) - (B - A) e + B eNext‖ := by
          rw [hrIdentity]
        _ ≤ ‖(F (x k) - F xStar - A e) - (B - A) e‖ + ‖B eNext‖ := norm_add_le _ _
        _ ≤ ‖F (x k) - F xStar - A e‖ + ‖(B - A) e‖ + ‖B eNext‖ := by
          have hsub := norm_sub_le (F (x k) - F xStar - A e) ((B - A) e)
          linarith
        _ ≤ γ * ‖e‖ + γ * ‖e‖ + (c / 2) * ‖e‖ := by
          gcongr
        _ ≤ c * ‖e‖ := by
          nlinarith [htwoγ_le, norm_nonneg e]
    simpa [e, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)] using hkResidual
  -- Compose the residual-vs-error little-`o` estimate with the near-root error-vs-function bound.
  exact hResidualError.trans_isBigO hErrorBigO

/-- Chapter03 Theorem 3.6.4: for an inexact Newton
sequence `x` in the textbook setting `F : ℝⁿ → ℝⁿ` at a regular zero `xStar`, if the forcing
sequence is bounded by `η < 1` and `x ⟶ xStar`, then the residual condition
`‖r k‖ = o(‖F (x k)‖)` is equivalent to `Q`-superlinear convergence of `x` to `xStar`,
expressed by the canonical owners `HasInexactNewtonForcingBound ηSeq η` and
`HasSuperlinearConvergenceTo x xStar`. -/
theorem inexactNewton_residual_isLittleO_iff_qSuperlinear
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_lt_one : η < 1)
    (x s r : ℕ → EuclideanSpace ℝ (Fin n)) (ηSeq : ℕ → ℝ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hη_bound : HasInexactNewtonForcingBound ηSeq η)
    (hx : Tendsto x atTop (nhds xStar)) :
    ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖) ↔
      HasSuperlinearConvergenceTo x xStar := by
  let _ := hη_lt_one
  let _ := hη_bound
  constructor
  · intro hResidualLittleO
    -- The forward direction reuses the local source-norm bridge proved for the Chapter 3.6
    -- inexact-Newton package.
    exact inexactNewton_qSuperlinear_of_residual_isLittleO
      F xStar h_regular x s r ηSeq h_inexact hx hResidualLittleO
  · intro hSuper
    -- The converse direction estimates the textbook bracket identity directly under the
    -- superlinear error tail.
    exact inexactNewton_residual_isLittleO_of_qSuperlinear
      F xStar h_regular x s r ηSeq h_inexact hSuper

end InexactNewtonMethod
