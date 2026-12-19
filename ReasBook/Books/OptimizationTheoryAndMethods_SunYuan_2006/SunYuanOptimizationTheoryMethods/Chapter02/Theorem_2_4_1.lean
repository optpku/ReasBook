/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.NumberTheory.Real.GoldenRatio

noncomputable section

open Filter

-- Source/core/bridge triage:
-- * source-facing owner: `interpolationSecantSequence φ a₀ a₁`, the recursively generated
--   interpolation-secant sequence from its initial pair;
-- * Chapter 1 bridge API reused here: `qErrorRatio`;
-- * the labeled theorem keeps the source-facing order statement directly and uses the Chapter 1
--   owner `HasQOrderConvergenceTo` once the nonvanishing cubic-term side condition needed for the
--   textbook exact golden-ratio order claim is made explicit.

/-- The denominator in the interpolation-secant update `(2.4.6)` applied to the current pair
`(a₀, a₁)`. -/
def interpolationSecantStepDenominator (φ : ℝ → ℝ) (a₀ a₁ : ℝ) : ℝ :=
  deriv φ a₁ - deriv φ a₀

/-- The interpolation-secant update `(2.4.6)` applied to the current pair `(a₀, a₁)`. -/
def interpolationSecantStep (φ : ℝ → ℝ) (a₀ a₁ : ℝ) : ℝ :=
  a₁ - deriv φ a₁ * (a₁ - a₀) / interpolationSecantStepDenominator φ a₀ a₁

/-- The recursively generated interpolation-secant sequence attached to the initial pair
`(a₀, a₁)`. -/
def interpolationSecantSequence (φ : ℝ → ℝ) (a₀ a₁ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => a₁
  | n + 2 =>
      interpolationSecantStep φ
        (interpolationSecantSequence φ a₀ a₁ n)
        (interpolationSecantSequence φ a₀ a₁ (n + 1))

@[simp] theorem interpolationSecantSequence_zero
    (φ : ℝ → ℝ) (a₀ a₁ : ℝ) :
    interpolationSecantSequence φ a₀ a₁ 0 = a₀ := rfl

@[simp] theorem interpolationSecantSequence_one
    (φ : ℝ → ℝ) (a₀ a₁ : ℝ) :
    interpolationSecantSequence φ a₀ a₁ 1 = a₁ := rfl

/-- The recursive step relation for `interpolationSecantSequence`. -/
theorem interpolationSecantSequence_step_eq
    (φ : ℝ → ℝ) (a₀ a₁ : ℝ) (n : ℕ) :
    interpolationSecantSequence φ a₀ a₁ (n + 2) =
      interpolationSecantStep φ
        (interpolationSecantSequence φ a₀ a₁ n)
        (interpolationSecantSequence φ a₀ a₁ (n + 1)) := rfl

/-- Any sequence satisfying the interpolation-secant recurrence is the canonical recursively
generated interpolation-secant sequence from its first two terms. -/
theorem eq_interpolationSecantSequence_of_step_eq
    {φ : ℝ → ℝ} {α : ℕ → ℝ}
    (h_step :
      ∀ k : ℕ,
        α (k + 2) = interpolationSecantStep φ (α k) (α (k + 1))) :
    α = interpolationSecantSequence φ (α 0) (α 1) := by
  funext n
  exact Nat.twoStepInduction rfl rfl (fun k hk hk1 ↦ by
    rw [h_step k, interpolationSecantSequence_step_eq, hk, hk1]) n

/-- `IsValidInterpolationSecantRun φ αStar α` records that every active secant step of the run
`α` is genuinely defined before the sequence reaches the stationary point `αStar`. Once the run
has reached `αStar`, finite-termination tails are allowed to stay there without imposing further
nondegeneracy conditions on the totalized recurrence. -/
def IsValidInterpolationSecantRun (φ : ℝ → ℝ) (αStar : ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    α (k + 1) ≠ αStar →
      interpolationSecantStepDenominator φ (α k) (α (k + 1)) ≠ 0

/-- Helper for Chapter02 Theorem 2.4.1: if the right endpoint of the interpolation-secant update
is already a stationary point of `φ`, then the next secant step is exactly that same point. -/
lemma interpolationSecantStep_eq_self_of_stationary_right
    {φ : ℝ → ℝ} {x αStar : ℝ} (h_stationary : deriv φ αStar = 0) :
    interpolationSecantStep φ x αStar = αStar := by
  -- The update numerator vanishes because the derivative at the stationary point is zero.
  simp [interpolationSecantStep, interpolationSecantStepDenominator, h_stationary]

/-- Helper for Chapter02 Theorem 2.4.1: once the generated interpolation-secant sequence reaches
the stationary point `αStar`, every later iterate stays equal to `αStar`. -/
lemma interpolationSecantSequence_eq_stationary_of_hit
    {φ : ℝ → ℝ} {a₀ a₁ αStar : ℝ} {k : ℕ}
    (h_stationary : deriv φ αStar = 0)
    (h_hit : interpolationSecantSequence φ a₀ a₁ (k + 1) = αStar) :
    ∀ n : ℕ, k + 1 ≤ n → interpolationSecantSequence φ a₀ a₁ n = αStar := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  -- Induct forward from the first stationary iterate; the stationary-right-step rewrite keeps the
  -- entire tail fixed.
  induction m with
  | zero =>
      simpa using h_hit
  | succ m hm =>
      have hstep :
          interpolationSecantSequence φ a₀ a₁ (k + 1 + (m + 1)) =
            interpolationSecantStep φ
              (interpolationSecantSequence φ a₀ a₁ (k + m))
              (interpolationSecantSequence φ a₀ a₁ (k + 1 + m)) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          interpolationSecantSequence_step_eq φ a₀ a₁ (k + m)
      have hm' : interpolationSecantSequence φ a₀ a₁ (k + 1 + m) = αStar := by
        exact hm (Nat.le_add_right (k + 1) m)
      rw [hstep, hm']
      exact interpolationSecantStep_eq_self_of_stationary_right h_stationary

/-- Helper for Chapter02 Theorem 2.4.1: the difference `deriv φ y - deriv φ x` factors through
`iteratedDeriv 2 φ` at some intermediate point. -/
lemma deriv_sub_eq_iteratedDerivTwo_mul_sub_on_uIcc
    {φ : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 φ) {x y : ℝ} (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y, deriv φ y - deriv φ x = iteratedDeriv 2 φ ξ * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
  · have hcont : ContinuousOn (deriv φ) (Set.Icc x y) := by
      -- The derivative is continuous because `φ` is `C^3`.
      exact Continuous.continuousOn <| by
        simpa [iteratedDeriv_one] using
          h_smooth.continuous_iteratedDeriv 1 (by decide)
    have hdiff : DifferentiableOn ℝ (deriv φ) (Set.Ioo x y) := by
      -- The derivative is differentiable on the open interval for the same smoothness reason.
      exact Differentiable.differentiableOn <| by
        simpa [iteratedDeriv_one] using
          h_smooth.differentiable_iteratedDeriv 1 (by decide)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv φ) hxy_lt hcont hdiff
    refine ⟨ξ, by simpa [Set.uIoo_of_lt hxy_lt] using hξ, ?_⟩
    -- Clear the secant denominator to expose the textbook mean-value factorization.
    rw [show iteratedDeriv 2 φ ξ = deriv (deriv φ) ξ by
      simp [iteratedDeriv_succ]]
    have hxy_ne' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    exact ((eq_div_iff hxy_ne').mp hξeq).symm
  · have hcont : ContinuousOn (deriv φ) (Set.Icc y x) := by
      -- Swap the interval endpoints and reuse the same derivative regularity.
      exact Continuous.continuousOn <| by
        simpa [iteratedDeriv_one] using
          h_smooth.continuous_iteratedDeriv 1 (by decide)
    have hdiff : DifferentiableOn ℝ (deriv φ) (Set.Ioo y x) := by
      -- The open-interval differentiability is also symmetric in the endpoints.
      exact Differentiable.differentiableOn <| by
        simpa [iteratedDeriv_one] using
          h_smooth.differentiable_iteratedDeriv 1 (by decide)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv φ) hyx_lt hcont hdiff
    refine ⟨ξ, by simpa [Set.uIoo_of_gt hyx_lt] using hξ, ?_⟩
    have hrewrite : deriv φ x - deriv φ y = iteratedDeriv 2 φ ξ * (x - y) := by
      -- After reversing the interval, the mean-value identity has the same shape.
      rw [show iteratedDeriv 2 φ ξ = deriv (deriv φ) ξ by
        simp [iteratedDeriv_succ]]
      have hyx_ne' : x - y ≠ 0 := sub_ne_zero.mpr hxy
      exact ((eq_div_iff hyx_ne').mp hξeq).symm
    linarith

/-- Helper for Chapter02 Theorem 2.4.1: if `αStar` is stationary, then `deriv φ y` factors as
`iteratedDeriv 2 φ ξ * (y - αStar)` for some intermediate `ξ`. -/
lemma deriv_eq_iteratedDerivTwo_mul_sub_toStationary
    {φ : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 φ) {αStar y : ℝ}
    (h_stationary : deriv φ αStar = 0) (hy : y ≠ αStar) :
    ∃ ξ ∈ Set.uIoo αStar y, deriv φ y = iteratedDeriv 2 φ ξ * (y - αStar) := by
  obtain ⟨ξ, hξ, hξeq⟩ :=
    deriv_sub_eq_iteratedDerivTwo_mul_sub_on_uIcc h_smooth hy.symm
  -- Substitute the stationary derivative value to isolate `deriv φ y`.
  refine ⟨ξ, hξ, ?_⟩
  simpa [h_stationary] using hξeq

/-- Helper for Chapter02 Theorem 2.4.1: the interpolation-secant update differs from the right
endpoint by the expected normalized secant correction. -/
lemma interpolationSecantStep_sub_right
    {φ : ℝ → ℝ} {x y : ℝ} :
    interpolationSecantStep φ x y - y =
      -deriv φ y * (y - x) / interpolationSecantStepDenominator φ x y := by
  -- Expand the definition once; the remaining algebra is linear.
  simp [interpolationSecantStep, sub_eq_add_neg]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.1: the interpolation-secant update also differs from the
left endpoint by the derivative at the left endpoint divided by the secant denominator, once the
active secant denominator is known to be nonzero. -/
lemma interpolationSecantStep_sub_left
    {φ : ℝ → ℝ} {x y : ℝ}
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    interpolationSecantStep φ x y - x =
      -deriv φ x * (y - x) / interpolationSecantStepDenominator φ x y := by
  -- Route correction: unlike the right-endpoint identity, the left-endpoint formula is false for
  -- the totalized `0` denominator, so we prove it only under the valid-step hypothesis `hdenom`.
  calc
    interpolationSecantStep φ x y - x =
        (interpolationSecantStep φ x y - y) + (y - x) := by ring
    _ =
        -deriv φ y * (y - x) / interpolationSecantStepDenominator φ x y + (y - x) := by
          rw [interpolationSecantStep_sub_right]
    _ = -deriv φ x * (y - x) / interpolationSecantStepDenominator φ x y := by
          field_simp [interpolationSecantStepDenominator, hdenom]
          simp [interpolationSecantStepDenominator]
          ring

/-- Helper for Chapter02 Theorem 2.4.1: a nonzero active secant denominator forces the two
current interpolation nodes to be distinct. -/
lemma ne_of_interpolationSecantStepDenominator_ne_zero
    {φ : ℝ → ℝ} {x y : ℝ}
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    x ≠ y := by
  -- If the nodes coincided, then the derivative difference in the denominator would vanish.
  intro hxy
  apply hdenom
  simp [interpolationSecantStepDenominator, hxy]

/-- Helper for Chapter02 Theorem 2.4.1: under a valid secant step, hitting the right endpoint is
equivalent to the right endpoint already being stationary for `φ`. -/
lemma interpolationSecantStep_eq_right_iff
    {φ : ℝ → ℝ} {x y : ℝ}
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    interpolationSecantStep φ x y = y ↔ deriv φ y = 0 := by
  constructor
  · intro hstep
    -- Rewrite the right-endpoint displacement and clear the nonzero secant denominator.
    have hstepSub : interpolationSecantStep φ x y - y = 0 := by simp [hstep]
    rw [interpolationSecantStep_sub_right] at hstepSub
    have hxy : y - x ≠ 0 :=
      sub_ne_zero.mpr (ne_of_interpolationSecantStepDenominator_ne_zero hdenom).symm
    have hnum : -deriv φ y * (y - x) = 0 :=
      (div_eq_zero_iff.mp hstepSub).resolve_right hdenom
    have hnum' : deriv φ y * (y - x) = 0 := by nlinarith
    exact (mul_eq_zero.mp hnum').resolve_right hxy
  · intro hstationary
    -- A stationary right endpoint makes the normalized secant correction vanish.
    have hstepSub : interpolationSecantStep φ x y - y = 0 := by
      rw [interpolationSecantStep_sub_right, hstationary, neg_zero, zero_mul, zero_div]
    linarith

/-- Helper for Chapter02 Theorem 2.4.1: under a valid secant step, hitting the left endpoint is
equivalent to the left endpoint already being stationary for `φ`. -/
lemma interpolationSecantStep_eq_left_iff
    {φ : ℝ → ℝ} {x y : ℝ}
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    interpolationSecantStep φ x y = x ↔ deriv φ x = 0 := by
  constructor
  · intro hstep
    -- Rewrite the left-endpoint displacement and clear the same nonzero denominator.
    have hstepSub : interpolationSecantStep φ x y - x = 0 := by simp [hstep]
    rw [interpolationSecantStep_sub_left hdenom] at hstepSub
    have hxy : y - x ≠ 0 :=
      sub_ne_zero.mpr (ne_of_interpolationSecantStepDenominator_ne_zero hdenom).symm
    have hnum : -deriv φ x * (y - x) = 0 :=
      (div_eq_zero_iff.mp hstepSub).resolve_right hdenom
    have hnum' : deriv φ x * (y - x) = 0 := by nlinarith
    exact (mul_eq_zero.mp hnum').resolve_right hxy
  · intro hstationary
    -- The left-endpoint formula becomes zero once `deriv φ x = 0`.
    have hstepSub : interpolationSecantStep φ x y - x = 0 := by
      rw [interpolationSecantStep_sub_left hdenom, hstationary, neg_zero, zero_mul, zero_div]
    linarith

/-- Helper for Chapter02 Theorem 2.4.1: the interpolation-secant update is the zero of the affine
secant interpolant to `deriv φ` through the two active nodes. -/
lemma interpolationSecantStep_zeroes_affineSecant
    {φ : ℝ → ℝ} {x y : ℝ}
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    (y - interpolationSecantStep φ x y) * deriv φ x +
        (interpolationSecantStep φ x y - x) * deriv φ y = 0 := by
  -- Route correction: record the secant-root identity once so the later residual lemma can work
  -- with a stable affine-normal form instead of repeatedly expanding the raw update formula.
  rw [show y - interpolationSecantStep φ x y =
      -(interpolationSecantStep φ x y - y) by ring]
  rw [interpolationSecantStep_sub_right, interpolationSecantStep_sub_left hdenom]
  field_simp [interpolationSecantStepDenominator, hdenom]
  ring

/-- Helper for Chapter02 Theorem 2.4.1: after removing the stationary-point factor
`z - αStar`, the interpolation-secant error is exactly the secant difference of the quotient
`deriv φ z / (z - αStar)`. -/
lemma interpolationSecant_error_mul_derivDiff_eq_stationarySlopeDiff
    {φ : ℝ → ℝ} {αStar x y : ℝ}
    (hx : x ≠ αStar) (hy : y ≠ αStar)
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    (interpolationSecantStep φ x y - αStar) * (deriv φ y - deriv φ x) =
      (deriv φ y / (y - αStar) - deriv φ x / (x - αStar)) *
        (y - αStar) * (x - αStar) := by
  -- Route correction: rewrite the secant step through the affine-secant root identity, then
  -- clear the fixed stationary factors instead of chasing a residual formula at the new step.
  have hsecant := interpolationSecantStep_zeroes_affineSecant hdenom
  have hxSub : x - αStar ≠ 0 := sub_ne_zero.mpr hx
  have hySub : y - αStar ≠ 0 := sub_ne_zero.mpr hy
  field_simp [hxSub, hySub]
  ring_nf
  linarith [hsecant]

/-- Helper for Chapter02 Theorem 2.4.1: combining the stationary-slope normalization with the
mean-value factorization of `deriv φ y - deriv φ x` produces the exact one-step error identity up
to one remaining secant quotient of the stationary-slope function. -/
lemma interpolationSecant_error_mul_iteratedDerivTwo_eq_stationarySlopeDiff
    {φ : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 φ) {αStar x y : ℝ}
    (hx : x ≠ αStar) (hy : y ≠ αStar)
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0) :
    ∃ ξ ∈ Set.uIoo x y,
      (interpolationSecantStep φ x y - αStar) * (iteratedDeriv 2 φ ξ * (y - x)) =
        (deriv φ y / (y - αStar) - deriv φ x / (x - αStar)) *
          (y - αStar) * (x - αStar) := by
  have hxy : x ≠ y := ne_of_interpolationSecantStepDenominator_ne_zero hdenom
  obtain ⟨ξ, hξ, hξeq⟩ :=
    deriv_sub_eq_iteratedDerivTwo_mul_sub_on_uIcc h_smooth hxy
  refine ⟨ξ, hξ, ?_⟩
  -- Replace the derivative difference by the mean-value witness from the previous lemma.
  calc
    (interpolationSecantStep φ x y - αStar) * (iteratedDeriv 2 φ ξ * (y - x))
        = (interpolationSecantStep φ x y - αStar) * (deriv φ y - deriv φ x) := by
            rw [hξeq]
    _ = (deriv φ y / (y - αStar) - deriv φ x / (x - αStar)) *
          (y - αStar) * (x - αStar) :=
          interpolationSecant_error_mul_derivDiff_eq_stationarySlopeDiff hx hy hdenom

/-- Helper for Chapter02 Theorem 2.4.1: away from the stationary point `αStar`, the canonical
`dslope` quotient of `deriv φ` is exactly the normalized stationary quotient
`deriv φ z / (z - αStar)`. -/
lemma dslope_deriv_eq_stationaryQuotient
    {φ : ℝ → ℝ} {αStar z : ℝ}
    (h_stationary : deriv φ αStar = 0) (hz : z ≠ αStar) :
    dslope (deriv φ) αStar z = deriv φ z / (z - αStar) := by
  -- Away from `αStar`, `dslope` is the ordinary secant quotient, and the base derivative
  -- disappears because `αStar` is stationary.
  rw [dslope_of_ne (deriv φ) hz, slope_def_field, h_stationary]
  ring

/-- Helper for Chapter02 Theorem 2.4.1: once `iteratedDeriv 2 φ` is known to stay nonzero on the
active secant interval, the normalized stationary-slope identity becomes the exact one-step error
recurrence in the canonical `dslope`/`slope` language. -/
lemma interpolationSecant_errorEq_dslopeQuotient_mul
    {φ : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 φ) {αStar x y : ℝ}
    (h_stationary : deriv φ αStar = 0)
    (hx : x ≠ αStar) (hy : y ≠ αStar)
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0)
    (hiter2_ne : ∀ ξ ∈ Set.uIoo x y, iteratedDeriv 2 φ ξ ≠ 0) :
    ∃ ξ ∈ Set.uIoo x y,
      interpolationSecantStep φ x y - αStar =
        (slope (dslope (deriv φ) αStar) x y / iteratedDeriv 2 φ ξ) *
          (y - αStar) * (x - αStar) := by
  have hxy : x ≠ y := ne_of_interpolationSecantStepDenominator_ne_zero hdenom
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨ξ, hξ, hξeq⟩ :=
    interpolationSecant_error_mul_iteratedDerivTwo_eq_stationarySlopeDiff
      h_smooth hx hy hdenom
  have hiter2ξ_ne : iteratedDeriv 2 φ ξ ≠ 0 := hiter2_ne ξ hξ
  have hslope_mul :
      slope (dslope (deriv φ) αStar) x y * (y - x) =
        deriv φ y / (y - αStar) - deriv φ x / (x - αStar) := by
    -- Rewrite both `dslope` endpoint values back to the stationary quotient before clearing the
    -- secant denominator `(y - x)`.
    rw [slope_def_field,
      dslope_deriv_eq_stationaryQuotient h_stationary hy,
      dslope_deriv_eq_stationaryQuotient h_stationary hx]
    field_simp [hyx_ne]
  refine ⟨ξ, hξ, ?_⟩
  have hmul :
      (interpolationSecantStep φ x y - αStar) * iteratedDeriv 2 φ ξ =
        slope (dslope (deriv φ) αStar) x y * (y - αStar) * (x - αStar) := by
    -- First cancel the nonzero secant spacing `(y - x)`; this leaves exactly the coefficient
    -- form needed for the later product recurrence.
    apply (mul_right_cancel₀ hyx_ne)
    calc
      ((interpolationSecantStep φ x y - αStar) * iteratedDeriv 2 φ ξ) * (y - x) =
          (interpolationSecantStep φ x y - αStar) * (iteratedDeriv 2 φ ξ * (y - x)) := by
            ring
      _ = (deriv φ y / (y - αStar) - deriv φ x / (x - αStar)) *
            (y - αStar) * (x - αStar) := hξeq
      _ = (slope (dslope (deriv φ) αStar) x y * (y - αStar) * (x - αStar)) * (y - x) := by
            calc
              (deriv φ y / (y - αStar) - deriv φ x / (x - αStar)) *
                  (y - αStar) * (x - αStar) =
                  (slope (dslope (deriv φ) αStar) x y * (y - x)) *
                    (y - αStar) * (x - αStar) := by
                      rw [hslope_mul]
              _ = (slope (dslope (deriv φ) αStar) x y * (y - αStar) * (x - αStar)) *
                    (y - x) := by
                      ring
  -- Now divide by the nonzero second-derivative factor furnished by the local interval
  -- hypothesis.
  have hdiv :
      interpolationSecantStep φ x y - αStar =
        (slope (dslope (deriv φ) αStar) x y * (y - αStar) * (x - αStar)) /
          iteratedDeriv 2 φ ξ := by
    exact (eq_div_iff hiter2ξ_ne).2 hmul
  calc
    interpolationSecantStep φ x y - αStar =
        (slope (dslope (deriv φ) αStar) x y * (y - αStar) * (x - αStar)) /
          iteratedDeriv 2 φ ξ := hdiv
    _ =
        (slope (dslope (deriv φ) αStar) x y / iteratedDeriv 2 φ ξ) *
          (y - αStar) * (x - αStar) := by
            field_simp [hiter2ξ_ne]

/-- Helper for Chapter02 Theorem 2.4.1: continuity of `iteratedDeriv 2 φ` at the nondegenerate
stationary point `αStar` gives a small neighborhood where the second derivative stays uniformly
away from `0` and remains uniformly bounded. -/
lemma exists_localIteratedDerivTwoBounds
    {φ : ℝ → ℝ} {αStar : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0) :
    ∃ δ > 0, ∃ m > 0, ∃ M > 0,
      ∀ z : ℝ, |z - αStar| < δ →
        m ≤ |iteratedDeriv 2 φ z| ∧ |iteratedDeriv 2 φ z| ≤ M := by
  let A : ℝ := |iteratedDeriv 2 φ αStar|
  have hA_pos : 0 < A := abs_pos.mpr h_nondegenerate
  have hcont :
      ContinuousAt (iteratedDeriv 2 φ) αStar := by
    simpa using (h_smooth.continuous_iteratedDeriv 2 (by decide)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (A / 2) (by positivity)
  refine ⟨δ, hδ_pos, A / 2, by positivity, 3 * A / 2, by positivity, ?_⟩
  intro z hz
  have hclose :
      |iteratedDeriv 2 φ z - iteratedDeriv 2 φ αStar| < A / 2 := by
    simpa [Real.dist_eq, A] using hδ (by simpa [Real.dist_eq] using hz)
  have habs_close :
      |(|iteratedDeriv 2 φ z| - |iteratedDeriv 2 φ αStar|)| < A / 2 := by
    -- The absolute-value difference inherits the same local continuity control.
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hclose
  constructor
  · -- The reverse triangle inequality converts the continuity estimate into a positive lower
    -- bound for the local second derivative.
    have hleft :
        -(A / 2) < |iteratedDeriv 2 φ z| - |iteratedDeriv 2 φ αStar| := by
      exact (abs_lt.mp habs_close).1
    simpa [A] using (show A / 2 ≤ |iteratedDeriv 2 φ z| by nlinarith)
  · -- The ordinary triangle inequality gives the matching local upper bound.
    have hupper :
        |iteratedDeriv 2 φ z| ≤
          |iteratedDeriv 2 φ z - iteratedDeriv 2 φ αStar| + A := by
      calc
        |iteratedDeriv 2 φ z| =
            |(iteratedDeriv 2 φ z - iteratedDeriv 2 φ αStar) + iteratedDeriv 2 φ αStar| := by ring
        _ ≤ |iteratedDeriv 2 φ z - iteratedDeriv 2 φ αStar| + |iteratedDeriv 2 φ αStar| :=
              abs_add_le _ _
        _ = |iteratedDeriv 2 φ z - iteratedDeriv 2 φ αStar| + A := by simp [A]
    simpa using (show |iteratedDeriv 2 φ z| ≤ 3 * A / 2 by nlinarith)

/-- Helper for Chapter02 Theorem 2.4.1: continuity of `iteratedDeriv 3 φ` near `αStar` gives a
small neighborhood where the third derivative is uniformly bounded. -/
lemma exists_localIteratedDerivThreeBound
    {φ : ℝ → ℝ} {αStar : ℝ}
    (h_smooth : ContDiff ℝ 3 φ) :
    ∃ δ > 0, ∃ M > 0,
      ∀ z : ℝ, |z - αStar| < δ → |iteratedDeriv 3 φ z| ≤ M := by
  let A : ℝ := |iteratedDeriv 3 φ αStar|
  have hcont :
      ContinuousAt (iteratedDeriv 3 φ) αStar := by
    simpa using (h_smooth.continuous_iteratedDeriv 3 (by decide)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont 1 zero_lt_one
  refine ⟨δ, hδ_pos, A + 1, by positivity, ?_⟩
  intro z hz
  have hclose :
      |iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar| < 1 := by
    simpa [Real.dist_eq, A] using hδ (by simpa [Real.dist_eq] using hz)
  have hupper :
      |iteratedDeriv 3 φ z| ≤
        |iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar| + A := by
    -- The local oscillation estimate controls the third derivative by its center value.
    calc
      |iteratedDeriv 3 φ z| =
          |(iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar) + iteratedDeriv 3 φ αStar| := by ring
      _ ≤ |iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar| + |iteratedDeriv 3 φ αStar| := by
            exact abs_add_le _ _
      _ = |iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar| + A := by simp [A]
  simpa [A] using (show |iteratedDeriv 3 φ z| ≤ A + 1 by nlinarith)

/-- Helper for Chapter02 Theorem 2.4.1: if `iteratedDeriv 3 φ αStar` is nonzero, continuity of
`iteratedDeriv 3 φ` gives a small neighborhood where the third derivative stays uniformly away
from `0`. -/
lemma exists_localIteratedDerivThreeLowerBound
    {φ : ℝ → ℝ} {αStar : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (h_cubic : iteratedDeriv 3 φ αStar ≠ 0) :
    ∃ δ > 0, ∃ m > 0,
      ∀ z : ℝ, |z - αStar| < δ → m ≤ |iteratedDeriv 3 φ z| := by
  let A : ℝ := |iteratedDeriv 3 φ αStar|
  have hA_pos : 0 < A := abs_pos.mpr h_cubic
  have hcont :
      ContinuousAt (iteratedDeriv 3 φ) αStar := by
    simpa using (h_smooth.continuous_iteratedDeriv' 3).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (A / 2) (by positivity)
  refine ⟨δ, hδ_pos, A / 2, by positivity, ?_⟩
  intro z hz
  have hclose :
      |iteratedDeriv 3 φ z - iteratedDeriv 3 φ αStar| < A / 2 := by
    simpa [Real.dist_eq, A] using hδ (by simpa [Real.dist_eq] using hz)
  have habs_close :
      |(|iteratedDeriv 3 φ z| - |iteratedDeriv 3 φ αStar|)| < A / 2 := by
    -- The absolute-value difference inherits the same local continuity control.
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hclose
  have hleft :
      -(A / 2) < |iteratedDeriv 3 φ z| - |iteratedDeriv 3 φ αStar| := by
    exact (abs_lt.mp habs_close).1
  simpa [A] using (show A / 2 ≤ |iteratedDeriv 3 φ z| by nlinarith)

/-- Helper for Chapter02 Theorem 2.4.1: shrink the neighborhood of `αStar` once so the second
derivative stays uniformly away from `0`, the second and third derivatives stay uniformly
bounded, and the textbook recurrence constant `M₃ / (2 m₂)` times the radius is strictly less
than `1`. -/
lemma exists_localInterpolationSecantBasin
    {φ : ℝ → ℝ} {αStar : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0) :
    ∃ δ > 0, ∃ m₂ > 0, ∃ M₂ > 0, ∃ M₃ > 0,
      (∀ z : ℝ, |z - αStar| < δ →
        m₂ ≤ |iteratedDeriv 2 φ z| ∧ |iteratedDeriv 2 φ z| ≤ M₂) ∧
      (∀ z : ℝ, |z - αStar| < δ → |iteratedDeriv 3 φ z| ≤ M₃) ∧
      (M₃ / (2 * m₂)) * δ < 1 := by
  rcases exists_localIteratedDerivTwoBounds
      h_smooth h_nondegenerate with
    ⟨δ₂, hδ₂_pos, m₂, hm₂_pos, M₂, hM₂_pos, hiter2_bounds⟩
  rcases exists_localIteratedDerivThreeBound
      h_smooth with
    ⟨δ₃, hδ₃_pos, M₃, hM₃_pos, hiter3_bounds⟩
  let K : ℝ := M₃ / (2 * m₂)
  let δ : ℝ := min δ₂ (min δ₃ (1 / (K + 1)))
  have hK_nonneg : 0 ≤ K := by
    -- The recurrence coefficient is nonnegative because both derivative bounds are positive.
    exact div_nonneg hM₃_pos.le (mul_nonneg (by norm_num) hm₂_pos.le)
  have hK_add_pos : 0 < K + 1 := by
    linarith
  have hδ_pos : 0 < δ := by
    -- Intersect the derivative-control radii with one extra radius that enforces `K * δ < 1`.
    refine lt_min hδ₂_pos ?_
    refine lt_min hδ₃_pos ?_
    exact one_div_pos.mpr hK_add_pos
  refine ⟨δ, hδ_pos, m₂, hm₂_pos, M₂, hM₂_pos, M₃, hM₃_pos, ?_, ?_, ?_⟩
  · intro z hz
    -- The second-derivative bounds survive the radius shrink because `δ ≤ δ₂`.
    exact hiter2_bounds z (lt_of_lt_of_le hz (min_le_left _ _))
  · intro z hz
    -- The third-derivative bound survives the same radius shrink because `δ ≤ δ₃`.
    exact hiter3_bounds z (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _)))
  · have hδ_le : δ ≤ 1 / (K + 1) := by
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hK_fraction_lt_one : K * (1 / (K + 1)) < 1 := by
      -- The extra radius factor ensures `K/(K+1) < 1`.
      have hcalc : K / (K + 1) < 1 := by
        exact (div_lt_one hK_add_pos).2 (by linarith)
      simpa [div_eq_mul_inv, K] using hcalc
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hδ_le hK_nonneg) hK_fraction_lt_one

/-- Helper for Chapter02 Theorem 2.4.1: every point in the open interval between two basin points
remains in the same symmetric basin. -/
lemma abs_sub_lt_of_mem_uIoo_of_abs_sub_lt
    {αStar δ x y ξ : ℝ}
    (hx : |x - αStar| < δ)
    (hy : |y - αStar| < δ)
    (hξ : ξ ∈ Set.uIoo x y) :
    |ξ - αStar| < δ := by
  have hx_bounds := abs_lt.mp hx
  have hy_bounds := abs_lt.mp hy
  rcases le_total x y with hxy | hyx
  · have hξ_bounds : x < ξ ∧ ξ < y := by
      simpa [Set.uIoo, min_eq_left hxy, max_eq_right hxy] using hξ
    exact abs_lt.mpr <| by
      constructor <;> linarith
  · have hξ_bounds : y < ξ ∧ ξ < x := by
      simpa [Set.uIoo, min_eq_right hyx, max_eq_left hyx] using hξ
    exact abs_lt.mpr <| by
      constructor <;> linarith

/-- Helper for Chapter02 Theorem 2.4.1: a point in the closed interval between two basin nodes
stays within the larger of the two endpoint errors from `αStar`. -/
lemma abs_sub_le_max_abs_sub_of_mem_uIcc
    {αStar x y ξ : ℝ}
    (hξ : ξ ∈ Set.uIcc x y) :
    |ξ - αStar| ≤ max |x - αStar| |y - αStar| := by
  let M : ℝ := max |x - αStar| |y - αStar|
  have hx_bounds : -M ≤ x - αStar ∧ x - αStar ≤ M := by
    exact abs_le.mp (le_max_left _ _)
  have hy_bounds : -M ≤ y - αStar ∧ y - αStar ≤ M := by
    exact abs_le.mp (le_max_right _ _)
  rcases le_total x y with hxy | hyx
  · have hξ_bounds : x ≤ ξ ∧ ξ ≤ y := by
      simpa [Set.uIcc, min_eq_left hxy, max_eq_right hxy] using hξ
    exact abs_le.mpr <| by
      constructor <;> linarith
  · have hξ_bounds : y ≤ ξ ∧ ξ ≤ x := by
      simpa [Set.uIcc, min_eq_right hyx, max_eq_left hyx] using hξ
    exact abs_le.mpr <| by
      constructor <;> linarith

/-- Helper for Chapter02 Theorem 2.4.1: the three-point divided difference of a scalar function is
invariant under swapping the first two nodes. Written in `dslope`/`slope` form, this is the basic
permutation transport needed before applying an ordered double-Rolle argument. -/
lemma slope_dslope_swap
    {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    slope (dslope f a) b c = slope (dslope f b) a c := by
  -- Rewrite all `dslope` terms away from their diagonal points, then clear the common
  -- denominator of the symmetric second divided difference.
  rw [slope_def_field, slope_def_field,
    dslope_of_ne f (show c ≠ a from hac.symm),
    dslope_of_ne f (show b ≠ a from hab.symm),
    dslope_of_ne f (show c ≠ b from hbc.symm),
    dslope_of_ne f (show a ≠ b from hab)]
  simp_rw [slope_def_field]
  field_simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.1: the same three-point divided difference is invariant under
cyclic permutation of its three sample nodes. This packages the permutation bookkeeping needed to
move an unordered secant window into the ordered Rolle configuration. -/
lemma slope_dslope_cycle
    {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    slope (dslope f a) b c = slope (dslope f c) a b := by
  -- Combine the swap symmetry with the outer secant symmetry to cycle the three nodes.
  calc
    slope (dslope f a) b c = slope (dslope f b) a c := by
      rw [slope_dslope_swap hab hac hbc]
    _ = slope (dslope f b) c a := by
      rw [slope_comm]
    _ = slope (dslope f c) b a := by
      rw [slope_dslope_swap hbc hab.symm hac.symm]
    _ = slope (dslope f c) a b := by
      rw [slope_comm]

/-- Helper for Chapter02 Theorem 2.4.1: the quadratic polynomial through the three sample values
`(a, f a)`, `(b, f b)`, and `(c, f c)` written with leading coefficient
`slope (dslope f a) b c`. -/
def threePointInterpolant
    (f : ℝ → ℝ) (a b c : ℝ) : ℝ → ℝ :=
  let D := slope (dslope f a) b c
  let N := D * (a + b) - slope f a b
  let C := f a - D * a ^ 2 + N * a
  fun x ↦ D * x ^ 2 - N * x + C

/-- Helper for Chapter02 Theorem 2.4.1: the three-point interpolant is normalized so that it
matches the left sample value exactly. -/
lemma threePointInterpolant_apply_left
    {f : ℝ → ℝ} {a b c : ℝ} :
    threePointInterpolant f a b c a = f a := by
  -- The constant coefficient was chosen so the interpolant is anchored at the left node.
  simp [threePointInterpolant]

/-- Helper for Chapter02 Theorem 2.4.1: the same three-point interpolant also matches the middle
sample value. -/
lemma threePointInterpolant_apply_middle
    {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≠ b) :
    threePointInterpolant f a b c b = f b := by
  let D := slope (dslope f a) b c
  let N := D * (a + b) - slope f a b
  let C := f a - D * a ^ 2 + N * a
  have hpoly :
      threePointInterpolant f a b c =
        fun x : ℝ ↦ D * x ^ 2 - N * x + C := by
    funext x
    simp [threePointInterpolant, D, N, C]
  rw [hpoly]
  calc
    D * b ^ 2 - N * b + C = f a + (b - a) * (D * (a + b) - N) := by
      simp [C]
      ring
    _ = f a + (b - a) * slope f a b := by
      simp [N]
    _ = f a + (b - a) * ((f b - f a) / (b - a)) := by
      rw [slope_def_field]
    _ = f b := by
      field_simp [sub_ne_zero.mpr hab.symm]
      ring

/-- Helper for Chapter02 Theorem 2.4.1: the three-point interpolant also matches the right
sample value. -/
lemma threePointInterpolant_apply_right
    {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    threePointInterpolant f a b c c = f c := by
  let D := slope (dslope f a) b c
  let N := D * (a + b) - slope f a b
  let C := f a - D * a ^ 2 + N * a
  have hpoly :
      threePointInterpolant f a b c =
        fun x : ℝ ↦ D * x ^ 2 - N * x + C := by
    funext x
    simp [threePointInterpolant, D, N, C]
  have hSlopeAc :
      D * (a + c) - N = slope f a c := by
    calc
      D * (a + c) - N = D * (c - b) + slope f a b := by
        simp [N]
        ring
      _ = slope f a c := by
        simp [D, slope_def_field,
          dslope_of_ne f hac.symm,
          dslope_of_ne f hab.symm]
        field_simp [sub_ne_zero.mpr hbc.symm]
        ring
  rw [hpoly]
  calc
    D * c ^ 2 - N * c + C = f a + (c - a) * (D * (a + c) - N) := by
      simp [C]
      ring
    _ = f a + (c - a) * slope f a c := by
      rw [hSlopeAc]
    _ = f a + (c - a) * ((f c - f a) / (c - a)) := by
      rw [slope_def_field]
    _ = f c := by
      field_simp [sub_ne_zero.mpr hac.symm]
      ring

/-- Helper for Chapter02 Theorem 2.4.1: differentiating the three-point interpolant gives the
expected affine derivative with constant quadratic coefficient. -/
lemma deriv_threePointInterpolant
    {f : ℝ → ℝ} {a b c : ℝ} :
    deriv (threePointInterpolant f a b c) =
      fun x ↦
        2 * slope (dslope f a) b c * x -
          (slope (dslope f a) b c * (a + b) - slope f a b) := by
  let D := slope (dslope f a) b c
  let N := D * (a + b) - slope f a b
  let C := f a - D * a ^ 2 + N * a
  have hpoly :
      threePointInterpolant f a b c =
        fun x : ℝ ↦ D * x ^ 2 - N * x + C := by
    funext x
    simp [threePointInterpolant, D, N, C]
  rw [hpoly]
  funext x
  have hsquareRaw : HasDerivAt (id * id) (x + x) x := by
    simpa using (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hsquare : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    -- Repackage the product rule as the standard square derivative.
    convert hsquareRaw using 1
    · funext y
      simp [pow_two]
    · ring
  have hderiv :
      HasDerivAt (fun y : ℝ ↦ D * y ^ 2 - N * y + C) (2 * D * x - N) x := by
    -- The interpolant derivative is affine because the coefficients are constants in `x`.
    simpa [sub_eq_add_neg, two_mul, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm,
      D, N, C] using
      ((hsquare.const_mul D).sub ((hasDerivAt_id x).const_mul N)).add_const C
  simpa [D, N] using hderiv.deriv

/-- Helper for Chapter02 Theorem 2.4.1: the second derivative of the three-point interpolant is
the constant `2 * slope (dslope f a) b c`. -/
lemma iteratedDerivTwo_threePointInterpolant
    {f : ℝ → ℝ} {a b c : ℝ} :
    iteratedDeriv 2 (threePointInterpolant f a b c) =
      fun _ ↦ 2 * slope (dslope f a) b c := by
  -- Differentiate the affine first derivative once more.
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_threePointInterpolant]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.1: on an ordered three-point window, the symmetric second
divided difference of `deriv φ` is exactly half of `iteratedDeriv 3 φ` at an intermediate point. -/
lemma slope_dslope_eq_half_iteratedDerivThree_ordered
    {φ : ℝ → ℝ} {u v w : ℝ}
    (huv : u < v) (hvw : v < w)
    (h_smooth : ContDiff ℝ 3 φ) :
    ∃ ξ ∈ Set.Ioo u w,
      slope (dslope (deriv φ) u) v w = iteratedDeriv 3 φ ξ / 2 := by
  let p := threePointInterpolant (deriv φ) u v w
  let g : ℝ → ℝ := deriv φ - p
  have huw : u ≠ w := by
    linarith
  have hp_smooth : ContDiff ℝ 2 p := by
    rw [show p = threePointInterpolant (deriv φ) u v w by rfl]
    fun_prop [threePointInterpolant]
  have hg_smooth : ContDiff ℝ 2 g := by
    -- The interpolation error inherits the same `C²` regularity as `deriv φ`.
    change ContDiff ℝ 2 (fun x ↦ deriv φ x - p x)
    simpa using (ContDiff.deriv' h_smooth).sub hp_smooth
  have hg_left : g u = 0 := by
    -- The interpolation error vanishes at the left node by construction.
    simp [g, p, threePointInterpolant_apply_left]
  have hg_middle : g v = 0 := by
    -- The same exact interpolation property holds at the middle node.
    simpa [g, p] using
      sub_eq_zero.mpr
        (threePointInterpolant_apply_middle
          huv.ne).symm
  have hg_right : g w = 0 := by
    -- And likewise at the right node.
    simpa [g, p] using
      sub_eq_zero.mpr
        (threePointInterpolant_apply_right
          huv.ne huw hvw.ne).symm
  obtain ⟨c₁, hc₁, hc₁zero⟩ :=
    exists_deriv_eq_zero huv hg_smooth.continuous.continuousOn
      (by simpa [hg_left] using hg_middle.symm)
  obtain ⟨c₂, hc₂, hc₂zero⟩ :=
    exists_deriv_eq_zero hvw hg_smooth.continuous.continuousOn
      (by simpa [hg_middle] using hg_right.symm)
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hg_deriv_cont : Continuous (deriv g) := by
    -- A `C²` interpolation error has continuous first derivative.
    simpa [iteratedDeriv_one] using hg_smooth.continuous_iteratedDeriv 1 (by decide)
  obtain ⟨ξ, hξ, hξzero⟩ :=
    exists_deriv_eq_zero hc12 hg_deriv_cont.continuousOn
      (by simpa [hc₁zero] using hc₂zero.symm)
  have hsub :
      iteratedDeriv 2 g ξ = iteratedDeriv 2 (deriv φ) ξ - iteratedDeriv 2 p ξ := by
    -- Rewrite the second derivative of the interpolation error as a difference.
    simpa [g] using
      (iteratedDeriv_sub
        (ContDiff.deriv' h_smooth).contDiffAt hp_smooth.contDiffAt)
  have hp_second :
      iteratedDeriv 2 p ξ = 2 * slope (dslope (deriv φ) u) v w := by
    -- The interpolant has constant second derivative equal to twice the divided difference.
    simpa [p] using
      congrArg (fun f : ℝ → ℝ ↦ f ξ)
        iteratedDerivTwo_threePointInterpolant
  have hsecond_zero : iteratedDeriv 2 g ξ = 0 := by
    -- The second Rolle step produces a zero of the second derivative.
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one] using hξzero
  have hcore :
      iteratedDeriv 3 φ ξ - 2 * slope (dslope (deriv φ) u) v w = 0 := by
    calc
      iteratedDeriv 3 φ ξ - 2 * slope (dslope (deriv φ) u) v w
          = iteratedDeriv 2 (deriv φ) ξ - iteratedDeriv 2 p ξ := by
              rw [hp_second]
              simp [iteratedDeriv_succ]
      _ = iteratedDeriv 2 g ξ := by
            rw [hsub]
      _ = 0 := hsecond_zero
  refine ⟨ξ, ⟨lt_trans hc₁.1 hξ.1, lt_trans hξ.2 hc₂.2⟩, ?_⟩
  linarith

/-- Helper for Chapter02 Theorem 2.4.1: for any two basin points `x` and `y`, the symmetric
second divided difference `slope (dslope (deriv φ) αStar) x y` is still half of
`iteratedDeriv 3 φ` at some witness that stays in the same basin. -/
lemma slope_dslope_eq_half_iteratedDerivThree_of_abs_sub_lt
    {φ : ℝ → ℝ} {αStar δ x y : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (_hx : |x - αStar| < δ) (_hy : |y - αStar| < δ)
    (hxne : x ≠ αStar) (hyne : y ≠ αStar) (hxy : x ≠ y) :
    ∃ ξ : ℝ,
      |ξ - αStar| ≤ max |x - αStar| |y - αStar| ∧
        slope (dslope (deriv φ) αStar) x y = iteratedDeriv 3 φ ξ / 2 := by
  rcases lt_or_gt_of_ne hxne.symm with hx_lt | hx_gt
  · rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
    · have hordered :
          ∃ ξ ∈ Set.Ioo αStar y,
            slope (dslope (deriv φ) αStar) x y = iteratedDeriv 3 φ ξ / 2 :=
          slope_dslope_eq_half_iteratedDerivThree_ordered hx_lt hxy_lt h_smooth
      rcases hordered with ⟨ξ, hξ, hEq⟩
      have hξuIoo : ξ ∈ Set.uIoo αStar y := by
        simpa [Set.uIoo_of_lt (lt_trans hx_lt hxy_lt)] using hξ
      have hξuIcc : ξ ∈ Set.uIcc αStar y := Set.uIoo_subset_uIcc_self hξuIoo
      refine ⟨ξ, ?_, hEq⟩
      exact
        le_trans
          (abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc)
          (by simp)
    · by_cases hαy : αStar < y
      · have hordered :
            ∃ ξ ∈ Set.Ioo αStar x,
              slope (dslope (deriv φ) αStar) y x = iteratedDeriv 3 φ ξ / 2 :=
            slope_dslope_eq_half_iteratedDerivThree_ordered hαy hyx_lt h_smooth
        rcases hordered with ⟨ξ, hξ, hEq⟩
        have hξuIoo : ξ ∈ Set.uIoo αStar x := by
          simpa [Set.uIoo_of_lt (lt_trans hαy hyx_lt)] using hξ
        have hξuIcc : ξ ∈ Set.uIcc αStar x := Set.uIoo_subset_uIcc_self hξuIoo
        refine ⟨ξ, ?_, ?_⟩
        · exact
            le_trans
              (abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc)
              (by simp)
        calc
          slope (dslope (deriv φ) αStar) x y
              = slope (dslope (deriv φ) αStar) y x := by rw [slope_comm]
          _ = iteratedDeriv 3 φ ξ / 2 := hEq
      · have hy_lt : y < αStar := lt_of_le_of_ne (le_of_not_gt hαy) hyne
        have hordered :
            ∃ ξ ∈ Set.Ioo y x,
              slope (dslope (deriv φ) y) αStar x = iteratedDeriv 3 φ ξ / 2 :=
            slope_dslope_eq_half_iteratedDerivThree_ordered hy_lt hx_lt h_smooth
        rcases hordered with ⟨ξ, hξ, hEq⟩
        have hξuIoo : ξ ∈ Set.uIoo y x := by
          simpa [Set.uIoo_of_lt (lt_trans hy_lt hx_lt)] using hξ
        have hξuIcc : ξ ∈ Set.uIcc y x := Set.uIoo_subset_uIcc_self hξuIoo
        refine ⟨ξ, ?_, ?_⟩
        · simpa [max_comm] using abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc
        calc
          slope (dslope (deriv φ) αStar) x y
              = slope (dslope (deriv φ) αStar) y x := by rw [slope_comm]
          _ = slope (dslope (deriv φ) y) αStar x := by
                exact (slope_dslope_swap hyne (ne_of_lt hyx_lt) hxne.symm).symm
          _ = iteratedDeriv 3 φ ξ / 2 := hEq
  · have hxα : x < αStar := hx_gt
    rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
    · by_cases hyα : y < αStar
      · have hordered :
            ∃ ξ ∈ Set.Ioo x αStar,
              slope (dslope (deriv φ) x) y αStar = iteratedDeriv 3 φ ξ / 2 :=
            slope_dslope_eq_half_iteratedDerivThree_ordered hxy_lt hyα h_smooth
        rcases hordered with ⟨ξ, hξ, hEq⟩
        have hξuIoo : ξ ∈ Set.uIoo x αStar := by
          simpa [Set.uIoo_of_lt (lt_trans hxy_lt hyα)] using hξ
        have hξuIcc : ξ ∈ Set.uIcc x αStar := Set.uIoo_subset_uIcc_self hξuIoo
        refine ⟨ξ, ?_, ?_⟩
        · exact
            le_trans
              (abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc)
              (by simp)
        calc
          slope (dslope (deriv φ) αStar) x y
              = slope (dslope (deriv φ) x) y αStar := by
                exact (slope_dslope_cycle hxy hxne hyne).symm
          _ = iteratedDeriv 3 φ ξ / 2 := hEq
      · have hαy : αStar < y := lt_of_le_of_ne (le_of_not_gt hyα) hyne.symm
        have hordered :
            ∃ ξ ∈ Set.Ioo x y,
              slope (dslope (deriv φ) x) αStar y = iteratedDeriv 3 φ ξ / 2 :=
            slope_dslope_eq_half_iteratedDerivThree_ordered hxα hαy h_smooth
        rcases hordered with ⟨ξ, hξ, hEq⟩
        have hξuIoo : ξ ∈ Set.uIoo x y := by
          simpa [Set.uIoo_of_lt (lt_trans hxα hαy)] using hξ
        have hξuIcc : ξ ∈ Set.uIcc x y := Set.uIoo_subset_uIcc_self hξuIoo
        refine ⟨ξ, ?_, ?_⟩
        · simpa using abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc
        calc
          slope (dslope (deriv φ) αStar) x y
              = slope (dslope (deriv φ) x) αStar y := by
                rw [(slope_dslope_swap hxne hxy hyne.symm).symm]
          _ = iteratedDeriv 3 φ ξ / 2 := hEq
    · have hordered :
          ∃ ξ ∈ Set.Ioo y αStar,
            slope (dslope (deriv φ) y) x αStar = iteratedDeriv 3 φ ξ / 2 :=
          slope_dslope_eq_half_iteratedDerivThree_ordered hyx_lt hxα h_smooth
      rcases hordered with ⟨ξ, hξ, hEq⟩
      have hξuIoo : ξ ∈ Set.uIoo y αStar := by
        simpa [Set.uIoo_of_lt (lt_trans hyx_lt hxα)] using hξ
      have hξuIcc : ξ ∈ Set.uIcc y αStar := Set.uIoo_subset_uIcc_self hξuIoo
      refine ⟨ξ, ?_, ?_⟩
      · exact
          le_trans
            (abs_sub_le_max_abs_sub_of_mem_uIcc hξuIcc)
            (by simp)
      calc
        slope (dslope (deriv φ) αStar) x y
            = slope (dslope (deriv φ) αStar) y x := by rw [slope_comm]
        _ = slope (dslope (deriv φ) y) x αStar := by
              exact (slope_dslope_cycle hxy.symm hyne hxne).symm
        _ = iteratedDeriv 3 φ ξ / 2 := hEq

/-- Helper for Chapter02 Theorem 2.4.1: the secant slope of the regularized stationary quotient
from `αStar` to a nearby point `x` is exactly one half of the third derivative at an
intermediate point of the same segment. -/
lemma stationaryQuotientSlopeFromStationary_eq_half_iteratedDerivThree
    {φ : ℝ → ℝ} {αStar δ x : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (hx : |x - αStar| < δ) (hxne : x ≠ αStar) :
    ∃ ξ ∈ Set.uIoo αStar x,
      |ξ - αStar| < δ ∧
        slope (dslope (deriv φ) αStar) αStar x = iteratedDeriv 3 φ ξ / 2 := by
  have hderiv_smooth : ContDiff ℝ 2 (deriv φ) := by
    -- Differentiate the ambient `C^3` hypothesis once so Taylor's theorem applies to `deriv φ`.
    simpa using (ContDiff.deriv' h_smooth)
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hxne.symm hderiv_smooth.contDiffOn
  have hu : UniqueDiffOn ℝ (Set.uIcc αStar x) := uniqueDiffOn_Icc (by grind)
  have hcont1 : ContDiffAt ℝ 1 (deriv φ) αStar := by
    exact (hderiv_smooth.of_le (by norm_num)).contDiffAt
  have hiter1 :
      iteratedDerivWithin 1 (deriv φ) (Set.uIcc αStar x) αStar = iteratedDeriv 2 φ αStar := by
    calc
      iteratedDerivWithin 1 (deriv φ) (Set.uIcc αStar x) αStar
          = iteratedDeriv 1 (deriv φ) αStar := by
              simpa using
                (iteratedDerivWithin_eq_iteratedDeriv hu hcont1)
      _ = iteratedDeriv 2 φ αStar := by
            simp [iteratedDeriv_succ]
  have hderiv2 : deriv (deriv φ) αStar = iteratedDeriv 2 φ αStar := by
    simp [iteratedDeriv_succ]
  have hnum :
      deriv φ x - (deriv φ αStar + (x - αStar) * iteratedDeriv 2 φ αStar) =
        (x - αStar) ^ (2 : ℕ) * iteratedDeriv 3 φ ξ / 2 := by
    have hrem' := hrem
    have hderiv3 : deriv (deriv (deriv φ)) ξ = iteratedDeriv 3 φ ξ := by
      simp [iteratedDeriv_succ]
    -- Expand the first-order Taylor polynomial of `deriv φ` at `αStar`.
    norm_num [taylor_within_apply, hiter1, iteratedDeriv_succ] at hrem'
    simpa [hderiv2, hderiv3, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
      mul_assoc, mul_left_comm, mul_comm] using hrem'
  have hxsub_ne : x - αStar ≠ 0 := sub_ne_zero.mpr hxne
  have hnum' :
      deriv φ x - deriv φ αStar - (x - αStar) * iteratedDeriv 2 φ αStar =
        (x - αStar) ^ (2 : ℕ) * iteratedDeriv 3 φ ξ / 2 := by
    calc
      deriv φ x - deriv φ αStar - (x - αStar) * iteratedDeriv 2 φ αStar
          = deriv φ x - (deriv φ αStar + (x - αStar) * iteratedDeriv 2 φ αStar) := by ring
      _ = (x - αStar) ^ (2 : ℕ) * iteratedDeriv 3 φ ξ / 2 := hnum
  have hquot :
      ((deriv φ x - deriv φ αStar) / (x - αStar) - iteratedDeriv 2 φ αStar) =
        (x - αStar) * (iteratedDeriv 3 φ ξ / 2) := by
    calc
      ((deriv φ x - deriv φ αStar) / (x - αStar) - iteratedDeriv 2 φ αStar)
          = (deriv φ x - deriv φ αStar - (x - αStar) * iteratedDeriv 2 φ αStar) /
              (x - αStar) := by
                field_simp [hxsub_ne]
      _ = ((x - αStar) * ((x - αStar) * iteratedDeriv 3 φ ξ) / 2) / (x - αStar) := by
            rw [hnum']
            ring_nf
      _ = (x - αStar) * (iteratedDeriv 3 φ ξ / 2) := by
            field_simp [hxsub_ne]
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (x - αStar)) hx
  have hα_small : |αStar - αStar| < δ := by simpa using hδ_pos
  have hξ_small : |ξ - αStar| < δ :=
    abs_sub_lt_of_mem_uIoo_of_abs_sub_lt hα_small hx hξ
  refine ⟨ξ, hξ, hξ_small, ?_⟩
  -- Clear the repeated factor `x - αStar` to turn the Taylor remainder into the desired secant
  -- slope identity for the regularized quotient.
  rw [slope_def_field, dslope_same, dslope_of_ne (deriv φ) hxne, slope_def_field, hderiv2]
  calc
    (((deriv φ x - deriv φ αStar) / (x - αStar)) - iteratedDeriv 2 φ αStar) / (x - αStar)
        = ((x - αStar) * (iteratedDeriv 3 φ ξ / 2)) / (x - αStar) := by rw [hquot]
    _ = iteratedDeriv 3 φ ξ / 2 := by
          field_simp [hxsub_ne]

/-- Helper for Chapter02 Theorem 2.4.1: the one-sided stationary-quotient slope stays uniformly
bounded by half of the local third-derivative bound on the basin. -/
lemma stationaryQuotientSlopeFromStationary_abs_le_half_thirdBound
    {φ : ℝ → ℝ} {αStar δ M₃ x : ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (hiter3_bounds : ∀ z : ℝ, |z - αStar| < δ → |iteratedDeriv 3 φ z| ≤ M₃)
    (hx : |x - αStar| < δ) (hxne : x ≠ αStar) :
    |slope (dslope (deriv φ) αStar) αStar x| ≤ M₃ / 2 := by
  obtain ⟨ξ, hξ, hξ_small, hξeq⟩ :=
    stationaryQuotientSlopeFromStationary_eq_half_iteratedDerivThree
      h_smooth hx hxne
  -- Rewrite the slope through the Taylor witness and apply the local third-derivative bound.
  rw [hξeq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hiter3_bounds ξ hξ_small) (by norm_num)

/-- Helper for Chapter02 Theorem 2.4.1: on the symmetric basin, the second derivative never
vanishes on the secant interval between two basin points. -/
lemma iteratedDerivTwo_ne_zero_on_uIoo_of_abs_sub_lt
    {φ : ℝ → ℝ} {αStar δ m₂ M₂ x y : ℝ}
    (hm₂_pos : 0 < m₂)
    (hiter2_bounds :
      ∀ z : ℝ, |z - αStar| < δ →
        m₂ ≤ |iteratedDeriv 2 φ z| ∧ |iteratedDeriv 2 φ z| ≤ M₂)
    (hx : |x - αStar| < δ)
    (hy : |y - αStar| < δ) :
    ∀ ξ ∈ Set.uIoo x y, iteratedDeriv 2 φ ξ ≠ 0 := by
  intro ξ hξ
  have hξ_small : |ξ - αStar| < δ :=
    abs_sub_lt_of_mem_uIoo_of_abs_sub_lt hx hy hξ
  have hξ_lower : m₂ ≤ |iteratedDeriv 2 φ ξ| := (hiter2_bounds ξ hξ_small).1
  -- The uniform lower bound forces every interval witness to stay away from `0`.
  exact abs_pos.mp (lt_of_lt_of_le hm₂_pos hξ_lower)

/-- Helper for Chapter02 Theorem 2.4.1: the normalized `dslope` identity immediately yields the
absolute-value one-step interpolation-secant error formula used by the scalar recurrence. -/
lemma interpolationSecant_absErrorEq_absDslopeQuotient_mul
    {φ : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 φ) {αStar x y : ℝ}
    (h_stationary : deriv φ αStar = 0)
    (hx : x ≠ αStar) (hy : y ≠ αStar)
    (hdenom : interpolationSecantStepDenominator φ x y ≠ 0)
    (hiter2_ne : ∀ ξ ∈ Set.uIoo x y, iteratedDeriv 2 φ ξ ≠ 0) :
    ∃ ξ ∈ Set.uIoo x y,
      |interpolationSecantStep φ x y - αStar| =
        |slope (dslope (deriv φ) αStar) x y / iteratedDeriv 2 φ ξ| *
          |y - αStar| * |x - αStar| := by
  obtain ⟨ξ, hξ, hξeq⟩ :=
    interpolationSecant_errorEq_dslopeQuotient_mul
      h_smooth h_stationary hx hy hdenom hiter2_ne
  refine ⟨ξ, hξ, ?_⟩
  -- Take absolute values once so the recurrence can be read directly on scalar errors.
  simpa [abs_mul, abs_div, mul_assoc, mul_left_comm, mul_comm] using congrArg abs hξeq

/-- Helper for Chapter02 Theorem 2.4.1: a nonnegative two-step product recurrence with a
uniformly small coefficient stays inside the radius `δ` and tends to `0`. -/
lemma error_tendsto_zero_of_twoStepCoefficientBound
    {e c : ℕ → ℝ} {δ K : ℝ}
    (h_nonneg : ∀ k : ℕ, 0 ≤ e k)
    (hc_nonneg : ∀ k : ℕ, 0 ≤ c k)
    (h_zero : e 0 < δ)
    (h_one : e 1 < δ)
    (hδ : 0 < δ)
    (hc_le : ∀ k : ℕ, c k ≤ K)
    (hKδ : K * δ < 1)
    (hrec : ∀ k : ℕ, e (k + 2) = c k * e (k + 1) * e k) :
    (∀ k : ℕ, e k < δ) ∧ Tendsto e atTop (nhds 0) := by
  have hK_nonneg : 0 ≤ K := le_trans (hc_nonneg 0) (hc_le 0)
  let ρ : ℝ := K * δ
  have hρ_nonneg : 0 ≤ ρ := mul_nonneg hK_nonneg hδ.le
  have hρ_lt_one : ρ < 1 := by simpa [ρ] using hKδ
  have hRadiusAndGeometric :
      ∀ n : ℕ, e n < δ ∧ e (n + 1) < δ ∧ e (n + 1) ≤ δ * ρ ^ n := by
    intro n
    induction n with
    | zero =>
        refine ⟨h_zero, h_one, ?_⟩
        -- The first tail value starts below the chosen basin radius.
        simpa [pow_zero] using (le_of_lt h_one)
    | succ n hn =>
        rcases hn with ⟨hn_lt, hn_succ_lt, hn_succ_bound⟩
        have hnext_bound : e (n + 2) ≤ δ * ρ ^ (n + 1) := by
          -- Bound the new error by the old one and then insert the geometric estimate.
          calc
            e (n + 2) = c n * e (n + 1) * e n := by rw [hrec n]
            _ ≤ K * e (n + 1) * e n := by
              have hmul :
                  c n * e (n + 1) ≤ K * e (n + 1) := by
                exact mul_le_mul_of_nonneg_right (hc_le n) (h_nonneg (n + 1))
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right hmul (h_nonneg n)
            _ ≤ K * e (n + 1) * δ := by
              have hleft_nonneg : 0 ≤ K * e (n + 1) := mul_nonneg hK_nonneg (h_nonneg (n + 1))
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left (le_of_lt hn_lt) hleft_nonneg
            _ = ρ * e (n + 1) := by
              simp [ρ, mul_assoc, mul_comm]
            _ ≤ ρ * (δ * ρ ^ n) := by
              exact mul_le_mul_of_nonneg_left hn_succ_bound hρ_nonneg
            _ = δ * ρ ^ (n + 1) := by
              rw [pow_succ']
              ring
        have hnext_lt : e (n + 2) < δ := by
          -- The geometric factor stays strictly below `1`, so the next iterate remains in the
          -- same basin.
          have hpow_lt_one : ρ ^ (n + 1) < 1 :=
            pow_lt_one₀ hρ_nonneg hρ_lt_one (Nat.succ_ne_zero n)
          have hupper : δ * ρ ^ (n + 1) < δ := by
            simpa [one_mul] using mul_lt_mul_of_pos_left hpow_lt_one hδ
          exact lt_of_le_of_lt hnext_bound hupper
        exact ⟨hn_succ_lt, hnext_lt, hnext_bound⟩
  have hRadius : ∀ k : ℕ, e k < δ := by
    intro k
    cases k with
    | zero =>
        exact h_zero
    | succ k =>
        exact (hRadiusAndGeometric k).2.1
  have hGeometricTail :
      Tendsto (fun n : ℕ ↦ δ * ρ ^ n) atTop (nhds 0) := by
    -- The basin factor is constant and the coefficient factor is a strict geometric decay.
    simpa using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one))
  have hTailTendsto : Tendsto (fun n : ℕ ↦ e (n + 1)) atTop (nhds 0) := by
    -- Squeeze the shifted error sequence between `0` and the geometric majorant.
    refine squeeze_zero' ?_ ?_ hGeometricTail
    · exact Filter.Eventually.of_forall fun n ↦ h_nonneg (n + 1)
    · exact Filter.Eventually.of_forall fun n ↦ (hRadiusAndGeometric n).2.2
  exact ⟨hRadius, (Filter.tendsto_add_atTop_iff_nat 1).1 hTailTendsto⟩

/-- Helper for Chapter02 Theorem 2.4.1: once the scalar error sequence satisfies the exact
two-step product recurrence `e (k + 2) = c k * e (k + 1) * e k`, the textbook golden-ratio
quotient at the next index is obtained by dividing `c k` by the previous quotient raised to the
power `Real.goldenRatio - 1`. This isolates the `rpow` algebra from the analytic part of the
theorem. -/
lemma goldenQRatio_recurrence
    {e c : ℕ → ℝ} {k : ℕ}
    (he0 : 0 < e k)
    (he1 : 0 < e (k + 1))
    (hrec : e (k + 2) = c k * e (k + 1) * e k) :
    e (k + 2) / Real.rpow (e (k + 1)) Real.goldenRatio =
      c k / Real.rpow (e (k + 1) / Real.rpow (e k) Real.goldenRatio)
        (Real.goldenRatio - 1) := by
  have hk0 : 0 ≤ e k := le_of_lt he0
  have hk1 : 0 ≤ e (k + 1) := le_of_lt he1
  have hpow_split :
      Real.rpow (e (k + 1)) Real.goldenRatio =
        e (k + 1) * Real.rpow (e (k + 1)) (Real.goldenRatio - 1) := by
    have hsum_ne : 1 + (Real.goldenRatio - 1) ≠ 0 := by
      have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      nlinarith
    -- Rewrite the golden-ratio exponent as `1 + (Real.goldenRatio - 1)` so one factor of
    -- `e (k + 1)` cancels against the product recurrence.
    simpa [show 1 + (Real.goldenRatio - 1) = Real.goldenRatio by ring] using
      (Real.rpow_one_add' hk1 hsum_ne)
  have hqpow :
      Real.rpow (e (k + 1) / Real.rpow (e k) Real.goldenRatio) (Real.goldenRatio - 1) =
        Real.rpow (e (k + 1)) (Real.goldenRatio - 1) /
          Real.rpow (e k) (Real.goldenRatio * (Real.goldenRatio - 1)) := by
    -- Expand the previous quotient by `div_rpow`, then collapse the nested `rpow` with
    -- `Real.rpow_mul`.
    calc
      Real.rpow (e (k + 1) / Real.rpow (e k) Real.goldenRatio) (Real.goldenRatio - 1)
          = Real.rpow (e (k + 1)) (Real.goldenRatio - 1) /
              Real.rpow ((e k).rpow Real.goldenRatio) (Real.goldenRatio - 1) := by
                simpa using
                  (Real.div_rpow hk1 (Real.rpow_nonneg hk0 Real.goldenRatio)
                    (Real.goldenRatio - 1))
      _ = Real.rpow (e (k + 1)) (Real.goldenRatio - 1) /
            Real.rpow (e k) (Real.goldenRatio * (Real.goldenRatio - 1)) := by
            simpa using congrArg
              (fun t : ℝ ↦ Real.rpow (e (k + 1)) (Real.goldenRatio - 1) / t)
              (Real.rpow_mul hk0 Real.goldenRatio (Real.goldenRatio - 1)).symm
  have hgold : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
    have hsquare := Real.goldenRatio_sq
    nlinarith
  have hrpow1_ne : Real.rpow (e (k + 1)) (Real.goldenRatio - 1) ≠ 0 := by
    exact ne_of_gt (Real.rpow_pos_of_pos he1 _)
  have hrpow0_ne : Real.rpow (e k) Real.goldenRatio ≠ 0 := by
    exact ne_of_gt (Real.rpow_pos_of_pos he0 _)
  -- After the exponent normalizations, the claim is a denominator cancellation on positive tails.
  calc
    e (k + 2) / Real.rpow (e (k + 1)) Real.goldenRatio
        = c k * e k / Real.rpow (e (k + 1)) (Real.goldenRatio - 1) := by
            rw [hrec, hpow_split]
            field_simp [hrpow1_ne, he1.ne']
    _ =
        c k / Real.rpow (e (k + 1) / Real.rpow (e k) Real.goldenRatio)
          (Real.goldenRatio - 1) := by
            rw [hqpow]
            simp [hgold]
            field_simp [hrpow1_ne, he0.ne']

/-- Helper for Chapter02 Theorem 2.4.1: if the two witness sequences used in the explicit
interpolation-secant coefficient both converge to `αStar`, then that coefficient quotient
converges to its stationary-point value. -/
lemma tendsto_absCoefficientQuotient_of_witnesses
    {φ : ℝ → ℝ} {αStar : ℝ} {ξ₂ ξ₃ : ℕ → ℝ}
    (h_smooth : ContDiff ℝ 3 φ)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0)
    (hξ₂ : Tendsto ξ₂ atTop (nhds αStar))
    (hξ₃ : Tendsto ξ₃ atTop (nhds αStar)) :
    Tendsto
      (fun k ↦ |(iteratedDeriv 3 φ (ξ₃ k) / 2) / iteratedDeriv 2 φ (ξ₂ k)|)
      atTop
      (nhds (|(iteratedDeriv 3 φ αStar / 2) / iteratedDeriv 2 φ αStar|)) := by
  have hiter2 :
      Tendsto (fun k ↦ iteratedDeriv 2 φ (ξ₂ k)) atTop (nhds (iteratedDeriv 2 φ αStar)) := by
    -- Compose witness convergence with continuity of the second derivative.
    exact ((h_smooth.continuous_iteratedDeriv 2 (by decide)).continuousAt.tendsto.comp hξ₂)
  have hiter3 :
      Tendsto (fun k ↦ iteratedDeriv 3 φ (ξ₃ k)) atTop (nhds (iteratedDeriv 3 φ αStar)) := by
    -- The third derivative is continuous for the same smoothness reason.
    exact ((h_smooth.continuous_iteratedDeriv 3 (by decide)).continuousAt.tendsto.comp hξ₃)
  have hquot :
      Tendsto
        (fun k ↦ (iteratedDeriv 3 φ (ξ₃ k) / 2) / iteratedDeriv 2 φ (ξ₂ k))
        atTop
        (nhds ((iteratedDeriv 3 φ αStar / 2) / iteratedDeriv 2 φ αStar)) := by
    -- The denominator limit is nonzero because `αStar` is a nondegenerate stationary point.
    exact Filter.Tendsto.div (hiter3.div_const 2) hiter2 h_nondegenerate
  -- Taking absolute values matches the scalar coefficient used in the recurrence.
  simpa using Tendsto.abs hquot

/-- Helper for Chapter02 Theorem 2.4.1: an affine scalar recurrence
`y (k + 1) = a k - λ * y k` with `0 < λ < 1` inherits the limit `A / (1 + λ)` from any
coefficient sequence `a k → A`. -/
lemma logAffineRecurrence_tendsto_of_tendsto
    {a y : ℕ → ℝ} {A lam : ℝ}
    (hlam_pos : 0 < lam)
    (hlam_lt_one : lam < 1)
    (ha_tendsto : Tendsto a atTop (nhds A))
    (hrec : ∀ k : ℕ, y (k + 1) = a k - lam * y k) :
    Tendsto y atTop (nhds (A / (1 + lam))) := by
  let yStar : ℝ := A / (1 + lam)
  let d : ℕ → ℝ := fun k ↦ a k - A
  let z : ℕ → ℝ := fun k ↦ y k - yStar
  have hone_add_ne : 1 + lam ≠ 0 := by
    linarith
  have hzrec : ∀ k : ℕ, z (k + 1) = d k - lam * z k := by
    intro k
    -- Center the recurrence at its fixed point so only the vanishing perturbation remains.
    dsimp [z, d, yStar]
    rw [hrec k]
    field_simp [hone_add_ne]
    ring
  have hd_tendsto : Tendsto d atTop (nhds 0) := by
    -- Subtract the limit once so the forcing term tends to zero.
    simpa [d, sub_eq_add_neg] using ha_tendsto.sub_const A
  have hz_tendsto : Tendsto z atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    let η : ℝ := (1 - lam) * ε / 2
    have hη_pos : 0 < η := by
      dsimp [η]
      nlinarith
    have hd_abs_tendsto : Tendsto (fun k ↦ |d k|) atTop (nhds 0) := by
      simpa using Tendsto.abs hd_tendsto
    rcases (Metric.tendsto_atTop.1 hd_abs_tendsto η hη_pos) with ⟨N, hN⟩
    have hN' : ∀ n ≥ N, |d n| < η := by
      intro n hn
      simpa [Real.dist_eq] using hN n hn
    have hgeom_tendsto :
        Tendsto (fun m : ℕ ↦ lam ^ m * |z N|) atTop (nhds 0) := by
      -- The homogeneous part is a strict geometric decay because `0 < lam < 1`.
      have hpow_tendsto :
          Tendsto (fun m : ℕ ↦ lam ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt_one
      simpa [mul_comm] using hpow_tendsto.const_mul |z N|
    have hhalf_pos : 0 < ε / 2 := by
      linarith
    rcases (Metric.tendsto_atTop.1 hgeom_tendsto (ε / 2) hhalf_pos) with ⟨M, hM⟩
    have habs_lam : |lam| = lam := abs_of_nonneg hlam_pos.le
    have hM' : ∀ n ≥ M, lam ^ n * |z N| < ε / 2 := by
      intro n hn
      simpa [Real.dist_eq, habs_lam,
        abs_of_nonneg (mul_nonneg (pow_nonneg hlam_pos.le _) (abs_nonneg _))]
        using hM n hn
    have hbound : ∀ m : ℕ, |z (N + m)| ≤ lam ^ m * |z N| + ε / 2 := by
      intro m
      induction m with
      | zero =>
          -- At the base index, the geometric majorant starts at `|z N| + ε / 2`.
          have hhalf_nonneg : 0 ≤ ε / 2 := by
            linarith
          have hbase : |z N| ≤ |z N| + ε / 2 := by
            linarith
          simpa using hbase
      | succ m hm =>
          have hd_small : |d (N + m)| < η := hN' (N + m) (Nat.le_add_right N m)
          have hmul_le :
              lam * |z (N + m)| ≤ lam * (lam ^ m * |z N| + ε / 2) := by
            exact mul_le_mul_of_nonneg_left hm hlam_pos.le
          -- One recurrence step keeps the centered sequence inside the same geometric tube.
          calc
            |z (N + (m + 1))| = |d (N + m) - lam * z (N + m)| := by
                simpa [Nat.add_assoc] using congrArg abs (hzrec (N + m))
            _ ≤ |d (N + m)| + |lam * z (N + m)| := by
                simpa [sub_eq_add_neg, Real.norm_eq_abs] using
                  norm_add_le (d (N + m)) (-(lam * z (N + m)))
            _ = |d (N + m)| + lam * |z (N + m)| := by
                rw [abs_mul, abs_of_nonneg hlam_pos.le]
            _ ≤ η + lam * (lam ^ m * |z N| + ε / 2) := by
                exact add_le_add (le_of_lt hd_small) hmul_le
            _ = lam ^ (m + 1) * |z N| + ε / 2 := by
                dsimp [η]
                rw [pow_succ']
                ring
    refine ⟨N + M, ?_⟩
    intro n hn
    have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
    have hMle : M ≤ m := by
      exact Nat.add_le_add_iff_left.mp hn
    have hmajor : |z (N + m)| ≤ lam ^ m * |z N| + ε / 2 := hbound m
    have hgeom_small : lam ^ m * |z N| < ε / 2 := hM' m hMle
    have hupper : lam ^ m * |z N| + ε / 2 < ε := by
      linarith
    have hz_small : |z (N + m)| < ε := lt_of_le_of_lt hmajor hupper
    simpa [Real.dist_eq] using hz_small
  -- Undo the centering to recover convergence of the original sequence.
  simpa [z, yStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hz_tendsto.add_const yStar

/-- Helper for Chapter02 Theorem 2.4.1: a positive golden-ratio recurrence
`r (k + 1) = c k / r k^(Real.goldenRatio - 1)` converges to the positive fixed point determined
by the positive coefficient limit `c k → L`. -/
lemma tendsto_qErrorRatio_of_positiveCoefficientLimit
    {r c : ℕ → ℝ} {L : ℝ}
    (hr_pos : ∀ k : ℕ, 0 < r k)
    (hc_pos : ∀ k : ℕ, 0 < c k)
    (hL_pos : 0 < L)
    (hc_tendsto : Tendsto c atTop (nhds L))
    (hrec :
      ∀ k : ℕ,
        r (k + 1) = c k / Real.rpow (r k) (Real.goldenRatio - 1)) :
    Tendsto r atTop (nhds (Real.exp (Real.log L / Real.goldenRatio))) := by
  let y : ℕ → ℝ := fun k ↦ Real.log (r k)
  have hlam_pos : 0 < Real.goldenRatio - 1 := by
    have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    nlinarith [Real.goldenRatio_sq]
  have hlam_lt_one : Real.goldenRatio - 1 < 1 := by
    have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    nlinarith [Real.goldenRatio_sq]
  have hlogc_tendsto :
      Tendsto (fun k : ℕ ↦ Real.log (c k)) atTop (nhds (Real.log L)) := by
    -- Continuity of `log` transports the positive coefficient limit.
    exact (Real.continuousAt_log hL_pos.ne').tendsto.comp hc_tendsto
  have hyrec :
      ∀ k : ℕ,
        y (k + 1) = Real.log (c k) - (Real.goldenRatio - 1) * y k := by
    intro k
    -- Taking logs converts the multiplicative recurrence into an affine one.
    dsimp [y]
    rw [hrec k]
    have hlog_div :
        Real.log (c k / (r k).rpow (Real.goldenRatio - 1)) =
          Real.log (c k) - Real.log ((r k).rpow (Real.goldenRatio - 1)) := by
      simpa using
        (Real.log_div
          (hc_pos k).ne' (Real.rpow_pos_of_pos (hr_pos k) _).ne')
    have hlog_rpow :
        Real.log ((r k).rpow (Real.goldenRatio - 1)) =
          (Real.goldenRatio - 1) * Real.log (r k) := by
      simpa using (Real.log_rpow (hr_pos k) (Real.goldenRatio - 1))
    calc
      Real.log (c k / (r k).rpow (Real.goldenRatio - 1))
          = Real.log (c k) - Real.log ((r k).rpow (Real.goldenRatio - 1)) := hlog_div
      _ = Real.log (c k) - (Real.goldenRatio - 1) * Real.log (r k) := by
              rw [hlog_rpow]
  have hy_tendsto :
      Tendsto y atTop (nhds (Real.log L / (1 + (Real.goldenRatio - 1)))) := by
    -- The centered affine recurrence contracts because `Real.goldenRatio - 1 ∈ (0, 1)`.
    exact
      logAffineRecurrence_tendsto_of_tendsto
        hlam_pos hlam_lt_one hlogc_tendsto hyrec
  have hy_tendsto' :
      Tendsto y atTop (nhds (Real.log L / Real.goldenRatio)) := by
    simpa [show 1 + (Real.goldenRatio - 1) = Real.goldenRatio by ring] using hy_tendsto
  -- Exponentiating the logarithmic limit returns the original positive ratio sequence.
  simpa [y, Real.exp_log, hr_pos] using
    hy_tendsto'.rexp

/-- Chapter02 Theorem 2.4.1: if `φ : ℝ → ℝ` is three times continuously differentiable and
`αStar` is a nondegenerate stationary point of `φ` with nonvanishing cubic term, then there is a
positive neighborhood of `αStar` such that every valid recursively generated interpolation-secant
sequence from an initial pair in that neighborhood whose two initial errors are nonzero
converges to `αStar` with textbook
`Q`-order `Real.goldenRatio`. -/
theorem interpolationSecant_hasQOrderConvergenceTo_goldenRatio
    (φ : ℝ → ℝ) (αStar : ℝ)
    (h_smooth : ContDiff ℝ 3 φ)
    (h_stationary : deriv φ αStar = 0)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0)
    (h_cubic : iteratedDeriv 3 φ αStar ≠ 0) :
    ∃ δ > 0, ∀ a₀ a₁ : ℝ,
      let α := interpolationSecantSequence φ a₀ a₁
      |a₀ - αStar| < δ →
      |a₁ - αStar| < δ →
      a₀ ≠ αStar →
      a₁ ≠ αStar →
      IsValidInterpolationSecantRun φ αStar α →
      ∃ β : ℝ, HasQOrderConvergenceTo α αStar Real.goldenRatio β := by
  rcases exists_localInterpolationSecantBasin h_smooth h_nondegenerate with
    ⟨δB, hδB_pos, m₂, hm₂_pos, M₂, hM₂_pos, M₃, hM₃_pos,
      hiter2_boundsB, hiter3_upperB, hKδB⟩
  rcases exists_localIteratedDerivThreeLowerBound h_smooth h_cubic with
    ⟨δ₃, hδ₃_pos, m₃, hm₃_pos, hiter3_lower₃⟩
  let δ : ℝ := min δB δ₃
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδB_pos hδ₃_pos
  have hδ_le_B : δ ≤ δB := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_le₃ : δ ≤ δ₃ := by
    dsimp [δ]
    exact min_le_right _ _
  have hiter2_bounds :
      ∀ z : ℝ, |z - αStar| < δ →
        m₂ ≤ |iteratedDeriv 2 φ z| ∧ |iteratedDeriv 2 φ z| ≤ M₂ := by
    intro z hz
    exact hiter2_boundsB z (lt_of_lt_of_le hz hδ_le_B)
  have hiter3_upper :
      ∀ z : ℝ, |z - αStar| < δ → |iteratedDeriv 3 φ z| ≤ M₃ := by
    intro z hz
    exact hiter3_upperB z (lt_of_lt_of_le hz hδ_le_B)
  have hiter3_lower :
      ∀ z : ℝ, |z - αStar| < δ → m₃ ≤ |iteratedDeriv 3 φ z| := by
    intro z hz
    exact hiter3_lower₃ z (lt_of_lt_of_le hz hδ_le₃)
  let cUpper : ℝ := M₃ / (2 * m₂)
  let cLower : ℝ := m₃ / (2 * M₂)
  have htwo_pos : (0 : ℝ) < 2 := by
    norm_num
  have hcUpper_nonneg : 0 ≤ cUpper := by
    dsimp [cUpper]
    positivity
  have hcUpperδ_lt_one : cUpper * δ < 1 := by
    have hmul_le : cUpper * δ ≤ cUpper * δB := by
      exact mul_le_mul_of_nonneg_left hδ_le_B hcUpper_nonneg
    dsimp [cUpper] at hmul_le hKδB ⊢
    exact lt_of_le_of_lt hmul_le hKδB
  have hcLower_pos : 0 < cLower := by
    dsimp [cLower]
    positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro a₀ a₁
  dsimp
  let α : ℕ → ℝ := interpolationSecantSequence φ a₀ a₁
  intro ha₀ ha₁ ha₀_ne ha₁_ne hvalid
  have hvalidα : IsValidInterpolationSecantRun φ αStar α := by
    simpa [α] using hvalid
  let e : ℕ → ℝ := fun k ↦ |α k - αStar|
  have h0_pos : 0 < e 0 := by
    -- The first initial error is positive because the run starts away from `αStar`.
    simpa [e, α] using abs_pos.mpr (sub_ne_zero.mpr ha₀_ne)
  have h1_pos : 0 < e 1 := by
    -- The second initial error is positive for the same reason.
    simpa [e, α] using abs_pos.mpr (sub_ne_zero.mpr ha₁_ne)
  have h0_lt : e 0 < δ := by
    -- The first initial point is inside the common basin.
    simpa [e, α] using ha₀
  have h1_lt : e 1 < δ := by
    -- The second initial point is inside the same basin.
    simpa [e, α] using ha₁
  have hstepData :
      ∀ k : ℕ,
        e k < δ →
        e (k + 1) < δ →
        0 < e k →
        0 < e (k + 1) →
        ∃ ξ₂ ξ₃ : ℝ,
          |ξ₂ - αStar| ≤ max (e k) (e (k + 1)) ∧
          |ξ₃ - αStar| ≤ max (e k) (e (k + 1)) ∧
          e (k + 2) =
            |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) * e k ∧
          cLower ≤ |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| ∧
          |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| ≤ cUpper := by
    intro k hk hk1 hk_pos hk1_pos
    have hk_ne : α k ≠ αStar := by
      exact sub_ne_zero.mp (abs_pos.mp hk_pos)
    have hk1_ne : α (k + 1) ≠ αStar := by
      exact sub_ne_zero.mp (abs_pos.mp hk1_pos)
    have hdenom :
        interpolationSecantStepDenominator φ (α k) (α (k + 1)) ≠ 0 :=
      hvalidα k hk1_ne
    have hxy : α k ≠ α (k + 1) :=
      ne_of_interpolationSecantStepDenominator_ne_zero hdenom
    have hiter2_ne :
        ∀ ξ ∈ Set.uIoo (α k) (α (k + 1)), iteratedDeriv 2 φ ξ ≠ 0 := by
      exact
        iteratedDerivTwo_ne_zero_on_uIoo_of_abs_sub_lt
          hm₂_pos hiter2_bounds hk hk1
    obtain ⟨ξ₂, hξ₂, herror⟩ :=
      interpolationSecant_absErrorEq_absDslopeQuotient_mul
        h_smooth h_stationary hk_ne hk1_ne hdenom hiter2_ne
    obtain ⟨ξ₃, hξ₃Bound, hξ₃eq⟩ :=
      slope_dslope_eq_half_iteratedDerivThree_of_abs_sub_lt
        h_smooth hk hk1 hk_ne hk1_ne hxy
    have hξ₂Bound :
        |ξ₂ - αStar| ≤ max (e k) (e (k + 1)) := by
      simpa [e] using
        abs_sub_le_max_abs_sub_of_mem_uIcc (Set.uIoo_subset_uIcc_self hξ₂)
    have hξ₂small : |ξ₂ - αStar| < δ := by
      exact abs_sub_lt_of_mem_uIoo_of_abs_sub_lt hk hk1 hξ₂
    have hξ₃small : |ξ₃ - αStar| < δ := by
      exact lt_of_le_of_lt hξ₃Bound (max_lt hk hk1)
    have hξ₂_lower : m₂ ≤ |iteratedDeriv 2 φ ξ₂| := (hiter2_bounds ξ₂ hξ₂small).1
    have hξ₂_upper : |iteratedDeriv 2 φ ξ₂| ≤ M₂ := (hiter2_bounds ξ₂ hξ₂small).2
    have hξ₃_lower : m₃ ≤ |iteratedDeriv 3 φ ξ₃| := hiter3_lower ξ₃ hξ₃small
    have hξ₃_upper : |iteratedDeriv 3 φ ξ₃| ≤ M₃ := hiter3_upper ξ₃ hξ₃small
    have hαstep :
        α (k + 2) = interpolationSecantStep φ (α k) (α (k + 1)) := by
      simpa [α] using interpolationSecantSequence_step_eq φ a₀ a₁ k
    have hrecBase :
        e (k + 2) =
          |slope (dslope (deriv φ) αStar) (α k) (α (k + 1)) / iteratedDeriv 2 φ ξ₂| *
            e (k + 1) * e k := by
      -- Rewrite the canonical secant update as the exact scalar-error identity.
      calc
        e (k + 2) = |α (k + 2) - αStar| := by
          rfl
        _ = |interpolationSecantStep φ (α k) (α (k + 1)) - αStar| := by
              rw [hαstep]
        _ =
            |slope (dslope (deriv φ) αStar) (α k) (α (k + 1)) / iteratedDeriv 2 φ ξ₂| *
              |α (k + 1) - αStar| * |α k - αStar| := herror
        _ =
            |slope (dslope (deriv φ) αStar) (α k) (α (k + 1)) / iteratedDeriv 2 φ ξ₂| *
              e (k + 1) * e k := by
              simp [e]
    have hrec :
        e (k + 2) =
          |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) * e k := by
      -- The divided difference coefficient is exactly one half of the third derivative at `ξ₃`.
      calc
        e (k + 2) =
            |slope (dslope (deriv φ) αStar) (α k) (α (k + 1)) / iteratedDeriv 2 φ ξ₂| *
              e (k + 1) * e k := hrecBase
        _ =
            |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) * e k := by
              rw [hξ₃eq]
    have hξ₂_iter2_ne : iteratedDeriv 2 φ ξ₂ ≠ 0 := hiter2_ne ξ₂ hξ₂
    have hξ₂_abs_ne : |iteratedDeriv 2 φ ξ₂| ≠ 0 := by
      exact abs_ne_zero.mpr hξ₂_iter2_ne
    have hcoeff_eq :
        |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| =
          (|iteratedDeriv 3 φ ξ₃| / 2) / |iteratedDeriv 2 φ ξ₂| := by
      rw [abs_div, abs_div, abs_of_pos htwo_pos]
    have hcoeff_eq' :
        |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| =
          |iteratedDeriv 3 φ ξ₃| / (2 * |iteratedDeriv 2 φ ξ₂|) := by
      calc
        |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| =
            (|iteratedDeriv 3 φ ξ₃| / 2) / |iteratedDeriv 2 φ ξ₂| := hcoeff_eq
        _ = |iteratedDeriv 3 φ ξ₃| / (2 * |iteratedDeriv 2 φ ξ₂|) := by
              field_simp [hξ₂_abs_ne]
    have hcLower :
        cLower ≤ |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| := by
      -- The local lower bound on `iteratedDeriv 3` and upper bound on `iteratedDeriv 2`
      -- keep the coefficient uniformly positive.
      rw [hcoeff_eq']
      have hden_pos : 0 < 2 * |iteratedDeriv 2 φ ξ₂| := by
        positivity
      have htwoM₂_ne : (2 * M₂ : ℝ) ≠ 0 := by
        positivity
      rw [le_div_iff₀ hden_pos]
      dsimp [cLower]
      field_simp [htwoM₂_ne]
      nlinarith
    have hcUpper :
        |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| ≤ cUpper := by
      -- The matching upper derivative bounds keep the same coefficient uniformly small.
      rw [hcoeff_eq']
      have hden_pos : 0 < 2 * |iteratedDeriv 2 φ ξ₂| := by
        positivity
      have htwom₂_ne : (2 * m₂ : ℝ) ≠ 0 := by
        positivity
      rw [div_le_iff₀ hden_pos]
      dsimp [cUpper]
      field_simp [htwom₂_ne]
      nlinarith
    refine ⟨ξ₂, ξ₃, hξ₂Bound, hξ₃Bound, hrec, hcLower, hcUpper⟩
  have hposAndSmall :
      ∀ n : ℕ, 0 < e n ∧ e n < δ := by
    refine Nat.twoStepInduction ?_ ?_ ?_
    · exact ⟨h0_pos, h0_lt⟩
    · exact ⟨h1_pos, h1_lt⟩
    · intro k hk hk1
      rcases hstepData k hk.2 hk1.2 hk.1 hk1.1 with
        ⟨ξ₂, ξ₃, hξ₂Bound, hξ₃Bound, hrec, hcLower, hcUpper⟩
      have hcoeff_pos :
          0 < |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| := by
        exact lt_of_lt_of_le hcLower_pos hcLower
      have hnext_pos : 0 < e (k + 2) := by
        -- The exact product recurrence and the positive coefficient prevent finite hitting.
        rw [hrec]
        exact mul_pos (mul_pos hcoeff_pos hk1.1) hk.1
      have hnext_le :
          e (k + 2) ≤ cUpper * δ * δ := by
        rw [hrec]
        have hmul1 :
            |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) ≤
              cUpper * e (k + 1) := by
          exact mul_le_mul_of_nonneg_right hcUpper (le_of_lt hk1.1)
        have hmul2 :
            (|((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1)) * e k ≤
              (cUpper * e (k + 1)) * e k := by
          exact mul_le_mul_of_nonneg_right hmul1 (le_of_lt hk.1)
        calc
          |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) * e k =
              (|((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1)) * e k := by
                ring
          _ ≤ (cUpper * e (k + 1)) * e k := hmul2
          _ ≤ (cUpper * δ) * e k := by
                exact
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hk1.2.le hcUpper_nonneg)
                    (le_of_lt hk.1)
          _ ≤ (cUpper * δ) * δ := by
                exact mul_le_mul_of_nonneg_left hk.2.le (mul_nonneg hcUpper_nonneg hδ_pos.le)
          _ = cUpper * δ * δ := by ring
      have hnext_lt : e (k + 2) < δ := by
        have hmajor_lt : cUpper * δ * δ < δ := by
          calc
            cUpper * δ * δ = (cUpper * δ) * δ := by ring
            _ < 1 * δ := by
                  exact mul_lt_mul_of_pos_right hcUpperδ_lt_one hδ_pos
            _ = δ := by ring
        exact lt_of_le_of_lt hnext_le hmajor_lt
      exact ⟨hnext_pos, hnext_lt⟩
  have he_nonneg : ∀ k : ℕ, 0 ≤ e k := by
    intro k
    dsimp [e]
    exact abs_nonneg _
  have hsmall : ∀ k : ℕ, e k < δ := fun k ↦ (hposAndSmall k).2
  have hpos : ∀ k : ℕ, 0 < e k := fun k ↦ (hposAndSmall k).1
  classical
  have hstepDataAll :
      ∀ k : ℕ,
        ∃ ξ₂ ξ₃ : ℝ,
          |ξ₂ - αStar| ≤ max (e k) (e (k + 1)) ∧
          |ξ₃ - αStar| ≤ max (e k) (e (k + 1)) ∧
          e (k + 2) =
            |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| * e (k + 1) * e k ∧
          cLower ≤ |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| ∧
          |((iteratedDeriv 3 φ ξ₃) / 2) / iteratedDeriv 2 φ ξ₂| ≤ cUpper := by
    intro k
    exact hstepData k (hsmall k) (hsmall (k + 1)) (hpos k) (hpos (k + 1))
  choose ξ₂ ξ₃ hξ₂Bound hξ₃Bound hrec hcLower hcUpper using hstepDataAll
  let c : ℕ → ℝ :=
    fun k ↦ |((iteratedDeriv 3 φ (ξ₃ k)) / 2) / iteratedDeriv 2 φ (ξ₂ k)|
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := by
    intro k
    dsimp [c]
    exact abs_nonneg _
  have hc_pos : ∀ k : ℕ, 0 < c k := by
    intro k
    dsimp [c]
    exact lt_of_lt_of_le hcLower_pos (hcLower k)
  have hrec' : ∀ k : ℕ, e (k + 2) = c k * e (k + 1) * e k := by
    intro k
    simpa [c] using hrec k
  have hc_le : ∀ k : ℕ, c k ≤ cUpper := by
    intro k
    simpa [c] using hcUpper k
  have herror :
      Tendsto e atTop (nhds 0) := by
    -- The scalar two-step recurrence is now in the exact form of the generic contraction lemma.
    exact
      (error_tendsto_zero_of_twoStepCoefficientBound
        he_nonneg hc_nonneg h0_lt h1_lt hδ_pos hc_le hcUpperδ_lt_one hrec').2
  have hα_tendsto : Tendsto α atTop (nhds αStar) := by
    have hnorm_tendsto :
        Tendsto (fun k ↦ ‖α k - αStar‖) atTop (nhds 0) := by
      simpa [e, Real.norm_eq_abs] using herror
    -- Convert vanishing scalar errors back to convergence of the secant iterates.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hnorm_tendsto
  have heshift :
      Tendsto (fun k : ℕ ↦ e (k + 1)) atTop (nhds 0) := by
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 herror
  have hmax_tendsto :
      Tendsto (fun k : ℕ ↦ max (e k) (e (k + 1))) atTop (nhds 0) := by
    have hsum_tendsto :
        Tendsto (fun k : ℕ ↦ e k + e (k + 1)) atTop (nhds 0) := by
      simpa using herror.add heshift
    have hmax_nonneg :
        ∀ᶠ k in atTop, 0 ≤ max (e k) (e (k + 1)) := by
      exact Eventually.of_forall fun k ↦
        le_trans (he_nonneg k) (le_max_left (e k) (e (k + 1)))
    have hmax_le_sum :
        ∀ᶠ k in atTop, max (e k) (e (k + 1)) ≤ e k + e (k + 1) := by
      exact Eventually.of_forall fun k ↦ by
        exact max_le (by linarith [he_nonneg (k + 1)]) (by linarith [he_nonneg k])
    exact squeeze_zero' hmax_nonneg hmax_le_sum hsum_tendsto
  have hξ₂_tendsto : Tendsto ξ₂ atTop (nhds αStar) := by
    have hξ₂_norm :
        Tendsto (fun k ↦ ‖ξ₂ k - αStar‖) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hmax_tendsto
      · exact Eventually.of_forall fun k ↦ norm_nonneg _
      · exact Eventually.of_forall fun k ↦ by
          simpa [Real.norm_eq_abs] using hξ₂Bound k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hξ₂_norm
  have hξ₃_tendsto : Tendsto ξ₃ atTop (nhds αStar) := by
    have hξ₃_norm :
        Tendsto (fun k ↦ ‖ξ₃ k - αStar‖) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hmax_tendsto
      · exact Eventually.of_forall fun k ↦ norm_nonneg _
      · exact Eventually.of_forall fun k ↦ by
          simpa [Real.norm_eq_abs] using hξ₃Bound k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hξ₃_norm
  let L : ℝ := |(iteratedDeriv 3 φ αStar / 2) / iteratedDeriv 2 φ αStar|
  have hL_pos : 0 < L := by
    have htwo_ne : (2 : ℝ) ≠ 0 := by
      norm_num
    dsimp [L]
    exact abs_pos.mpr (div_ne_zero (div_ne_zero h_cubic htwo_ne) h_nondegenerate)
  have hc_tendsto : Tendsto c atTop (nhds L) := by
    -- The chosen coefficient witnesses converge to the stationary-point coefficient.
    dsimp [c, L]
    exact
      tendsto_absCoefficientQuotient_of_witnesses
        h_smooth h_nondegenerate hξ₂_tendsto hξ₃_tendsto
  have hq_pos :
      ∀ k : ℕ, 0 < qErrorRatio α αStar Real.goldenRatio k := by
    intro k
    have hden_pos :
        0 < Real.rpow (e k) Real.goldenRatio := by
      exact Real.rpow_pos_of_pos (hpos k) _
    -- Positive consecutive errors make every golden-ratio quotient positive.
    simpa [qErrorRatio_apply, e, Real.norm_eq_abs] using div_pos (hpos (k + 1)) hden_pos
  have hq_rec :
      ∀ k : ℕ,
        qErrorRatio α αStar Real.goldenRatio (k + 1) =
          c k / Real.rpow (qErrorRatio α αStar Real.goldenRatio k)
            (Real.goldenRatio - 1) := by
    intro k
    -- Rewrite the scalar recurrence as the textbook quotient recurrence from Chapter 1.
    simpa [qErrorRatio_apply, e, c, Real.norm_eq_abs] using
      goldenQRatio_recurrence (hpos k) (hpos (k + 1)) (hrec' k)
  let β : ℝ := Real.exp (Real.log L / Real.goldenRatio)
  have hβ_pos : 0 < β := by
    dsimp [β]
    exact Real.exp_pos _
  have hq_tendsto :
      Tendsto (qErrorRatio α αStar Real.goldenRatio) atTop (nhds β) := by
    -- The positive coefficient limit closes the golden-ratio quotient recursion.
    dsimp [β]
    exact
      tendsto_qErrorRatio_of_positiveCoefficientLimit
        hq_pos hc_pos hL_pos hc_tendsto hq_rec
  refine ⟨β, ?_⟩
  refine
    { one_le := le_of_lt Real.one_lt_goldenRatio
      beta_pos := hβ_pos
      tendsto := hα_tendsto
      ratio_tendsto := hq_tendsto }
