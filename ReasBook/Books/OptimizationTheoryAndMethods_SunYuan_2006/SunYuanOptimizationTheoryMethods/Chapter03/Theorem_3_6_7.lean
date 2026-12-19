/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_4
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6

noncomputable section

open Filter

section InexactNewtonMethod

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Source/core/bridge triage:
-- * source-facing: the three textbook local-convergence consequences for the inexact Newton
--   method applied to `gradient f`
-- * core/canonical: `IsRegularZero`, `IsInexactNewtonSequence`, and the Chapter 3.6 convergence
--   theorems
-- * bridge/view: local minimizer plus Hessian positivity at `xStar` upgrades the gradient map to
--   a regular zero of the canonical Chapter 3.6 owner
--
-- Domain sampling:
-- * `Chapter03/Definition_3_5_1.lean`: `hessianAt`, `hessianQuadraticAt`
-- * `Chapter03/Algorithm_3_6_extra_2.lean`: `IsInexactNewtonSequence`
-- * `Chapter03/Theorem_3_6_2.lean`: `IsRegularZero`
-- * `Chapter03/Theorem_3_6_6.lean`: canonical local convergence theorems for inexact Newton
--
-- Primitive data: the source assumptions are a local minimizer `xStar`, an open neighborhood
-- `U` with `C¹` gradient regularity, and positive definiteness of the Hessian quadratic form at
-- `xStar`. The regular-zero package for `gradient f` is derived from those data, so it should not
-- stay as a parallel primitive surface in this file.

/-- The source assumptions of Theorem 3.6.7 canonically upgrade `gradient f` at `xStar` to the
Chapter 3.6 regular-zero owner. -/
theorem isRegularZero_gradient_of_isLocalMin_contDiffGradient_posDef
    (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y) :
    IsRegularZero (gradient f) xStar := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gradient, IsLocalMin.fderiv_eq_zero hMin, map_zero]
  · exact ⟨U, IsOpen.mem_nhds hU_open hxStar_mem, hC1Grad⟩
  · let hessianLin : Point →ₗ[ℝ] Point := (hessianAt f xStar).toLinearMap
    have hker : LinearMap.ker hessianLin = ⊥ := by
        refine LinearMap.ker_eq_bot'.2 ?_
        intro y hy
        by_contra hy_ne
        have hpositive : 0 < hessianQuadraticAt f xStar y := hPosDef y hy_ne
        have hzero : hessianQuadraticAt f xStar y = 0 := by
          simpa [hessianQuadraticAt, hessianLin] using congrArg (fun v ↦ inner ℝ y v) hy
        linarith
    have hsurj : LinearMap.range hessianLin = ⊤ :=
      LinearMap.ker_eq_bot_iff_range_eq_top.1 hker
    exact ⟨ContinuousLinearEquiv.ofBijective (hessianAt f xStar) hker hsurj, rfl⟩

/-- Chapter03 Theorem 3.6.7 (1): if `∇ f` is continuously differentiable on an open neighborhood
`U` of a local minimizer `xStar`, `hessianQuadraticAt f xStar` is positive definite, and
`x`, `s`, `r`, and `ηSeq` form an inexact Newton sequence with `0 ≤ ηSeq k ≤ η < 1`, then every
sufficiently close initial iterate generates a sequence converging to `xStar` with eventual
linear contraction in the source norm induced by `fderiv ℝ (gradient f) xStar`. -/
theorem inexactNewton_qLinearlyConvergesTo_of_contDiffGradient_posDef
    (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto x atTop (nhds xStar) ∧
        ∀ᶠ k in atTop,
          ‖fderiv ℝ (gradient f) xStar (x (k + 1) - xStar)‖ ≤
            c * ‖fderiv ℝ (gradient f) xStar (x k - xStar)‖ := by
  by_cases hη_nonneg : 0 ≤ η
  · -- Repackage the local minimizer and positive-definite Hessian hypotheses as a regular zero
    -- for `gradient f`, then specialize the Chapter 3.6.2 source-norm linear convergence theorem.
    have hRegular : IsRegularZero (gradient f) xStar :=
      isRegularZero_gradient_of_isLocalMin_contDiffGradient_posDef
        f xStar U hMin hxStar_mem hU_open hC1Grad hPosDef
    let t : ℝ := (η + 1) / 2
    have hη_lt_t : η < t := by
      dsimp [t]
      linarith
    have ht_lt_one : t < 1 := by
      dsimp [t]
      linarith
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact lt_of_le_of_lt hη_nonneg hη_lt_t
      · exact ht_lt_one
    rcases inexactNewton_converges_linearly
        (gradient f) xStar η t hRegular hη_nonneg hη_lt_t ht_lt_one with
      ⟨ε, hε_pos, hconv⟩
    refine ⟨ε, hε_pos, ?_⟩
    intro x s r ηSeq hx0 hInexact hηBound
    have hlin :
        InexactNewtonLinearConvergence (gradient f) xStar t x :=
      hconv x s r ηSeq (le_of_lt hx0) hInexact hηBound.le
    -- The source theorem already provides the ambient limit and the pointwise source-norm rate;
    -- package the latter as an eventual statement using `Eventually.of_forall`.
    refine ⟨t, ht_mem, hlin.tendsto, ?_⟩
    exact Filter.Eventually.of_forall hlin.linearRate
  · -- If `η < 0`, the forcing bound is impossible because every forcing term is nonnegative.
    refine ⟨1, zero_lt_one, ?_⟩
    intro x s r ηSeq _ _ hηBound
    exfalso
    have hη_neg : η < 0 := lt_of_not_ge hη_nonneg
    have hηSeq_nonneg : 0 ≤ ηSeq 0 := hηBound.nonneg 0
    have hηSeq_le : ηSeq 0 ≤ η := hηBound.le 0
    linarith

/-- Chapter03 Theorem 3.6.7 (2): under the same local minimizer, regularity, and positive
definiteness hypotheses on an open neighborhood `U`, if `x`, `s`, `r`, and `ηSeq` form an
inexact Newton sequence and `‖r k‖ = o(‖gradient f (x k)‖)`, then every sufficiently close
initial iterate generates a sequence converging `Q`-superlinearly to `xStar`. -/
theorem inexactNewton_qSuperlinearlyConvergesTo_of_contDiffGradient_posDef
    (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖gradient f (x k)‖) →
      HasSuperlinearConvergenceTo x xStar := by
  by_cases hη_nonneg : 0 ≤ η
  · -- Reuse the regular-zero bridge to obtain convergence to `xStar`, then apply the generic
    -- residual-little-`o` superlinear package at `F = gradient f`.
    let hRegular :=
      isRegularZero_gradient_of_isLocalMin_contDiffGradient_posDef
        f xStar U hMin hxStar_mem hU_open hC1Grad hPosDef
    rcases tendstoOfForcingBounded (gradient f) xStar η hRegular hη_nonneg hη_lt_one with
      ⟨ε, hε_pos, hconv⟩
    refine ⟨ε, hε_pos, ?_⟩
    intro x s r ηSeq hx0 hInexact hηBound hResidualLittleO
    have hx : Tendsto x atTop (nhds xStar) :=
      hconv x s r ηSeq hx0 hInexact hηBound
    exact inexactNewton_qSuperlinear_of_residual_isLittleO
      (gradient f) xStar hRegular x s r ηSeq hInexact hx hResidualLittleO
  · -- If `η < 0`, the forcing bound is inconsistent because every `ηSeq k` is also nonnegative.
    refine ⟨1, zero_lt_one, ?_⟩
    intro x s r ηSeq _ _ hηBound _
    exfalso
    have hηSeq_nonneg : 0 ≤ ηSeq 0 := hηBound.nonneg 0
    have hηSeq_le : ηSeq 0 ≤ η := hηBound.le 0
    linarith

/-- sun_yuan_otm_ch03_theorem_3_6_7_0190. Chapter03 Theorem 3.6.7 (3): under the same local
minimizer, regularity, and positive definiteness hypotheses on an open neighborhood `U`, if the
Hessian map is locally Lipschitz near `xStar`, and if `x`, `s`, `r`, and `ηSeq` form an inexact
Newton sequence with `‖r k‖ = O(‖gradient f (x k)‖²)`, then every sufficiently close initial
iterate generates a sequence converging `Q`-quadratically to `xStar`. -/
theorem inexactNewton_qQuadraticallyConvergesTo_of_contDiffGradient_posDef
    (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hLipHessian :
      ∃ r > 0, ∃ γ : NNReal, LipschitzOnWith γ (hessianAt f) (Metric.ball xStar r))
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ((fun k ↦ ‖r k‖) =O[atTop] fun k ↦ ‖gradient f (x k)‖ ^ (2 : ℕ)) →
      HasQuadraticConvergenceTo x xStar := by
  by_cases hη_nonneg : 0 ≤ η
  · -- Reinterpret the Hessian Lipschitz hypothesis as a Lipschitz derivative bound for
    -- `gradient f`, then combine bounded-forcing convergence with the generic ambient quadratic
    -- next-step estimate.
    let hRegular :=
      isRegularZero_gradient_of_isLocalMin_contDiffGradient_posDef
        f xStar U hMin hxStar_mem hU_open hC1Grad hPosDef
    have hLipGrad :
        ∃ r > 0, ∃ γ : NNReal,
          LipschitzOnWith γ (fderiv ℝ (gradient f)) (Metric.ball xStar r) := by
      simpa [hessianAt] using hLipHessian
    rcases tendstoOfForcingBounded (gradient f) xStar η hRegular hη_nonneg hη_lt_one with
      ⟨ε, hε_pos, hconv⟩
    refine ⟨ε, hε_pos, ?_⟩
    intro x s r ηSeq hx0 hInexact hηBound hResidualSq
    have hx : Tendsto x atTop (nhds xStar) :=
      hconv x s r ηSeq hx0 hInexact hηBound
    refine ⟨hx, ?_⟩
    exact inexactNewtonAmbientNext_isBigO_errorSq_ofResidualFunctionSq
      (gradient f) xStar hRegular hLipGrad hInexact hηBound hx hResidualSq
  · -- Negative forcing bounds are impossible for the same reason as in clause (2).
    refine ⟨1, zero_lt_one, ?_⟩
    intro x s r ηSeq _ _ hηBound _
    exfalso
    have hηSeq_nonneg : 0 ≤ ηSeq 0 := hηBound.nonneg 0
    have hηSeq_le : ηSeq 0 ≤ η := hηBound.le 0
    linarith

end InexactNewtonMethod
