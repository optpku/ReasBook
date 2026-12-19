/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import ReasLib.Analysis.Calculus.FDeriv.Inverse
import ReasLib.Analysis.Normed.Operator.LowerBound

open scoped Topology
open Filter

section RegularZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Source/core/bridge triage:
-- * source-facing: the Chapter 3.6 owner `IsRegularZero`
-- * core/canonical: `ContinuousLinearMap.IsInvertible` and local inverse-function APIs
-- * bridge/view: this explicit two-sided norm comparison near a regular zero

/- A regular zero provides a C¹ germ at the root. -/
#check (@_root_.IsRegularZero.contDiffAt E _ _ :
  ∀ (F : E → E) (xStar : E), IsRegularZero F xStar → ContDiffAt ℝ 1 F xStar)

/- The C¹ germ gives the first-order remainder estimate (3.6.20) on an open ball. -/
#check (@_root_.IsRegularZero.exists_norm_remainder_le E _ _ :
  ∀ (F : E → E) (xStar : E), ∀ (γ : ℝ), IsRegularZero F xStar → 0 < γ →
    ∃ δ > 0, ∀ {y : E}, ‖y - xStar‖ < δ →
      ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ ≤ γ * ‖y - xStar‖)

/- The inverse controls the displacement norm by the norm of the derivative image. -/
#check (@_root_.ContinuousLinearMap.norm_le_norm_inverse_mul_norm_apply ℝ E E _ _ _ _ _ :
  ∀ (A : E →L[ℝ] E), A.IsInvertible → ∀ (z : E), ‖z‖ ≤ ‖A.inverse‖ * ‖A z‖)

/-- Helper for Chapter03 Lemma 3.6.3: the remainder estimate gives the upper residual bound
`‖F y‖ ≤ ‖A (y - xStar)‖ + γ * ‖y - xStar‖`. -/
lemma norm_residual_le_norm_linearization_add
    (F : E → E) (A : E →L[ℝ] E) (xStar y : E) (γ : ℝ)
    (h_root : F xStar = 0)
    (h_remainder :
      ‖F y - F xStar - A (y - xStar)‖ ≤ γ * ‖y - xStar‖) :
    ‖F y‖ ≤ ‖A (y - xStar)‖ + γ * ‖y - xStar‖ := by
  -- Split `F y` into its linear part and the first-order remainder, then use the triangle
  -- inequality.
  calc
    ‖F y‖ =
        ‖(F y - F xStar - A (y - xStar)) + A (y - xStar)‖ := by
          rw [sub_add_cancel, h_root, sub_zero]
    _ ≤ ‖F y - F xStar - A (y - xStar)‖ + ‖A (y - xStar)‖ := norm_add_le _ _
    _ ≤ γ * ‖y - xStar‖ + ‖A (y - xStar)‖ := add_le_add_left h_remainder _
    _ = ‖A (y - xStar)‖ + γ * ‖y - xStar‖ := add_comm _ _

/-- Helper for Chapter03 Lemma 3.6.3: the same remainder estimate also bounds the linearized
image by the source norm plus the remainder term. -/
lemma norm_linearization_le_norm_residual_add
    (F : E → E) (A : E →L[ℝ] E) (xStar y : E) (γ : ℝ)
    (h_root : F xStar = 0)
    (h_remainder :
      ‖F y - F xStar - A (y - xStar)‖ ≤ γ * ‖y - xStar‖) :
    ‖A (y - xStar)‖ ≤ ‖F y‖ + γ * ‖y - xStar‖ := by
  -- Rewrite the linearized term as `F y` minus the remainder and apply the triangle inequality.
  calc
    ‖A (y - xStar)‖ =
        ‖F y - (F y - F xStar - A (y - xStar))‖ := by
          rw [h_root, sub_zero, sub_sub_cancel]
    _ ≤ ‖F y‖ + ‖F y - F xStar - A (y - xStar)‖ := norm_sub_le _ _
    _ ≤ ‖F y‖ + γ * ‖y - xStar‖ := add_le_add_right h_remainder _

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Lemma_3_6_3.lean

If `xStar` is a regular zero of `F`, its Fréchet derivative is invertible. With
`β = ‖(fderiv ℝ F xStar).inverse‖` and
`α = max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)`, the residual norm
`‖F y‖` is bounded above and below by the specified multiples of `‖y - xStar‖`
for `y` sufficiently close to `xStar`. The real normed-space statement
specializes to the source statement on `ℝⁿ`.
-/
#check (@_root_.IsRegularZero.exists_norm_bounds E _ _ :
  ∀ (F : E → E) (xStar : E), IsRegularZero F xStar →
    let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
    let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
    ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ →
      (1 / α) * ‖y - xStar‖ ≤ ‖F y‖ ∧ ‖F y‖ ≤ α * ‖y - xStar‖)

end RegularZero
