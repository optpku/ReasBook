/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.SR1.Stability
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Semantic recall:
-- * `HasLocalLipschitzHessianMatrixAt` is the Chapter 3 owner for the local Hessian model.
-- * `sr1Update` and `sr1Residual` are the Chapter 5 owners for the SR1 update formula.
--
-- This file keeps the source-facing SR1-with-skipping recursion and uniform linear independence
-- hypothesis explicit, while reusing the canonical Hessian owner directly.

/-- A local Lipschitz Hessian matrix field is bounded on some ball about `xStar`. This supplies
the bounded-neighborhood part of the source hypothesis from the Chapter 3 canonical owner. -/
theorem HasLocalLipschitzHessianMatrixAt.exists_ball_norm_bound
    {f : Point → ℝ} {G : Point → MatrixN} {xStar : Point}
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar) :
    ∃ ε > 0, ∃ M, 0 ≤ M ∧ ∀ x, x ∈ Metric.ball xStar ε → ‖G x‖ ≤ M := by
  rcases h_hessian with ⟨ε, hε, _hDeriv, L, hL_nonneg, hL⟩
  refine ⟨ε, hε, ‖G xStar‖ + L * ε, by positivity, ?_⟩
  intro x hx
  have hxStar : xStar ∈ Metric.ball xStar ε := Metric.mem_ball_self hε
  have hnorm_lt : ‖x - xStar‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  -- Compare `G x` to the fixed center value `G xStar`, then use the Lipschitz estimate.
  calc
    ‖G x‖ = ‖(G x - G xStar) + G xStar‖ := by rw [sub_add_cancel]
    _ ≤ ‖G x - G xStar‖ + ‖G xStar‖ := norm_add_le _ _
    _ ≤ L * ‖x - xStar‖ + ‖G xStar‖ := by
          gcongr
          exact hL x xStar hx hxStar
    _ ≤ L * ε + ‖G xStar‖ := by
          gcongr
    _ = ‖G xStar‖ + L * ε := by ring

/-- Helper for Chapter05 Theorem 5.1.3: if the SR1 denominator is nonzero, then the raw SR1
update sends the secant vector `y` to the step `s`. -/
private theorem sr1Update_toEuclideanLin_apply
    (H : MatrixN) (s y : Point) (hdenom : dotProduct (sr1Residual H y s) y ≠ 0) :
    Matrix.toEuclideanLin (sr1Update H s y) y = s := by
  let r := sr1Residual H y s
  have hcorr :
      Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y = r := by
    -- Evaluate the rank-one SR1 correction on the secant vector before canceling the denominator.
    calc
      Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y
          = (dotProduct r y)⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec r r) y := by
              simp
      _ = (dotProduct r y)⁻¹ • (dotProduct r y • r) := by
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            simp [Matrix.vecMulVec_mulVec]
      _ = r := by
            simp [hdenom, r]
  -- Expand the SR1 update and rewrite the correction term back to the residual `s - H y`.
  calc
    Matrix.toEuclideanLin (sr1Update H s y) y
        = Matrix.toEuclideanLin
            (H + (dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y := by
              simp [sr1Update, r]
    _ = Matrix.toEuclideanLin H y +
          Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) y := by
          simp
    _ = Matrix.toEuclideanLin H y + r := by
          rw [hcorr]
    _ = s := by
          dsimp [r, sr1Residual]
          abel

/-- Helper for Chapter05 Theorem 5.1.3: if `H` already satisfies the inverse secant equation
`H y = s`, then the SR1 correction vanishes and the update leaves `H` unchanged. -/
theorem sr1Update_eq_self_of_exactSecant
    (H : MatrixN) (s y : Point)
    (hsec : Matrix.toEuclideanLin H y = s) :
    sr1Update H s y = H := by
  -- Exact secant data make the SR1 residual zero, so the rank-one correction disappears.
  have hres : sr1Residual H y s = 0 := by
    simp [sr1Residual, hsec]
  simp [sr1Update, hres]

/-- Helper for Chapter05 Theorem 5.1.3: scaling one SR1 stage by a common nonzero factor leaves
the SR1 update unchanged. -/
theorem sr1Update_eq_of_commonScale
    (H : MatrixN) (s y : Point) {c : ℝ} (hc : c ≠ 0) :
    sr1Update H (c • s) (c • y) = sr1Update H s y := by
  let r : Point := sr1Residual H y s
  have hres : sr1Residual H (c • y) (c • s) = c • r := by
    -- Pull the common nonzero scale through the residual once so the rank-one correction can
    -- be canceled entrywise.
    simp [r, sr1Residual, smul_sub]
  by_cases hden : dotProduct r y = 0
  · simp [sr1Update, r, hres, hden, smul_dotProduct, dotProduct_smul]
  · ext i j
    -- Expand the rank-one term entrywise and cancel the common scale using `c ≠ 0`.
    simp [sr1Update, r, hres, Matrix.vecMulVec_apply, smul_dotProduct, dotProduct_smul]
    field_simp [hc]

/-- The inverse-Hessian SR1 recursion with skipping rule parameter `r`: at stage `k`, set
`v_k = s_k - H_k y_k`; if `r * ‖y_k‖ * ‖v_k‖ ≤ |⟪v_k, y_k⟫|`, apply the rank-one SR1 update,
and otherwise keep `H_(k+1) = H_k`. This reuses the Chapter 5 owner `sr1Update`, whose
totalized inverse matches the displayed rank-one formula even in the degenerate case
`⟪v_k, y_k⟫ = 0`. -/
def sr1InverseUpdateWithSkippingRule (H : MatrixN) (s y : Point) (r : ℝ) : MatrixN :=
  let v := sr1Residual H y s
  if _ : r * ‖y‖ * ‖v‖ ≤ |dotProduct v y| then
    sr1Update H s y
  else
    H

/-- On the guard-true branch, `sr1InverseUpdateWithSkippingRule` is exactly the Chapter 5 SR1
update. -/
theorem sr1InverseUpdateWithSkippingRule_eq_sr1Update
    (H : MatrixN) (s y : Point) (r : ℝ) :
    r * ‖y‖ * ‖sr1Residual H y s‖ ≤ |dotProduct (sr1Residual H y s) y| →
      sr1InverseUpdateWithSkippingRule H s y r = sr1Update H s y := by
  intro hskip
  simp [sr1InverseUpdateWithSkippingRule, hskip]

/-- If the skipping inequality fails, `sr1InverseUpdateWithSkippingRule` keeps the current
inverse-Hessian approximation unchanged. -/
theorem sr1InverseUpdateWithSkippingRule_eq_self_of_not_skip
    (H : MatrixN) (s y : Point) (r : ℝ)
    (hskip :
      ¬ r * ‖y‖ * ‖sr1Residual H y s‖ ≤ |dotProduct (sr1Residual H y s) y|) :
    sr1InverseUpdateWithSkippingRule H s y r = H := by
  dsimp [sr1InverseUpdateWithSkippingRule]
  rw [if_neg hskip]

/-- Even on the guard-true branch, a zero SR1 denominator forces
`sr1InverseUpdateWithSkippingRule` to keep the current matrix. -/
theorem sr1InverseUpdateWithSkippingRule_eq_self_of_zero_denominator
    (H : MatrixN) (s y : Point) (r : ℝ)
    (hdenom : dotProduct (sr1Residual H y s) y = 0) :
    sr1InverseUpdateWithSkippingRule H s y r = H := by
  by_cases hskip : r * ‖y‖ * ‖sr1Residual H y s‖ ≤ |dotProduct (sr1Residual H y s) y|
  · rw [sr1InverseUpdateWithSkippingRule_eq_sr1Update H s y r hskip]
    simp [sr1Update, hdenom]
  · simp [sr1InverseUpdateWithSkippingRule, hskip]

/-- The inverse-Hessian SR1 skipping inequality `(5.1.26)` for the stage data
`(H, s, y)` and parameter `r`. -/
def SR1SkippingRuleHolds (H : MatrixN) (s y : Point) (r : ℝ) : Prop :=
  r * ‖y‖ * ‖sr1Residual H y s‖ ≤ |dotProduct (sr1Residual H y s) y|

/-- Helper for Chapter05 Theorem 5.1.3: scaling one SR1 stage by a common nonnegative factor
preserves the skipping inequality. This is the normalization transport used later when raw secant
data are rewritten into unit-scale window coordinates. -/
theorem sr1SkippingRuleHolds_of_nonnegScale
    (H : MatrixN) (s y : Point) (r c : ℝ)
    (hc : 0 ≤ c)
    (hskip : SR1SkippingRuleHolds H s y r) :
    SR1SkippingRuleHolds H (c • s) (c • y) r := by
  have hres : sr1Residual H (c • y) (c • s) = c • sr1Residual H y s := by
    -- The scaled residual carries the same common factor as the scaled stage data.
    simp [sr1Residual, smul_sub]
  have hscaled :
      (c * c) * (r * ‖y‖ * ‖sr1Residual H y s‖) ≤
        (c * c) * |dotProduct (sr1Residual H y s) y| := by
    -- Multiply the raw skip inequality by the common nonnegative scale factor `c²`.
    exact mul_le_mul_of_nonneg_left hskip (by positivity)
  -- Rewrite the scaled inequality into the normalized SR1 spelling.
  simpa [SR1SkippingRuleHolds, hres, norm_smul, Real.norm_of_nonneg hc, smul_dotProduct,
    dotProduct_smul, abs_mul, abs_of_nonneg hc, mul_assoc, mul_left_comm, mul_comm] using hscaled

/-- Helper for Chapter05 Theorem 5.1.3: the SR1 skipping inequality survives the standard
normalization by the inverse step norm. -/
theorem sr1SkippingRuleHolds_normalized
    (H : MatrixN) (s y : Point) (r : ℝ)
    (hskip : SR1SkippingRuleHolds H s y r) :
    SR1SkippingRuleHolds H ((‖s‖)⁻¹ • s) ((‖s‖)⁻¹ • y) r := by
  -- This is the common-scale transport specialized to the normalization scalar `‖s‖⁻¹`.
  exact sr1SkippingRuleHolds_of_nonnegScale H s y r ‖s‖⁻¹ (inv_nonneg.mpr (norm_nonneg _)) hskip

/-- An inverse-Hessian SR1 sequence with skipping rule parameter `r` starts from a symmetric
initial inverse-Hessian approximation, has `0 < r < 1`, and evolves by the one-step owner
`sr1InverseUpdateWithSkippingRule` at each stage. -/
def IsSR1InverseSequenceWithSkippingRule
    (H : ℕ → MatrixN) (s y : ℕ → Point) (r : ℝ) : Prop :=
  (H 0).IsSymm ∧
    0 < r ∧
      r < 1 ∧
        ∀ k : ℕ, H (k + 1) = sr1InverseUpdateWithSkippingRule (H k) (s k) (y k) r

/-- The stage update formula extracted from `IsSR1InverseSequenceWithSkippingRule`. -/
theorem IsSR1InverseSequenceWithSkippingRule.step_eq
    {H : ℕ → MatrixN} {s y : ℕ → Point} {r : ℝ}
    (hSR1 : IsSR1InverseSequenceWithSkippingRule H s y r) (k : ℕ) :
    H (k + 1) = sr1InverseUpdateWithSkippingRule (H k) (s k) (y k) r :=
  hSR1.2.2.2 k

/-- Helper for Chapter05 Theorem 5.1.3: symmetry propagates through every stage of an inverse-
Hessian SR1 sequence with skipping rule. -/
theorem IsSR1InverseSequenceWithSkippingRule.matrix_isSymm
    {H : ℕ → MatrixN} {s y : ℕ → Point} {r : ℝ}
    (hSR1 : IsSR1InverseSequenceWithSkippingRule H s y r) :
    ∀ k : ℕ, (H k).IsSymm := by
  intro k
  induction k with
  | zero =>
      -- The initial matrix is symmetric by hypothesis.
      exact hSR1.1
  | succ k ih =>
      -- One SR1 skipping step preserves symmetry on both branches of the guard.
      rw [hSR1.step_eq k]
      dsimp [sr1InverseUpdateWithSkippingRule]
      split_ifs with hskip
      · have hRankOneSymm :
            (Matrix.vecMulVec
              (sr1Residual (H k) (y k) (s k))
              (sr1Residual (H k) (y k) (s k))).IsSymm := by
            -- The SR1 correction is the self outer product `r rᵀ`, hence symmetric.
            refine Matrix.IsSymm.ext ?_
            intro i j
            simp [Matrix.vecMulVec_apply, mul_comm]
        -- Expand the update and combine symmetry of the base matrix with the rank-one correction.
        simpa [sr1Update] using
          ih.add (hRankOneSymm.smul ((dotProduct (sr1Residual (H k) (y k) (s k)) (y k))⁻¹))
      · exact ih

/-- Helper for Chapter05 Theorem 5.1.3: convergence to `xStar` puts two consecutive iterates
inside any fixed ball about `xStar` eventually. -/
theorem Tendsto.eventually_mem_ball_and_succ_mem_ball
    {x : ℕ → Point} {xStar : Point} {ε : ℝ}
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε ∧ x (k + 1) ∈ Metric.ball xStar ε := by
  have hxBall : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε :=
    h_tendsto.eventually (Metric.ball_mem_nhds xStar hε)
  have hxSuccTendsto : Tendsto (fun k ↦ x (k + 1)) atTop (nhds xStar) := by
    convert h_tendsto.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext k
    simp [Function.comp]
  have hxSuccBall : ∀ᶠ k in atTop, x (k + 1) ∈ Metric.ball xStar ε :=
    hxSuccTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  -- Intersect the tail events for `x k` and `x (k + 1)`.
  filter_upwards [hxBall, hxSuccBall] with k hk hkSucc
  exact ⟨hk, hkSucc⟩

/-- Helper for Chapter05 Theorem 5.1.3: if the iterate step vanishes, then the corresponding
secant vector also vanishes. -/
theorem secant_eq_zero_of_step_eq_zero
    (f : Point → ℝ) (x s y : ℕ → Point)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    {k : ℕ} (hk : s k = 0) :
    y k = 0 := by
  have hx : x (k + 1) = x k := by
    rw [h_s k] at hk
    exact sub_eq_zero.mp hk
  -- Once the consecutive iterates coincide, the gradient difference is literally zero.
  simp [h_y k, hx]

/-- Helper for Chapter05 Theorem 5.1.3: the totalized inverse of a norm cancels one power of
that norm. This keeps later normalized-secant estimates uniform even when the step is `0`. -/
lemma inv_norm_mul_sq (v : Point) :
    ‖v‖⁻¹ * ‖v‖ ^ (2 : ℕ) = ‖v‖ := by
  by_cases hv : ‖v‖ = 0
  · -- On the zero-step branch, the totalized inverse is `0`, so both sides vanish.
    simp [hv]
  · -- Away from `0`, one inverse factor cancels exactly.
    rw [pow_two]
    field_simp [hv]

/-- Helper for Chapter05 Theorem 5.1.3: a normalized step always has norm at most `1`. -/
lemma norm_inv_smul_le_one (v : Point) :
    ‖(‖v‖)⁻¹ • v‖ ≤ (1 : ℝ) := by
  by_cases hv : ‖v‖ = 0
  · -- The zero step stays zero after totalized normalization.
    simp [hv]
  · -- Otherwise the normalization has unit norm.
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hcancel : ‖v‖⁻¹ * ‖v‖ = 1 := by
      field_simp [hv]
    rw [hcancel]

/-- Helper for Chapter05 Theorem 5.1.3: every normalized vector is either `0` or has unit
norm. This is the exact window invariant needed by the finite frozen-skip transfer. -/
lemma invNormSmul_eq_zero_or_norm_eq_one (v : Point) :
    (‖v‖)⁻¹ • v = 0 ∨ ‖(‖v‖)⁻¹ • v‖ = 1 := by
  by_cases hv : v = 0
  · -- The zero step stays zero under the totalized normalization.
    left
    simp [hv]
  · -- Away from `0`, the normalized vector has exactly unit norm.
    right
    have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    field_simp [hnorm]

/-- Helper for Chapter05 Theorem 5.1.3: if a normalized step vanishes, then the corresponding
normalized secant vanishes as well. This is the zero-stage compatibility needed before the
finite-window perturbation argument can focus on the unit-norm stages. -/
lemma normalizedSecant_eq_zero_of_normalizedStep_eq_zero
    (f : Point → ℝ) (x s y : ℕ → Point)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    {k : ℕ}
    (hk : (‖s k‖)⁻¹ • s k = 0) :
    (‖s k‖)⁻¹ • y k = 0 := by
  by_cases hs0 : s k = 0
  · -- A zero raw step forces the secant itself to vanish before normalization.
    have hy0 : y k = 0 :=
      secant_eq_zero_of_step_eq_zero f x s y h_s h_y hs0
    simp [hs0, hy0]
  · -- Otherwise the normalization scalar is nonzero, contradicting the vanishing normalized step.
    have hscale : (‖s k‖)⁻¹ ≠ 0 := by
      exact inv_ne_zero (norm_ne_zero_iff.mpr hs0)
    rcases smul_eq_zero.mp hk with hscalar | hs
    · exact (hscale hscalar).elim
    · exact (hs0 hs).elim

/-- A step sequence is uniformly linearly independent when there are a window length `m` and a
uniform determinant lower bound `β > 0` such that every block of `m` consecutive steps contains
`n` steps whose normalized coordinate matrix has determinant of absolute value at least `β`. -/
def HasUniformlyLinearlyIndependentSteps (s : ℕ → Point) : Prop :=
  ∃ m : ℕ, n ≤ m ∧ ∃ β > 0, ∀ k : ℕ,
    ∃ ι : Fin n → ℕ,
      StrictMono ι ∧
        (∀ j : Fin n, k ≤ ι j) ∧
          (∀ j : Fin n, ι j < k + m) ∧
            β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|

/-- Helper for Chapter05 Theorem 5.1.3: a positive determinant lower bound on the normalized
selected-step matrix forces the selected raw steps to be nonzero and linearly independent. -/
theorem normalizedStepDetLowerBound_imp_selectedLinearIndependent
    (s : ℕ → Point) (ι : Fin n → ℕ) {β : ℝ}
    (hβ : 0 < β)
    (hdet :
      β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    (∀ j : Fin n, s (ι j) ≠ 0) ∧
      LinearIndependent ℝ (fun j : Fin n ↦ s (ι j)) := by
  let U : MatrixN := fun i j ↦ (((‖s (ι j)‖)⁻¹ • s (ι j)) i)
  have hdet_ne : U.det ≠ 0 := by
    intro hzero
    have habs_zero : |U.det| = 0 := by simp [hzero]
    have : β ≤ 0 := by simpa [U] using hdet.trans_eq habs_zero
    exact (not_le_of_gt hβ) this
  have hU_unit : IsUnit U := by
    refine (Matrix.isUnit_iff_isUnit_det U).2 ?_
    exact isUnit_iff_ne_zero.mpr hdet_ne
  have hlinNormalizedCols : LinearIndependent ℝ U.col := by
    exact
      ((Matrix.linearIndependent_cols_iff_isUnit : LinearIndependent ℝ U.col ↔ IsUnit U)).2
        hU_unit
  have hlinNormalized' :
      LinearIndependent ℝ
        (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm) ∘ U.col) := by
    -- Re-express the independent columns as Euclidean points built from their coordinate data.
    exact hlinNormalizedCols.map'
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)
      (by simp)
  have hcol_eq :
      (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm) ∘ U.col) =
        (fun j : Fin n ↦ WithLp.toLp 2 (fun i : Fin n ↦ ‖s (ι j)‖⁻¹ * (s (ι j)).ofLp i)) := by
    funext j
    ext i
    rfl
  have hlinNormalized'' :
      LinearIndependent ℝ
        (fun j : Fin n ↦ WithLp.toLp 2 (fun i : Fin n ↦ ‖s (ι j)‖⁻¹ * (s (ι j)).ofLp i)) := by
    rw [← hcol_eq]
    exact hlinNormalized'
  have hlinNormalized :
      LinearIndependent ℝ (fun j : Fin n ↦ ((‖s (ι j)‖)⁻¹ • s (ι j))) := by
    -- The explicit coordinate reconstruction is exactly the normalized-point family.
    have hpoint_eq :
        (fun j : Fin n ↦ WithLp.toLp 2 (fun i : Fin n ↦ ‖s (ι j)‖⁻¹ * (s (ι j)).ofLp i)) =
          (fun j : Fin n ↦ ((‖s (ι j)‖)⁻¹ • s (ι j))) := by
      funext j
      ext i
      simp
    rw [← hpoint_eq]
    exact hlinNormalized''
  have hs_nonzero : ∀ j : Fin n, s (ι j) ≠ 0 := by
    intro j hsj
    have hnorm_ne : ((‖s (ι j)‖)⁻¹ • s (ι j)) ≠ 0 := hlinNormalized.ne_zero j
    exact hnorm_ne (by simp [hsj])
  have hlinRawScaled :
      LinearIndependent ℝ
        (fun j : Fin n ↦
          ((Units.mk0 ‖s (ι j)‖ (norm_ne_zero_iff.mpr (hs_nonzero j)) : ℝˣ) : ℝ) •
            ((‖s (ι j)‖)⁻¹ • s (ι j))) := by
    -- Rescale each normalized step by its nonzero norm to recover the raw step family.
    exact hlinNormalized.units_smul
      (fun j ↦ Units.mk0 ‖s (ι j)‖ (norm_ne_zero_iff.mpr (hs_nonzero j)))
  have hlinRaw : LinearIndependent ℝ (fun j : Fin n ↦ s (ι j)) := by
    -- Each rescaled normalized step is definitionally the corresponding raw step.
    convert hlinRawScaled using 1
    funext j
    simp [smul_smul, hs_nonzero j]
  exact ⟨hs_nonzero, hlinRaw⟩

/-- Helper for Chapter05 Theorem 5.1.3: every uniformly linearly independent step window contains
`n` raw steps that are nonzero and linearly independent. -/
theorem HasUniformlyLinearlyIndependentSteps.exists_selectedIndependentWindow
    {s : ℕ → Point}
    (h_steps : HasUniformlyLinearlyIndependentSteps s) :
    ∃ m : ℕ, n ≤ m ∧ ∃ β : ℝ, β > 0 ∧ ∀ k : ℕ,
      ∃ ι : Fin n → ℕ,
        StrictMono ι ∧
          (∀ j : Fin n, k ≤ ι j) ∧
            (∀ j : Fin n, ι j < k + m) ∧
              (∀ j : Fin n, s (ι j) ≠ 0) ∧
                LinearIndependent ℝ (fun j : Fin n ↦ s (ι j)) := by
  rcases h_steps with ⟨m, hm, β, hβ, hwindow⟩
  refine ⟨m, hm, β, hβ, ?_⟩
  intro k
  rcases hwindow k with ⟨ι, hιmono, hιge, hιlt, hdet⟩
  rcases normalizedStepDetLowerBound_imp_selectedLinearIndependent s ι hβ hdet with
    ⟨hs_nonzero, hlin⟩
  exact ⟨ι, hιmono, hιge, hιlt, hs_nonzero, hlin⟩

/-- Helper for Chapter05 Theorem 5.1.3: a fixed determinant lower bound on every translated
length-`m` window upgrades directly to a selected nonzero linearly independent raw-step
subfamily in that window. -/
theorem selectedIndependentWindow_of_selectedDetLowerBound
    {s : ℕ → Point} {m : ℕ} {β : ℝ}
    (hβ : 0 < β)
    (hWindowDet :
      ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    ∀ k : ℕ,
      ∃ ι : Fin n → ℕ,
        StrictMono ι ∧
          (∀ j : Fin n, k ≤ ι j) ∧
            (∀ j : Fin n, ι j < k + m) ∧
              (∀ j : Fin n, s (ι j) ≠ 0) ∧
                LinearIndependent ℝ (fun j : Fin n ↦ s (ι j)) := by
  intro k
  rcases hWindowDet k with ⟨ι, hιmono, hιge, hιlt, hdet⟩
  -- Convert the determinant lower bound into the raw-step independence package once.
  rcases normalizedStepDetLowerBound_imp_selectedLinearIndependent s ι hβ hdet with
    ⟨hs_nonzero, hlin⟩
  exact ⟨ι, hιmono, hιge, hιlt, hs_nonzero, hlin⟩

/-- Helper for Chapter05 Theorem 5.1.3: a translated determinant witness can be reindexed by
local window positions, so later finite-window arguments can work with `ρ : Fin n → Fin m`
instead of global naturals. -/
theorem selectedLocalIndependentWindow_of_selectedDetLowerBound
    {s : ℕ → Point} {m : ℕ} {β : ℝ}
    (hβ : 0 < β)
    (hWindowDet :
      ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    ∀ k : ℕ,
      ∃ ρ : Fin n → Fin m,
        StrictMono ρ ∧
          (∀ j : Fin n, s (k + ρ j) ≠ 0) ∧
            LinearIndependent ℝ (fun j : Fin n ↦ s (k + ρ j)) ∧
              β ≤ |Matrix.det (fun i j ↦ ((‖s (k + ρ j)‖)⁻¹ • s (k + ρ j)) i)| := by
  intro k
  rcases hWindowDet k with ⟨ι, hιmono, hιge, hιlt, hdet⟩
  rcases normalizedStepDetLowerBound_imp_selectedLinearIndependent s ι hβ hdet with
    ⟨hs_nonzero, hlin⟩
  have hρ_lt : ∀ j : Fin n, ι j - k < m := by
    intro j
    rcases Nat.exists_eq_add_of_le (hιge j) with ⟨q, hq⟩
    have hq_lt : q < m := by
      have : k + q < k + m := by simpa [hq] using hιlt j
      exact Nat.add_lt_add_iff_left.mp this
    simpa [hq]
  let ρ : Fin n → Fin m := fun j ↦
    ⟨ι j - k, hρ_lt j⟩
  have hρ_eq : ∀ j : Fin n, ι j = k + ρ j := by
    intro j
    dsimp [ρ]
    exact (Nat.add_sub_of_le (hιge j)).symm
  have hρmono : StrictMono ρ := by
    intro a b hab
    have hlt : k + (ρ a : ℕ) < k + (ρ b : ℕ) := by
      simpa [hρ_eq a, hρ_eq b] using hιmono hab
    exact Nat.add_lt_add_iff_left.mp hlt
  have hs_nonzero_local : ∀ j : Fin n, s (k + ρ j) ≠ 0 := by
    intro j
    simpa [hρ_eq j] using hs_nonzero j
  have hlin_local : LinearIndependent ℝ (fun j : Fin n ↦ s (k + ρ j)) := by
    simpa [hρ_eq] using hlin
  have hdet_local :
      β ≤ |Matrix.det (fun i j ↦ ((‖s (k + ρ j)‖)⁻¹ • s (k + ρ j)) i)| := by
    simpa [hρ_eq] using hdet
  exact ⟨ρ, hρmono, hs_nonzero_local, hlin_local, hdet_local⟩

/-- Helper for Chapter05 Theorem 5.1.3: if every length-`m` window contains `n` raw steps that
are linearly independent, then the full ordered window already spans all of `Point`. -/
theorem windowSpan_eq_top_of_selectedIndependent
    {s : ℕ → Point} {m : ℕ}
    (hWindowIndependent :
      ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                (∀ j : Fin n, s (ι j) ≠ 0) ∧
                  LinearIndependent ℝ (fun j : Fin n ↦ s (ι j))) :
    ∀ k : ℕ, Submodule.span ℝ (Set.range fun i : Fin m ↦ s (k + i)) = ⊤ := by
  intro k
  rcases hWindowIndependent k with ⟨ι, _hιmono, hιge, hιlt, _hs_nonzero, hlin⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ Point := by
    simpa using
      (show Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) by simp)
  have hSelectedTop :
      Submodule.span ℝ (Set.range fun j : Fin n ↦ s (ι j)) = ⊤ := by
    -- The selected family has cardinality `n = finrank ℝ Point`, so linear independence makes it
    -- a basis of the ambient space.
    exact hlin.span_eq_top_of_card_eq_finrank' hcard
  have hSelectedSubset :
      Set.range (fun j : Fin n ↦ s (ι j)) ⊆ Set.range fun i : Fin m ↦ s (k + i) := by
    intro z hz
    rcases hz with ⟨j, rfl⟩
    rcases Nat.exists_eq_add_of_le (hιge j) with ⟨q, hq⟩
    have hq_lt : k + q < k + m := by
      simpa [hq] using hιlt j
    have hqm : q < m := Nat.add_lt_add_iff_left.mp hq_lt
    refine ⟨⟨q, hqm⟩, ?_⟩
    simpa [hq]
  have htop_le :
      ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin m ↦ s (k + i)) := by
    rw [← hSelectedTop]
    exact Submodule.span_mono hSelectedSubset
  -- Once the ordered window contains a spanning selected subfamily, its own span is all of
  -- `Point`.
  exact top_unique htop_le

/-- Helper for Chapter05 Theorem 5.1.3: a translated-window determinant lower bound already
forces the whole ordered window to span `Point`. -/
theorem windowSpan_eq_top_of_selectedDetLowerBound
    {s : ℕ → Point} {m : ℕ} {β : ℝ}
    (hβ : 0 < β)
    (hWindowDet :
      ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    ∀ k : ℕ, Submodule.span ℝ (Set.range fun i : Fin m ↦ s (k + i)) = ⊤ := by
  -- First upgrade the determinant data to a selected independent subfamily, then reuse the
  -- ordered-window span theorem.
  exact
    windowSpan_eq_top_of_selectedIndependent
      (selectedIndependentWindow_of_selectedDetLowerBound hβ hWindowDet)

/-- Helper for Chapter05 Theorem 5.1.3: eventually the secant vector `y k` differs from the
linearized Hessian action `G (x k) • s k` by the quadratic Taylor remainder attached to
`gradient f`. -/
theorem eventually_secantRemainder_le_quadraticStepError
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (xStar : Point)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : NNReal, ∀ᶠ k in atTop,
      ‖y k - Matrix.toEuclideanLin (G (x k)) (s k)‖ ≤ ((γ : ℝ) / 2) * ‖s k‖ ^ (2 : ℕ) := by
  rcases localGradientFDerivLipschitzData f G xStar h_hessian with
    ⟨ε, hε, γ, hDiff, hFDeriv, hLip⟩
  refine ⟨ε, hε, γ, ?_⟩
  -- Freeze one tail where both consecutive iterates stay inside the same Hessian ball.
  filter_upwards [Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hε] with k hk
  rcases hk with ⟨hxk, hxk1⟩
  have hsx : x k + s k = x (k + 1) := by
    rw [h_s k]
    abel
  have hTaylor :=
    quadraticRemainderBound_of_fderiv_lipschitzOn
      (Metric.ball xStar ε)
      (gradient f)
      (x k)
      (s k)
      γ
      Metric.isOpen_ball
      (convex_ball xStar ε)
      hxk
      hDiff
      hLip
      (by simpa [hsx] using hxk1)
  -- Rewrite the generic Taylor remainder into the secant notation used by the SR1 theorem.
  simpa [h_y k, hsx, hFDeriv (x k) hxk, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    hTaylor

/-- Helper for Chapter05 Theorem 5.1.3: the normalized secant vectors
`((‖s k‖)⁻¹) • y k` are uniformly bounded on a tail near `xStar`. -/
theorem eventually_normalizedSecant_norm_le
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (xStar : Point)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ‖((‖s k‖)⁻¹) • y k‖ ≤ C := by
  rcases eventually_secantRemainder_le_quadraticStepError
      f G x s y xStar h_hessian h_s h_y h_tendsto with
    ⟨εDeriv, hεDeriv, γ, hTailError⟩
  rcases h_hessian.exists_ball_norm_bound with ⟨εBound, hεBound, M, hM_nonneg, hM⟩
  let ε : ℝ := min εDeriv εBound
  have hε : 0 < ε := lt_min hεDeriv hεBound
  let C : ℝ := M + (γ : ℝ) * ε
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_nonneg, ?_⟩
  -- Work on a tail where both ball constraints and the quadratic secant remainder hold.
  filter_upwards [Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hε, hTailError] with
      k hkBall hkErr
  rcases hkBall with ⟨hxk, hxk1⟩
  have hxkBound : x k ∈ Metric.ball xStar εBound :=
    Metric.ball_subset_ball (min_le_right _ _) hxk
  have hGk : ‖G (x k)‖ ≤ M := hM (x k) hxkBound
  have hstep_lt : ‖s k‖ < 2 * ε := by
    have hxk_norm : ‖x k - xStar‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxk
    have hxk1_norm : ‖x (k + 1) - xStar‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxk1
    calc
      ‖s k‖ = ‖x (k + 1) - x k‖ := by rw [h_s k]
      _ = ‖(x (k + 1) - xStar) - (x k - xStar)‖ := by abel_nf
      _ ≤ ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add hxk1_norm hxk_norm
      _ = 2 * ε := by ring
  have hFirst :
      ‖Matrix.toEuclideanLin (G (x k)) (((‖s k‖)⁻¹) • s k)‖ ≤ M := by
    let T : Point →L[ℝ] Point :=
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (G (x k)))
    calc
      ‖Matrix.toEuclideanLin (G (x k)) (((‖s k‖)⁻¹) • s k)‖
          = ‖T (((‖s k‖)⁻¹) • s k)‖ := by
              rfl
      _ ≤ ‖T‖ * ‖((‖s k‖)⁻¹ • s k)‖ := by
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T‖ * 1 := by
            gcongr
            exact norm_inv_smul_le_one (s k)
      _ = ‖T‖ := by ring
      _ = ‖G (x k)‖ := by
            simpa [T] using
              Matrix.l2_opNorm_toEuclideanCLM (G (x k))
      _ ≤ M := hGk
  have hSecond :
      ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ ≤ (γ : ℝ) * ε := by
    calc
      ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖
          = ‖s k‖⁻¹ * ‖y k - Matrix.toEuclideanLin (G (x k)) (s k)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      _ ≤ ‖s k‖⁻¹ * (((γ : ℝ) / 2) * ‖s k‖ ^ (2 : ℕ)) := by
            gcongr
      _ = ((γ : ℝ) / 2) * (‖s k‖⁻¹ * ‖s k‖ ^ (2 : ℕ)) := by ring
      _ = ((γ : ℝ) / 2) * ‖s k‖ := by rw [inv_norm_mul_sq]
      _ ≤ (γ : ℝ) * ε := by
            have hγ_nonneg : 0 ≤ (γ : ℝ) := by exact γ.2
            nlinarith [hstep_lt, norm_nonneg (s k)]
  -- Split the normalized secant into the linearized Hessian action plus the normalized remainder.
  calc
    ‖((‖s k‖)⁻¹) • y k‖
        = ‖Matrix.toEuclideanLin (G (x k)) (((‖s k‖)⁻¹) • s k) +
            ((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ := by
              have hy_split :
                  y k =
                    Matrix.toEuclideanLin (G (x k)) (s k) +
                      (y k - Matrix.toEuclideanLin (G (x k)) (s k)) := by
                abel
              rw [hy_split, smul_add]
              congr 1
              simp
    _ ≤ ‖Matrix.toEuclideanLin (G (x k)) (((‖s k‖)⁻¹) • s k)‖ +
          ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ := norm_add_le _ _
    _ ≤ M + (γ : ℝ) * ε := by
          linarith [hFirst, hSecond]
    _ = C := by
          rfl

/-- Helper for Chapter05 Theorem 5.1.3: the normalized secant defect against the frozen limit
Hessian `G xStar` becomes uniformly small on every fixed finite window. -/
theorem eventually_windowNormalizedSecantError_small
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (xStar : Point)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (m : ℕ) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ i : Fin m,
      ‖((‖s (k + i)‖)⁻¹) •
          (y (k + i) - Matrix.toEuclideanLin (G xStar) (s (k + i)))‖ ≤ δ := by
  intro δ hδ
  rcases eventually_secantRemainder_le_quadraticStepError
      f G x s y xStar h_hessian h_s h_y h_tendsto with
    ⟨εDeriv, hεDeriv, γ, hTailError⟩
  rcases h_hessian with ⟨εLip, hεLip, _hDeriv, L, hL_nonneg, hLipschitz⟩
  let ρ : ℝ :=
    min εDeriv <|
      min εLip (δ / (2 * ((γ : ℝ) + L + 1)))
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    refine lt_min hεDeriv <| lt_min hεLip ?_
    positivity
  have hρ_le_lip : ρ ≤ εLip := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_scale : ρ ≤ δ / (2 * ((γ : ℝ) + L + 1)) := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hTailBall := Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hρ_pos
  have hxStarLip : xStar ∈ Metric.ball xStar εLip := Metric.mem_ball_self hεLip
  have hSingle :
      ∀ᶠ k in atTop,
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k))‖ ≤ δ := by
    -- Split the frozen secant defect into the local Taylor remainder and the Hessian variation.
    filter_upwards [hTailBall, hTailError] with k hkBall hkErr
    rcases hkBall with ⟨hxkρ, hxk1ρ⟩
    have hxkLip : x k ∈ Metric.ball xStar εLip :=
      Metric.ball_subset_ball hρ_le_lip hxkρ
    have hxk_norm_lt : ‖x k - xStar‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxkρ
    have hstep_lt : ‖s k‖ < 2 * ρ := by
      have hxk_norm : ‖x k - xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxkρ
      have hxk1_norm : ‖x (k + 1) - xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxk1ρ
      calc
        ‖s k‖ = ‖x (k + 1) - x k‖ := by rw [h_s k]
        _ = ‖(x (k + 1) - xStar) - (x k - xStar)‖ := by abel_nf
        _ ≤ ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := norm_sub_le _ _
        _ < ρ + ρ := add_lt_add hxk1_norm hxk_norm
        _ = 2 * ρ := by ring
    have hRemainder :
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ ≤ δ / 2 := by
      calc
        ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖
            = ‖s k‖⁻¹ * ‖y k - Matrix.toEuclideanLin (G (x k)) (s k)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        _ ≤ ‖s k‖⁻¹ * (((γ : ℝ) / 2) * ‖s k‖ ^ (2 : ℕ)) := by
              gcongr
        _ = ((γ : ℝ) / 2) * (‖s k‖⁻¹ * ‖s k‖ ^ (2 : ℕ)) := by ring
        _ = ((γ : ℝ) / 2) * ‖s k‖ := by rw [inv_norm_mul_sq]
        _ ≤ ((γ : ℝ) / 2) * (2 * ρ) := by
              gcongr
        _ = (γ : ℝ) * ρ := by ring
        _ ≤ ((γ : ℝ) + L + 1) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
              have hγ_le : (γ : ℝ) ≤ (γ : ℝ) + L + 1 := by
                nlinarith [hL_nonneg]
              have hscale_nonneg : 0 ≤ δ / (2 * ((γ : ℝ) + L + 1)) := by
                positivity
              have hρ_bound :
                  (γ : ℝ) * ρ ≤ (γ : ℝ) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
                gcongr
              exact hρ_bound.trans <| by
                gcongr
        _ = δ / 2 := by
              field_simp
    have hLinearized :
        ‖((‖s k‖)⁻¹) •
            (Matrix.toEuclideanLin (G (x k)) (s k) -
              Matrix.toEuclideanLin (G xStar) (s k))‖ ≤ δ / 2 := by
      let T : Point →L[ℝ] Point :=
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (G (x k) - G xStar))
      have hGDiff : ‖G (x k) - G xStar‖ ≤ L * ‖x k - xStar‖ :=
        hLipschitz (x k) xStar hxkLip hxStarLip
      calc
        ‖((‖s k‖)⁻¹) •
            (Matrix.toEuclideanLin (G (x k)) (s k) -
              Matrix.toEuclideanLin (G xStar) (s k))‖
            = ‖T (((‖s k‖)⁻¹) • s k)‖ := by
                have hT_apply :
                    ((‖s k‖)⁻¹) •
                        (Matrix.toEuclideanLin (G (x k)) (s k) -
                          Matrix.toEuclideanLin (G xStar) (s k)) =
                      T (((‖s k‖)⁻¹) • s k) := by
                  ext i
                  simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
                rw [hT_apply]
        _ ≤ ‖T‖ * ‖((‖s k‖)⁻¹ • s k)‖ := by
              exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖T‖ * 1 := by
              gcongr
              exact norm_inv_smul_le_one (s k)
        _ = ‖T‖ := by ring
        _ = ‖G (x k) - G xStar‖ := by
              simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (G (x k) - G xStar)
        _ ≤ L * ‖x k - xStar‖ := hGDiff
        _ ≤ L * ρ := by
              gcongr
        _ ≤ ((γ : ℝ) + L + 1) * (δ / (2 * ((γ : ℝ) + L + 1))) := by
              have hL_le : L ≤ (γ : ℝ) + L + 1 := by
                have hγ_nonneg : 0 ≤ (γ : ℝ) := γ.2
                nlinarith
              have hscale_nonneg : 0 ≤ δ / (2 * ((γ : ℝ) + L + 1)) := by
                positivity
              have hρ_bound :
                  L * ρ ≤ L * (δ / (2 * ((γ : ℝ) + L + 1))) := by
                gcongr
              exact hρ_bound.trans <| by
                gcongr
        _ = δ / 2 := by
              field_simp
    have hsplit :
        ((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k)) =
          ((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k)) +
            ((‖s k‖)⁻¹) •
              (Matrix.toEuclideanLin (G (x k)) (s k) -
                Matrix.toEuclideanLin (G xStar) (s k)) := by
      -- Add and subtract the local linearized secant to separate the two error sources.
      ext i
      simp
      ring
    calc
      ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G xStar) (s k))‖
          = ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k)) +
              ((‖s k‖)⁻¹) •
                (Matrix.toEuclideanLin (G (x k)) (s k) -
                  Matrix.toEuclideanLin (G xStar) (s k))‖ := by
                rw [hsplit]
      _ ≤ ‖((‖s k‖)⁻¹) • (y k - Matrix.toEuclideanLin (G (x k)) (s k))‖ +
            ‖((‖s k‖)⁻¹) •
                (Matrix.toEuclideanLin (G (x k)) (s k) -
                  Matrix.toEuclideanLin (G xStar) (s k))‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := by
            gcongr
      _ = δ := by ring
  rcases Filter.mem_atTop_sets.mp hSingle with ⟨N, hN⟩
  refine Filter.mem_atTop_sets.mpr ?_
  refine ⟨N, ?_⟩
  intro k hk i
  -- A tail bound at every index also controls any fixed finite shift window.
  exact hN (k + i) (Nat.le_trans hk (Nat.le_add_right _ _))

/-- Helper for Chapter05 Theorem 5.1.3: `sr1WindowFold H0 u v m` is the endpoint obtained by
starting from `H0` and applying `m` successive raw SR1 updates with stage data `u 0, ..., u (m-1)`
and `v 0, ..., v (m-1)`. -/
def sr1WindowFold (H0 : MatrixN) (u v : ℕ → Point) : ℕ → MatrixN
  | 0 => H0
  | m + 1 => sr1Update (sr1WindowFold H0 u v m) (u m) (v m)

/-- Helper for Chapter05 Theorem 5.1.3: a pure SR1 window fold stays symmetric as long as its
seed matrix is symmetric. -/
theorem sr1WindowFold_isSymm
    {H0 : MatrixN} {u v : ℕ → Point}
    (hH0 : H0.IsSymm) :
    ∀ m : ℕ, (sr1WindowFold H0 u v m).IsSymm := by
  intro m
  induction m with
  | zero =>
      -- The empty window is exactly the symmetric seed matrix.
      simpa [sr1WindowFold] using hH0
  | succ m ih =>
      -- One more SR1 update preserves symmetry because the rank-one correction is self-adjoint.
      have hRankOneSymm :
          (Matrix.vecMulVec
            (sr1Residual (sr1WindowFold H0 u v m) (v m) (u m))
            (sr1Residual (sr1WindowFold H0 u v m) (v m) (u m))).IsSymm := by
        refine Matrix.IsSymm.ext ?_
        intro i j
        simp [Matrix.vecMulVec_apply, mul_comm]
      simpa [sr1WindowFold, sr1Update] using
        ih.add (hRankOneSymm.smul
          ((dotProduct (sr1Residual (sr1WindowFold H0 u v m) (v m) (u m)) (v m))⁻¹))

/-- Helper for Chapter05 Theorem 5.1.3: because the skipping hypothesis holds at every stage,
the actual inverse-Hessian iterate `H (k + m)` is the endpoint of the pure SR1 window fold
started from `H k` and fed the shifted window data. -/
theorem runWindowEndpoint_eq_sr1WindowFold
    {s y : ℕ → Point} {H : ℕ → MatrixN} {r : ℝ}
    (h_skip : ∀ k : ℕ, SR1SkippingRuleHolds (H k) (s k) (y k) r)
    (h_sr1 : IsSR1InverseSequenceWithSkippingRule H s y r)
    (k m : ℕ) :
    H (k + m) = sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) m := by
  induction m with
  | zero =>
      -- The empty window leaves the initial matrix unchanged.
      simp [sr1WindowFold]
  | succ m ih =>
      -- Peel off one SR1 stage, rewrite it using the recursion, and close with the induction
      -- hypothesis on the shortened tail window.
      calc
        H (k + (m + 1))
            = H ((k + m) + 1) := by simp [Nat.add_assoc]
        _ = sr1InverseUpdateWithSkippingRule (H (k + m)) (s (k + m)) (y (k + m)) r := by
              rw [h_sr1.step_eq (k + m)]
        _ = sr1Update (H (k + m)) (s (k + m)) (y (k + m)) := by
              rw [sr1InverseUpdateWithSkippingRule_eq_sr1Update _ _ _ _ (h_skip (k + m))]
        _ = sr1Update
              (sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) m)
              (s (k + m)) (y (k + m)) := by
              rw [ih]
        _ = sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) (m + 1) := by
              simp [sr1WindowFold]

/-- Helper for Chapter05 Theorem 5.1.3: normalizing each SR1 stage by the reciprocal step norm
does not change the finite SR1 window fold. -/
theorem sr1WindowFold_eq_normalizedWindowFold
    (f : Point → ℝ) (x : ℕ → Point) (s y : ℕ → Point)
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (H0 : MatrixN) (k m : ℕ) :
    sr1WindowFold H0 (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) m =
      sr1WindowFold H0
        (fun i ↦ (‖s (k + i)‖)⁻¹ • s (k + i))
        (fun i ↦ (‖s (k + i)‖)⁻¹ • y (k + i)) m := by
  induction m with
  | zero =>
      -- The empty window leaves the seed matrix unchanged in either spelling.
      simp [sr1WindowFold]
  | succ m ih =>
      -- Rewrite the prefix first, then compare the last raw SR1 stage with its normalized
      -- version.
      rw [sr1WindowFold, sr1WindowFold, ih]
      by_cases hs0 : s (k + m) = 0
      · have hy0 : y (k + m) = 0 :=
          secant_eq_zero_of_step_eq_zero f x s y h_s h_y hs0
        simp [hs0, hy0, sr1Update, sr1Residual]
      · have hscale : (‖s (k + m)‖)⁻¹ ≠ 0 := by
          exact inv_ne_zero (norm_ne_zero_iff.mpr hs0)
        -- The last SR1 update is invariant under the common nonzero normalization factor.
        simpa using
          (sr1Update_eq_of_commonScale
            (sr1WindowFold H0
              (fun i ↦ (‖s (k + i)‖)⁻¹ • s (k + i))
              (fun i ↦ (‖s (k + i)‖)⁻¹ • y (k + i)) m)
            (s (k + m))
            (y (k + m))
            hscale).symm

/-- Helper for Chapter05 Theorem 5.1.3: pairing a matrix action against a second vector
transfers the matrix to the transpose. -/
private theorem dotProduct_toEuclideanLin_eq_transpose
    (A : MatrixN) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both pairings to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter05 Theorem 5.1.3: symmetric matrix actions can be moved from one side of
the Euclidean pairing to the other without changing the value. -/
private theorem dotProduct_toEuclideanLin_of_isSymm
    {A : MatrixN} (hA : A.IsSymm) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A v) := by
  -- Rewrite the transpose action away once and keep the rest at the matrix-action layer.
  simpa [hA.eq] using dotProduct_toEuclideanLin_eq_transpose A u v

/-- Helper for Chapter05 Theorem 5.1.3: an SR1 correction acts trivially on any vector
orthogonal to the current residual. -/
private theorem sr1Update_apply_of_residual_orthogonal
    (H : MatrixN) (s y z : Point)
    (horth : dotProduct (sr1Residual H y s) z = 0) :
    Matrix.toEuclideanLin (sr1Update H s y) z = Matrix.toEuclideanLin H z := by
  let r := sr1Residual H y s
  -- Evaluate the SR1 rank-one correction on `z`; the orthogonality assumption kills it.
  calc
    Matrix.toEuclideanLin (sr1Update H s y) z
        = Matrix.toEuclideanLin H z +
            Matrix.toEuclideanLin ((dotProduct r y)⁻¹ • Matrix.vecMulVec r r) z := by
              simp [sr1Update, r]
    _ = Matrix.toEuclideanLin H z +
          (dotProduct r y)⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec r r) z := by
          simp
    _ = Matrix.toEuclideanLin H z +
          (dotProduct r y)⁻¹ • (dotProduct r z • r) := by
          congr 1
          ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
    _ = Matrix.toEuclideanLin H z := by
          simp [horth, r]

/-- Helper for Chapter05 Theorem 5.1.3: once a symmetric inverse approximation `H` is exact on
the frozen secant `A t`, the next frozen residual is orthogonal to that already-fixed secant. -/
theorem frozenSecantResidual_dotProduct_eq_zero
    {A H : MatrixN} {s t : Point}
    (hA : A.IsSymm) (hH : H.IsSymm)
    (hexact : Matrix.toEuclideanLin H (Matrix.toEuclideanLin A t) = t) :
    dotProduct (sr1Residual H (Matrix.toEuclideanLin A s) s)
      (Matrix.toEuclideanLin A t) = 0 := by
  -- Move the symmetric matrix actions across the pairing so the two terms cancel exactly.
  calc
    dotProduct (sr1Residual H (Matrix.toEuclideanLin A s) s) (Matrix.toEuclideanLin A t)
        = dotProduct s (Matrix.toEuclideanLin A t) -
            dotProduct (Matrix.toEuclideanLin H (Matrix.toEuclideanLin A s))
              (Matrix.toEuclideanLin A t) := by
              simp [sr1Residual, dotProduct_sub]
    _ = dotProduct s (Matrix.toEuclideanLin A t) -
          dotProduct (Matrix.toEuclideanLin A s)
            (Matrix.toEuclideanLin H (Matrix.toEuclideanLin A t)) := by
          rw [dotProduct_toEuclideanLin_of_isSymm hH]
    _ = dotProduct s (Matrix.toEuclideanLin A t) -
          dotProduct (Matrix.toEuclideanLin A s) t := by
          rw [hexact]
    _ = dotProduct s (Matrix.toEuclideanLin A t) -
          dotProduct s (Matrix.toEuclideanLin A t) := by
          rw [dotProduct_toEuclideanLin_of_isSymm hA]
    _ = 0 := by ring

/-- Helper for Chapter05 Theorem 5.1.3: a frozen SR1 window with exact secants preserves all
previously established selected secant equations along the prefix. -/
theorem exactFrozenWindowFold_exact_prefix
    {H0 A : MatrixN} {u : ℕ → Point} {m : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hdenom :
      ∀ j : ℕ, j < m →
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j))
            (u j))
          (Matrix.toEuclideanLin A (u j)) ≠ 0) :
    ∀ t : ℕ, t ≤ m → ∀ i : ℕ, i < t →
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
        (Matrix.toEuclideanLin A (u i)) = u i := by
  intro t ht
  induction t with
  | zero =>
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | succ t ih =>
      intro i hi
      by_cases hlast : i = t
      · subst i
        -- The current SR1 stage enforces the fresh exact secant equation at the selected step.
        rw [sr1WindowFold]
        exact
          sr1Update_toEuclideanLin_apply
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (u t)
            (Matrix.toEuclideanLin A (u t))
            (hdenom t (lt_of_lt_of_le (Nat.lt_succ_self t) ht))
      · have hit : i < t := lt_of_le_of_ne (Nat.le_of_lt_succ hi) hlast
        have hprefix :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (u i)) = u i :=
          ih (Nat.le_of_succ_le ht) i hit
        have hFoldSymm :
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t).IsSymm := by
          -- Each frozen prefix stays symmetric because the SR1 seed matrix is symmetric.
          exact sr1WindowFold_isSymm hH0 t
        have horth :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (u i)) = 0 :=
          frozenSecantResidual_dotProduct_eq_zero hA hFoldSymm hprefix
        -- Residual orthogonality shows the new rank-one correction leaves earlier exact
        -- secants untouched.
        calc
          Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
              (Matrix.toEuclideanLin A (u i))
              =
                Matrix.toEuclideanLin
                  (sr1Update
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (u t)
                    (Matrix.toEuclideanLin A (u t)))
                  (Matrix.toEuclideanLin A (u i)) := by
                    simp [sr1WindowFold]
          _ =
              Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u i)) := by
                  rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
          _ = u i := hprefix

/-- Helper for Chapter05 Theorem 5.1.3: if a linear map agrees with the identity on a
generating family, then it is exact on the span of that family. -/
theorem linearMap_eqOn_span_of_eqOn_range
    {ι : Type*} (T : Point →ₗ[ℝ] Point) (u : ι → Point)
    (hT : ∀ i, T (u i) = u i) {z : Point}
    (hz : z ∈ Submodule.span ℝ (Set.range u)) :
    T z = z := by
  -- Extend exactness from the generators to the whole span by linearity.
  induction hz using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact hT i
  | zero =>
      simp
  | add x y _ _ hx hy =>
      simp [map_add, hx, hy]
  | smul a x _ hx =>
      simp [map_smul, hx]

/-- Helper for Chapter05 Theorem 5.1.3: once a frozen SR1 prefix is exact on a generating
family of earlier steps, any new frozen secant whose step lies in their span produces no SR1
correction. -/
theorem exactFrozenWindowFold_step_eq_self_of_mem_span
    {H0 A : MatrixN} {u : ℕ → Point} {t : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hdenom :
      ∀ j : ℕ, j < t →
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j))
            (u j))
          (Matrix.toEuclideanLin A (u j)) ≠ 0)
    (hspan :
      u t ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1) =
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t := by
  have hExactPrefix :
      ∀ i : Fin t,
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (u i)) = u i := by
    intro i
    exact exactFrozenWindowFold_exact_prefix hA hH0 hdenom t le_rfl i i.2
  have hsec :
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
        (Matrix.toEuclideanLin A (u t)) = u t := by
    -- Extend the prefix exactness from the selected generators to the skipped step by span.
    let T : Point →ₗ[ℝ] Point :=
      (Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)).comp
        (Matrix.toEuclideanLin A)
    have hT :
        ∀ i : Fin t, T (u i) = u i := by
      intro i
      simpa [T] using hExactPrefix i
    simpa [T] using linearMap_eqOn_span_of_eqOn_range T (fun i : Fin t ↦ u i) hT hspan
  -- Route correction: skipped frozen stages should now be rewritten as literal no-ops instead of
  -- being compared to a second selected-only recursion.
  calc
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1)
        =
          sr1Update
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (u t)
            (Matrix.toEuclideanLin A (u t)) := by
              simp [sr1WindowFold]
    _ = sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t := by
          rw [sr1Update_eq_self_of_exactSecant _ _ _ hsec]

/-- Helper for Chapter05 Theorem 5.1.3: if every active frozen SR1 stage has nonzero
denominator, then the frozen prefix endpoint is exact on the span of the first `t` steps. -/
theorem exactFrozenWindowFold_exactOn_span
    {H0 A : MatrixN} {u : ℕ → Point} {t : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hdenom :
      ∀ j : ℕ, j < t →
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j))
            (u j))
          (Matrix.toEuclideanLin A (u j)) ≠ 0)
    {z : Point}
    (hz : z ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)) :
    Matrix.toEuclideanLin
      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
      (Matrix.toEuclideanLin A z) = z := by
  let T : Point →ₗ[ℝ] Point :=
    (Matrix.toEuclideanLin
      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)).comp
      (Matrix.toEuclideanLin A)
  have hT :
      ∀ i : Fin t, T (u i) = u i := by
    intro i
    -- First record exactness on each prefix generator.
    simpa [T] using exactFrozenWindowFold_exact_prefix hA hH0 hdenom t le_rfl i i.2
  -- Extend the generator exactness to the whole prefix span by linearity.
  simpa [T] using linearMap_eqOn_span_of_eqOn_range T (fun i : Fin t ↦ u i) hT hz

/-- Helper for Chapter05 Theorem 5.1.3: on an ordered frozen SR1 window, each stage is either a
literal no-op because the current step already lies in the earlier prefix span, or it is a true
SR1 jump with nonzero denominator. Under that stage split, the frozen prefix endpoint is exact on
the whole prefix span. -/
theorem orderedFrozenWindow_exactOnPrefixSpan_of_stageSplit
    {H0 A : MatrixN} {u : ℕ → Point} {t : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hstage :
      ∀ j : ℕ, j < t →
        u j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ u i) ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    {z : Point}
    (hz : z ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)) :
    Matrix.toEuclideanLin
      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
      (Matrix.toEuclideanLin A z) = z := by
  induction t generalizing z with
  | zero =>
      -- The empty ordered window spans only `0`, so the claim is immediate.
      have hz0 : z = 0 := by
        simpa using hz
      subst hz0
      simp [sr1WindowFold]
  | succ t ih =>
      by_cases hspan :
          u t ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)
      · have hsec :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (u t)) = u t :=
            ih
              (fun j hj ↦ hstage j (Nat.lt_trans hj (Nat.lt_succ_self t)))
              hspan
        have hstep :
            sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1) =
              sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t := by
          -- Route correction: an in-span frozen stage is now rewritten immediately as a no-op.
          calc
            sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1)
                =
                  sr1Update
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (u t)
                    (Matrix.toEuclideanLin A (u t)) := by
                      simp [sr1WindowFold]
            _ = sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t := by
                  rw [sr1Update_eq_self_of_exactSecant _ _ _ hsec]
        let T : Point →ₗ[ℝ] Point :=
          (Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))).comp
            (Matrix.toEuclideanLin A)
        have hT :
            ∀ i : Fin (t + 1), T (u i) = u i := by
          intro i
          by_cases hi : (i : ℕ) = t
          · have hui : u i = u t := by
              simpa [hi]
            rw [hui]
            simpa [T, hstep] using hsec
          · have hit : (i : ℕ) < t := by
              exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
            have hprefix :
                u i ∈ Submodule.span ℝ (Set.range fun j : Fin t ↦ u j) := by
              exact Submodule.subset_span ⟨⟨i, hit⟩, rfl⟩
            -- Earlier generators stay exact because the skipped frozen stage is literally the
            -- same matrix.
            simpa [T, hstep] using
              ih
                (fun j hj ↦ hstage j (Nat.lt_trans hj (Nat.lt_succ_self t)))
                hprefix
        -- Once every generator in the enlarged ordered prefix is fixed, linearity extends the
        -- exactness to the whole span.
        simpa [T] using
          linearMap_eqOn_span_of_eqOn_range T (fun i : Fin (t + 1) ↦ u i) hT hz
      · have hdenom :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (u t)) ≠ 0 :=
          (hstage t (Nat.lt_succ_self t)).resolve_left hspan
        have hFoldSymm :
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t).IsSymm := by
          -- Every frozen prefix stays symmetric because it is built from symmetric SR1 updates.
          exact sr1WindowFold_isSymm hH0 t
        let T : Point →ₗ[ℝ] Point :=
          (Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))).comp
            (Matrix.toEuclideanLin A)
        have hT :
            ∀ i : Fin (t + 1), T (u i) = u i := by
          intro i
          by_cases hi : (i : ℕ) = t
          · have hui : u i = u t := by
              simpa [hi]
            -- The jump branch adds the fresh exact secant equation at the new generator.
            rw [hui]
            simpa [T, sr1WindowFold] using
              sr1Update_toEuclideanLin_apply
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (u t)
                (Matrix.toEuclideanLin A (u t))
                hdenom
          · have hit : (i : ℕ) < t := by
              exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
            have hprefix :
                Matrix.toEuclideanLin
                  (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                  (Matrix.toEuclideanLin A (u i)) = u i := by
              have hu :
                  u i ∈ Submodule.span ℝ (Set.range fun j : Fin t ↦ u j) := by
                exact Submodule.subset_span ⟨⟨i, hit⟩, rfl⟩
              exact
                ih
                  (fun j hj ↦ hstage j (Nat.lt_trans hj (Nat.lt_succ_self t)))
                  hu
            have horth :
                dotProduct
                  (sr1Residual
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (Matrix.toEuclideanLin A (u t))
                    (u t))
                  (Matrix.toEuclideanLin A (u i)) = 0 :=
              frozenSecantResidual_dotProduct_eq_zero hA hFoldSymm hprefix
            -- The new rank-one correction is orthogonal to every already-fixed generator, so it
            -- preserves the previous exact secant equations.
            calc
              T (u i)
                  =
                    Matrix.toEuclideanLin
                      (sr1Update
                        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                        (u t)
                        (Matrix.toEuclideanLin A (u t)))
                      (Matrix.toEuclideanLin A (u i)) := by
                        simp [T, sr1WindowFold]
              _ =
                  Matrix.toEuclideanLin
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (Matrix.toEuclideanLin A (u i)) := by
                      rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
              _ = u i := hprefix
        -- The jump stage fixes both the old prefix and the new generator, so it is exact on the
        -- whole enlarged prefix span.
        simpa [T] using
          linearMap_eqOn_span_of_eqOn_range T (fun i : Fin (t + 1) ↦ u i) hT hz

/-- Helper for Chapter05 Theorem 5.1.3: under the ordered frozen stage split, if the current
step `u t` already lies in the earlier prefix span, then the current frozen prefix is exact on
the frozen secant `A (u t)`. This is the prefix-span entry point needed when a fresh selected
vector falls into the zero-frozen-denominator branch. -/
lemma frozenCurrentExact_of_memPrefixSpan
    {H0 A : MatrixN} {u : ℕ → Point} {t : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hstage :
      ∀ j : ℕ, j < t →
        u j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ u i) ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    (hmem : u t ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)) :
    Matrix.toEuclideanLin
      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
      (Matrix.toEuclideanLin A (u t)) = u t := by
  -- The ordered frozen prefix is already exact on the whole earlier prefix span, so specialize
  -- that span-level exactness to the current stage vector `u t`.
  exact orderedFrozenWindow_exactOnPrefixSpan_of_stageSplit hA hH0 hstage hmem

/-- Helper for Chapter05 Theorem 5.1.3: once a frozen SR1 endpoint is exact on a spanning
ordered window, that endpoint matrix is the inverse of the frozen Hessian. -/
theorem frozenWindowFold_eq_limitInverse_of_spanTop
    {H0 A : MatrixN} {u : ℕ → Point} {m : ℕ}
    (hA_unit : IsUnit A)
    (hExact :
      ∀ z ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ u i),
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m)
          (Matrix.toEuclideanLin A z) = z)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  have hmul :
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m * A = 1 := by
    -- Compare the product with `A` to the identity through their Euclidean linear actions on
    -- arbitrary vectors.
    apply Matrix.toEuclideanLin.injective
    ext z i
    have hz : z ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ u j) := by
      simpa [hspan]
    exact congrArg (fun w : Point ↦ w i) <| by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hExact z hz
  letI := hA_unit.invertible
  -- Cancel the frozen Hessian exactly once at the matrix level.
  calc
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m
        = sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m * 1 := by simp
    _ =
        sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m * (A * A⁻¹) := by
          rw [Matrix.mul_inv_of_invertible]
    _ =
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m * A) * A⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = 1 * A⁻¹ := by rw [hmul]
    _ = A⁻¹ := by simp

/-- Helper for Chapter05 Theorem 5.1.3: once the ordered frozen window satisfies the stage-split
exactness hypothesis on every prefix and the full ordered window spans `Point`, its endpoint is
the inverse of the frozen Hessian matrix. -/
theorem orderedFrozenWindow_eq_limitInverse_of_stageSplit
    {H0 A : MatrixN} {u : ℕ → Point} {m : ℕ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hstage :
      ∀ j : ℕ, j < m →
        u j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ u i) ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  -- Route correction: the frozen ordered-window endpoint is now recovered from prefix-span
  -- exactness directly, without returning to a selector-based recursion.
  refine frozenWindowFold_eq_limitInverse_of_spanTop hA_unit ?_ hspan
  intro z hz
  exact orderedFrozenWindow_exactOnPrefixSpan_of_stageSplit hA hH0 hstage hz

/-- Helper for Chapter05 Theorem 5.1.3: if each frozen SR1 stage is either already exact on its
current secant or has nonzero denominator, then the ordered frozen prefix is exact on the whole
prefix span. This isolates the exact-secant no-op branch from the span-membership branch used
earlier. -/
theorem orderedFrozenWindow_exactOnPrefixSpan_of_exactSecantOrNonzero
    {H0 A : MatrixN} {u : ℕ → Point} {t : ℕ}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hstage :
      ∀ j : ℕ, j < t →
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j)) = u j ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    {z : Point}
    (hz : z ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i)) :
    Matrix.toEuclideanLin
      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
      (Matrix.toEuclideanLin A z) = z := by
  induction t generalizing z with
  | zero =>
      -- The empty ordered window spans only `0`, so the claim is immediate.
      have hz0 : z = 0 := by
        simpa using hz
      subst hz0
      simp [sr1WindowFold]
  | succ t ih =>
      let prefixMatrix :=
        sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t
      let T : Point →ₗ[ℝ] Point :=
        (Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))).comp
          (Matrix.toEuclideanLin A)
      have hstagePrefix :
          ∀ j : ℕ, j < t →
            Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
                (Matrix.toEuclideanLin A (u j)) = u j ∨
              dotProduct
                (sr1Residual
                  (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
                  (Matrix.toEuclideanLin A (u j))
                  (u j))
                (Matrix.toEuclideanLin A (u j)) ≠ 0 := by
        intro j hj
        exact hstage j (Nat.lt_trans hj (Nat.lt_succ_self t))
      by_cases hsec :
          Matrix.toEuclideanLin prefixMatrix (Matrix.toEuclideanLin A (u t)) = u t
      · have hstep :
            sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1) =
              prefixMatrix := by
          -- Route correction: an already exact frozen secant makes the SR1 stage a literal no-op.
          calc
            sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1)
                = sr1Update prefixMatrix (u t) (Matrix.toEuclideanLin A (u t)) := by
                    simp [sr1WindowFold, prefixMatrix]
            _ = prefixMatrix := by
                  rw [sr1Update_eq_self_of_exactSecant _ _ _ hsec]
        have hT :
            ∀ i : Fin (t + 1), T (u i) = u i := by
          intro i
          by_cases hi : (i : ℕ) = t
          · have hui : u i = u t := by
              simpa [hi]
            -- The fresh generator is already exact, so the added SR1 stage does nothing.
            rw [hui]
            simpa [T, hstep, prefixMatrix] using hsec
          · have hit : (i : ℕ) < t := by
              exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
            have hu :
                u i ∈ Submodule.span ℝ (Set.range fun j : Fin t ↦ u j) := by
              exact Submodule.subset_span ⟨⟨i, hit⟩, rfl⟩
            -- Earlier generators remain exact because the exact branch keeps the prefix matrix.
            simpa [T, hstep, prefixMatrix] using ih hstagePrefix hu
        -- Once every generator in the enlarged ordered prefix is fixed, linearity extends the
        -- exactness to the whole span.
        simpa [T] using
          linearMap_eqOn_span_of_eqOn_range T (fun i : Fin (t + 1) ↦ u i) hT hz
      · have hdenom :
            dotProduct
              (sr1Residual prefixMatrix (Matrix.toEuclideanLin A (u t)) (u t))
              (Matrix.toEuclideanLin A (u t)) ≠ 0 := by
          exact (hstage t (Nat.lt_succ_self t)).resolve_left hsec
        have hFoldSymm : prefixMatrix.IsSymm := by
          -- Every frozen prefix stays symmetric because it is built from symmetric SR1 updates.
          exact sr1WindowFold_isSymm hH0 t
        have hT :
            ∀ i : Fin (t + 1), T (u i) = u i := by
          intro i
          by_cases hi : (i : ℕ) = t
          · have hui : u i = u t := by
              simpa [hi]
            -- The jump branch adds the fresh exact secant equation at the new generator.
            rw [hui]
            simpa [T, sr1WindowFold, prefixMatrix] using
              sr1Update_toEuclideanLin_apply
                prefixMatrix
                (u t)
                (Matrix.toEuclideanLin A (u t))
                hdenom
          · have hit : (i : ℕ) < t := by
              exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
            have hprefix :
                Matrix.toEuclideanLin prefixMatrix (Matrix.toEuclideanLin A (u i)) = u i := by
              have hu :
                  u i ∈ Submodule.span ℝ (Set.range fun j : Fin t ↦ u j) := by
                exact Submodule.subset_span ⟨⟨i, hit⟩, rfl⟩
              exact ih hstagePrefix hu
            have horth :
                dotProduct
                  (sr1Residual prefixMatrix (Matrix.toEuclideanLin A (u t)) (u t))
                  (Matrix.toEuclideanLin A (u i)) = 0 :=
              frozenSecantResidual_dotProduct_eq_zero hA hFoldSymm hprefix
            -- The new rank-one correction is orthogonal to every already-fixed generator, so it
            -- preserves the previous exact secant equations.
            calc
              T (u i)
                  =
                    Matrix.toEuclideanLin
                      (sr1Update prefixMatrix (u t) (Matrix.toEuclideanLin A (u t)))
                      (Matrix.toEuclideanLin A (u i)) := by
                        simp [T, sr1WindowFold, prefixMatrix]
              _ = Matrix.toEuclideanLin prefixMatrix (Matrix.toEuclideanLin A (u i)) := by
                    rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
              _ = u i := hprefix
        -- The jump stage fixes both the old prefix and the new generator, so it is exact on the
        -- whole enlarged prefix span.
        simpa [T] using
          linearMap_eqOn_span_of_eqOn_range T (fun i : Fin (t + 1) ↦ u i) hT hz

/-- Helper for Chapter05 Theorem 5.1.3: if each frozen SR1 stage is already exact on its current
secant or has nonzero denominator, and the ordered window spans `Point`, then the frozen endpoint
is the inverse of the frozen Hessian matrix. -/
theorem orderedFrozenWindow_eq_limitInverse_of_exactSecantOrNonzero
    {H0 A : MatrixN} {u : ℕ → Point} {m : ℕ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hstage :
      ∀ j : ℕ, j < m →
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j)) = u j ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  -- Route correction: the exact-secant/no-denominator stage split is now packaged separately
  -- from the older span-membership/no-denominator theorem.
  refine frozenWindowFold_eq_limitInverse_of_spanTop hA_unit ?_ hspan
  intro z hz
  exact orderedFrozenWindow_exactOnPrefixSpan_of_exactSecantOrNonzero hA hH0 hstage hz

/-- Helper for Chapter05 Theorem 5.1.3: on exact frozen secant data, if the SR1 skipping rule
holds and the denominator vanishes, then the current inverse approximation is already exact on
that secant. This is the exact-data branch needed before any perturbation argument. -/
theorem exactSecant_of_exactSkipRule_zeroDenominator
    {A H : MatrixN} {u : Point} {r : ℝ}
    (hA_unit : IsUnit A) (hr : 0 < r)
    (hskip : SR1SkippingRuleHolds H u (Matrix.toEuclideanLin A u) r)
    (hdenom :
      dotProduct (sr1Residual H (Matrix.toEuclideanLin A u) u) (Matrix.toEuclideanLin A u) = 0) :
    Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u) = u := by
  let y : Point := Matrix.toEuclideanLin A u
  let residual : Point := sr1Residual H y u
  have hleft_nonneg : 0 ≤ r * ‖y‖ * ‖residual‖ := by
    positivity
  have hleft_zero : r * ‖y‖ * ‖residual‖ = 0 := by
    have hskip' : r * ‖y‖ * ‖residual‖ ≤ |dotProduct residual y| := by
      simpa [SR1SkippingRuleHolds, y, residual] using hskip
    have habs_zero : |dotProduct residual y| = 0 := by
      simpa [y, residual] using congrArg abs hdenom
    have hle : r * ‖y‖ * ‖residual‖ ≤ 0 := by
      exact hskip'.trans_eq habs_zero
    exact le_antisymm hle hleft_nonneg
  have hmul_zero : ‖y‖ * ‖residual‖ = 0 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hzero' : r * (‖y‖ * ‖residual‖) = 0 := by
      simpa [mul_assoc] using hleft_zero
    exact (mul_eq_zero.mp hzero').resolve_left hr_ne
  rcases mul_eq_zero.mp hmul_zero with hy_zero | hres_zero
  · letI := hA_unit.invertible
    have hy : y = 0 := norm_eq_zero.mp hy_zero
    have hu : u = 0 := by
      -- Cancel the invertible matrix `A` once to recover the zero step itself.
      have happly : Matrix.toEuclideanLin (A⁻¹) y = 0 := by
        simpa [hy]
      simpa [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.inv_mul_of_invertible] using happly
    simpa [y, hu]
  · have hresidual : residual = 0 := norm_eq_zero.mp hres_zero
    have hu :
        u = Matrix.toEuclideanLin H y := by
      exact sub_eq_zero.mp <| by simpa [residual, y, sr1Residual] using hresidual
    simpa [y] using hu.symm

/-- Helper for Chapter05 Theorem 5.1.3: on actual SR1 data, the skip rule plus a vanishing
denominator forces the current secant equation as soon as the secant vector is nonzero. This is
the exactness reset needed at a selected actual stage even when the raw SR1 denominator vanishes.
-/
theorem exactSecant_of_skipRule_zeroDenominator_of_secant_ne_zero
    {H : MatrixN} {s y : Point} {r : ℝ}
    (hr : 0 < r)
    (hskip : SR1SkippingRuleHolds H s y r)
    (hy : y ≠ 0)
    (hdenom : dotProduct (sr1Residual H y s) y = 0) :
    Matrix.toEuclideanLin H y = s := by
  let residual : Point := sr1Residual H y s
  have hskip' : r * ‖y‖ * ‖residual‖ ≤ |dotProduct residual y| := by
    simpa [SR1SkippingRuleHolds, residual] using hskip
  have hleft_nonneg : 0 ≤ r * ‖y‖ * ‖residual‖ := by
    positivity
  have hleft_zero : r * ‖y‖ * ‖residual‖ = 0 := by
    have habs_zero : |dotProduct residual y| = 0 := by
      simpa [residual] using congrArg abs hdenom
    have hle : r * ‖y‖ * ‖residual‖ ≤ 0 := hskip'.trans_eq habs_zero
    exact le_antisymm hle hleft_nonneg
  have hmul_zero : ‖y‖ * ‖residual‖ = 0 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hzero' : r * (‖y‖ * ‖residual‖) = 0 := by
      simpa [mul_assoc] using hleft_zero
    exact (mul_eq_zero.mp hzero').resolve_left hr_ne
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hresidual : residual = 0 := by
    exact norm_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hy_norm)
  have hs : s = Matrix.toEuclideanLin H y := by
    exact sub_eq_zero.mp <| by simpa [residual, sr1Residual] using hresidual
  simpa using hs.symm

/-- Helper for Chapter05 Theorem 5.1.3: on an exact frozen SR1 window, the stagewise skipping
rule is already enough to identify the endpoint with `A⁻¹`. This closes the exact-data half of
the finite-window argument before the remaining perturbation estimates. -/
theorem exactFrozenWindow_eq_limitInverse_of_skipRule
    {H0 A : MatrixN} {u : ℕ → Point} {m : ℕ} {r : ℝ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm) (hr : 0 < r)
    (hskip :
      ∀ j : ℕ, j < m →
        SR1SkippingRuleHolds
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
          (u j)
          (Matrix.toEuclideanLin A (u j))
          r)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  have hstage :
      ∀ j : ℕ, j < m →
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j)) = u j ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0 := by
    intro j hj
    by_cases hdenom :
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j))
            (u j))
          (Matrix.toEuclideanLin A (u j)) = 0
    · -- A zero denominator on exact frozen data forces the current prefix to be exact already.
      left
      exact
        exactSecant_of_exactSkipRule_zeroDenominator
          hA_unit
          hr
          (hskip j hj)
          hdenom
    · right
      exact hdenom
  -- The exact-data window is now a direct application of the exact-secant/nonzero endpoint API.
  exact
    orderedFrozenWindow_eq_limitInverse_of_exactSecantOrNonzero
      hA_unit
      hA
      hH0
      hstage
      hspan

/-- Helper for Chapter05 Theorem 5.1.3: an invertible frozen Hessian action controls the norm of
the original vector through the operator norm of `A⁻¹`. This is the lower-bound bridge used when
small secant perturbations must preserve the frozen skip inequality on nonzero normalized steps. -/
lemma norm_le_opNormInv_mul_toEuclideanLin
    {A : MatrixN} (hA_unit : IsUnit A) (z : Point) :
    ‖z‖ ≤ ‖A⁻¹‖ * ‖Matrix.toEuclideanLin A z‖ := by
  letI := hA_unit.invertible
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (A⁻¹))
  have hcancel : T (Matrix.toEuclideanLin A z) = z := by
    -- Apply the inverse frozen Hessian once to recover the original vector exactly.
    simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible]
  calc
    ‖z‖ = ‖T (Matrix.toEuclideanLin A z)‖ := by rw [hcancel]
    _ ≤ ‖T‖ * ‖Matrix.toEuclideanLin A z‖ := by
          exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖A⁻¹‖ * ‖Matrix.toEuclideanLin A z‖ := by
          rw [show ‖T‖ = ‖A⁻¹‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (A⁻¹)]

/-- Helper for Chapter05 Theorem 5.1.3: for an invertible frozen Hessian action, sufficiently
small defects `v - A u` cannot create a tiny nonzero secant on a stage where the normalized step
is either zero or has unit norm. This is the denominator lower-bound bridge for the actual SR1
window. -/
lemma nonzeroStageNormLowerBound_of_smallDefect
    {A : MatrixN} (hA_unit : IsUnit A) :
    ∃ c > 0, ∃ δ > 0, ∀ {u v : Point},
      (u = 0 ∨ ‖u‖ = 1) →
      (u = 0 → v = 0) →
      ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
      v = 0 ∨ c ≤ ‖v‖ := by
  let M : ℝ := max ‖A⁻¹‖ 1
  let c : ℝ := (2 * M)⁻¹
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc_pos, c, hc_pos, ?_⟩
  intro u v hu hZeroStage hDefect
  rcases hu with hu0 | hu1
  · -- The zero-stage compatibility collapses this branch to the trivial `v = 0` case.
    left
    exact hZeroStage hu0
  · right
    have hFrozenLower :
        1 ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
      -- First control the frozen image from below using the inverse operator norm.
      calc
        1 = ‖u‖ := hu1.symm
        _ ≤ ‖A⁻¹‖ * ‖Matrix.toEuclideanLin A u‖ :=
          norm_le_opNormInv_mul_toEuclideanLin hA_unit u
        _ ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
            dsimp [M]
            gcongr
            exact le_max_left _ _
    have hFrozenLower' :
        2 * c ≤ ‖Matrix.toEuclideanLin A u‖ := by
      have hmul :
          M * (2 * c) ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
        calc
          M * (2 * c) = 1 := by
              dsimp [M, c]
              field_simp [show max ‖A⁻¹‖ 1 ≠ 0 by positivity]
          _ ≤ M * ‖Matrix.toEuclideanLin A u‖ := hFrozenLower
      exact le_of_mul_le_mul_left hmul hM_pos
    have hFrozenLe :
        ‖Matrix.toEuclideanLin A u‖ ≤ ‖v‖ + ‖v - Matrix.toEuclideanLin A u‖ := by
      -- Compare the frozen image with the actual secant by one triangle inequality.
      calc
        ‖Matrix.toEuclideanLin A u‖ = ‖v + (Matrix.toEuclideanLin A u - v)‖ := by
            abel_nf
        _ ≤ ‖v‖ + ‖Matrix.toEuclideanLin A u - v‖ := norm_add_le _ _
        _ = ‖v‖ + ‖v - Matrix.toEuclideanLin A u‖ := by
            rw [norm_sub_rev]
    have hDefect' : ‖v - Matrix.toEuclideanLin A u‖ ≤ c := by
      simpa using hDefect
    nlinarith

/-- Helper for Chapter05 Theorem 5.1.3: if a normalized stage is either zero or unit norm, then
small defect against the frozen secant forces a clean dichotomy. Either the stage is literally
zero on both the actual and frozen sides, or both secants stay uniformly away from zero. -/
lemma stageSecant_zero_or_nonzero_lowerBound_of_smallDefect
    {A : MatrixN} (hA_unit : IsUnit A) :
    ∃ c > 0, ∃ δ > 0, ∀ {u v : Point},
      (u = 0 ∨ ‖u‖ = 1) →
      (u = 0 → v = 0) →
      ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
      (u = 0 ∧ v = 0 ∧ Matrix.toEuclideanLin A u = 0) ∨
        (c ≤ ‖v‖ ∧ c ≤ ‖Matrix.toEuclideanLin A u‖) := by
  rcases nonzeroStageNormLowerBound_of_smallDefect hA_unit with
    ⟨cActual, hcActual_pos, δActual, hδActual_pos, hActual⟩
  let M : ℝ := max ‖A⁻¹‖ 1
  let cFrozen : ℝ := (2 * M)⁻¹
  let c : ℝ := min cActual cFrozen
  let δ : ℝ := min δActual cFrozen
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcFrozen_pos : 0 < cFrozen := by
    dsimp [cFrozen]
    positivity
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min hcActual_pos hcFrozen_pos
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδActual_pos hcFrozen_pos
  refine ⟨c, hc_pos, δ, hδ_pos, ?_⟩
  intro u v hu hZeroStage hDefect
  rcases hu with hu0 | hu1
  · -- The zero branch collapses both secants to zero immediately.
    left
    refine ⟨hu0, hZeroStage hu0, ?_⟩
    simp [hu0]
  · have hDefectActual : ‖v - Matrix.toEuclideanLin A u‖ ≤ δActual := by
      exact le_trans hDefect (min_le_left _ _)
    have hDefectFrozen : ‖v - Matrix.toEuclideanLin A u‖ ≤ cFrozen := by
      exact le_trans hDefect (min_le_right _ _)
    have hFrozenNorm :
        1 ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
      -- Route correction: lower-bound the frozen secant first, then compare the actual secant
      -- to it through the defect estimate instead of estimating denominators directly.
      calc
        1 = ‖u‖ := hu1.symm
        _ ≤ ‖A⁻¹‖ * ‖Matrix.toEuclideanLin A u‖ :=
          norm_le_opNormInv_mul_toEuclideanLin hA_unit u
        _ ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
            dsimp [M]
            gcongr
            exact le_max_left _ _
    have hFrozenLower :
        2 * cFrozen ≤ ‖Matrix.toEuclideanLin A u‖ := by
      have hmul :
          M * (2 * cFrozen) ≤ M * ‖Matrix.toEuclideanLin A u‖ := by
        calc
          M * (2 * cFrozen) = 1 := by
              dsimp [M, cFrozen]
              field_simp [show max ‖A⁻¹‖ 1 ≠ 0 by positivity]
          _ ≤ M * ‖Matrix.toEuclideanLin A u‖ := hFrozenNorm
      exact le_of_mul_le_mul_left hmul hM_pos
    have hFrozenLower' :
        cFrozen ≤ ‖Matrix.toEuclideanLin A u‖ := by
      nlinarith [hcFrozen_pos, hFrozenLower]
    have hActualLower : cActual ≤ ‖v‖ := by
      rcases hActual (Or.inr hu1) hZeroStage hDefectActual with hv0 | hvLower
      · have hvf_le : ‖Matrix.toEuclideanLin A u‖ ≤ cFrozen := by
          simpa [hv0, norm_neg] using hDefectFrozen
        nlinarith [hcFrozen_pos, hFrozenLower, hvf_le]
      · exact hvLower
    -- Both the actual and frozen secants now share the same positive lower bound `c`.
    right
    refine ⟨?_, ?_⟩
    · exact le_trans (min_le_left _ _) hActualLower
    · exact le_trans (min_le_right _ _) hFrozenLower'

/-- Helper for Chapter05 Theorem 5.1.3: at a normalized stage with sufficiently small secant
defect, a vanishing actual SR1 denominator already forces the exact secant equation on the actual
data. This packages the lower-bound theorem with the skip-rule zero-denominator reset. -/
lemma actualStage_exactSecant_of_smallDefect_of_zeroDenominator
    {A : MatrixN} (hA_unit : IsUnit A) :
    ∃ δ > 0, ∀ {H : MatrixN} {u v : Point} {r : ℝ},
      0 < r →
      (u = 0 ∨ ‖u‖ = 1) →
      (u = 0 → v = 0) →
      ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
      SR1SkippingRuleHolds H u v r →
      dotProduct (sr1Residual H v u) v = 0 →
      Matrix.toEuclideanLin H v = u := by
  rcases stageSecant_zero_or_nonzero_lowerBound_of_smallDefect hA_unit with
    ⟨c, hc_pos, δ, hδ_pos, hstage⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro H u v r hr hu hZeroStage hDefect hskip hdenom
  rcases hstage hu hZeroStage hDefect with
    ⟨hu0, hv0, _hAu0⟩ | ⟨hvLower, _hFrozenLower⟩
  · -- In the zero-stage branch both sides are literally zero, so the secant equation is trivial.
    simp [hu0, hv0]
  · -- Otherwise the actual secant stays away from zero, so the skip rule turns a vanishing
    -- denominator into exactness on the actual stage.
    have hv_ne : v ≠ 0 := by
      intro hv
      have : c ≤ (0 : ℝ) := by simpa [hv] using hvLower
      exact (not_le_of_gt hc_pos) this
    exact
      exactSecant_of_skipRule_zeroDenominator_of_secant_ne_zero
        hr
        hskip
        hv_ne
        hdenom

/-- Helper for Chapter05 Theorem 5.1.3: at a normalized stage with sufficiently small secant
defect, the actual SR1 data satisfy the same exact-secant-or-nonzero dichotomy used later on the
frozen window. This isolates the actual-data half of the stage split from the missing
actual-to-frozen transport step. -/
lemma actualStage_exactSecantOrNonzero_of_smallDefect
    {A : MatrixN} (hA_unit : IsUnit A) :
    ∃ δ > 0, ∀ {H : MatrixN} {u v : Point} {r : ℝ},
      0 < r →
      (u = 0 ∨ ‖u‖ = 1) →
      (u = 0 → v = 0) →
      ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
      SR1SkippingRuleHolds H u v r →
      Matrix.toEuclideanLin H v = u ∨
        dotProduct (sr1Residual H v u) v ≠ 0 := by
  rcases actualStage_exactSecant_of_smallDefect_of_zeroDenominator hA_unit with
    ⟨δ, hδ_pos, hExact⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro H u v r hr hu hZeroStage hDefect hskip
  by_cases hdenom : dotProduct (sr1Residual H v u) v = 0
  · -- The packaged zero-denominator branch gives the exact secant equation immediately.
    left
    exact hExact hr hu hZeroStage hDefect hskip hdenom
  · -- Otherwise the denominator is already nonzero, which is exactly the alternative needed.
    right
    exact hdenom

/-- Helper for Chapter05 Theorem 5.1.3: if a frozen SR1 prefix becomes exact on a full basis of
steps, then its endpoint matrix is the inverse of the frozen Hessian. -/
theorem exactFrozenWindowFold_eq_limitInverse
    {H0 A : MatrixN} {u : ℕ → Point}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hlin : LinearIndependent ℝ (fun j : Fin n ↦ u j))
    (hdenom :
      ∀ j : ℕ, j < n →
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
            (Matrix.toEuclideanLin A (u j))
            (u j))
          (Matrix.toEuclideanLin A (u j)) ≠ 0) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n = A⁻¹ := by
  have hExact :
      ∀ j : Fin n,
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n)
          (Matrix.toEuclideanLin A (u j)) = u j := by
    intro j
    exact exactFrozenWindowFold_exact_prefix hA hH0 hdenom n le_rfl j j.2
  have hspan :
      Submodule.span ℝ (Set.range fun j : Fin n ↦ u j) = ⊤ := by
    -- A linearly independent family of `n` vectors in `Point` is automatically a basis.
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ Point := by
      simpa using
        (show Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) by simp)
    exact hlin.span_eq_top_of_card_eq_finrank' hcard
  let b : Module.Basis (Fin n) ℝ Point := Module.Basis.mk hlin (by simpa [hspan])
  have hmul :
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n * A = 1 := by
    -- Compare the two matrices on the basis `u 0, ..., u (n - 1)` after composing with `A`.
    apply Matrix.toEuclideanLin.injective
    exact b.ext fun j ↦ by
      simpa [b, Module.Basis.mk_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec] using hExact j
  letI := hA_unit.invertible
  -- Cancel the frozen Hessian once at the matrix level to identify the endpoint with `A⁻¹`.
  calc
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n
        = sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n * 1 := by simp
    _ =
        sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n * (A * A⁻¹) := by
          rw [Matrix.mul_inv_of_invertible]
    _ =
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) n * A) * A⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = 1 * A⁻¹ := by rw [hmul]
    _ = A⁻¹ := by simp

/-- Helper for Chapter05 Theorem 5.1.3: a local `C²` neighborhood together with the canonical
local Hessian witness forces the frozen limit matrix `G xStar` to be symmetric. -/
theorem limitHessian_isSymm_of_localC2
    (f : Point → ℝ) (G : Point → MatrixN) (xStar : Point)
    (hC2 : ∃ U ∈ nhds xStar, ContDiffOn ℝ 2 f U)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar) :
    (G xStar).IsSymm := by
  rcases hC2 with ⟨U, hU_nhds, hU_C2⟩
  rcases h_hessian with ⟨ε, hε, hDeriv, _L, _hL_nonneg, _hL⟩
  have hC2At : ContDiffAt ℝ 2 f xStar := hU_C2.contDiffAt hU_nhds
  have hxStar : xStar ∈ Metric.ball xStar ε := Metric.mem_ball_self hε
  have hFDeriv :
      fderiv ℝ (gradient f) xStar =
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (G xStar)) :=
    (hDeriv xStar hxStar).fderiv
  have hFDerivSymm : (fderiv ℝ (gradient f) xStar).IsSymmetric := by
    -- The gradient derivative at a `C²` point is the symmetric Hessian operator.
    change ((hessianAt f xStar).toLinearMap).IsSymmetric
    exact hessianAt_toLinearMap_isSymmetric_of_contDiffAt (f := f) (x := xStar) hC2At
  have hToLin :
      Matrix.toEuclideanLin (G xStar) = (fderiv ℝ (gradient f) xStar).toLinearMap := by
    calc
      Matrix.toEuclideanLin (G xStar)
          =
            ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
              (G xStar) : Point →ₗ[ℝ] Point) := by
                symm
                exact Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (G xStar)
      _ = (fderiv ℝ (gradient f) xStar).toLinearMap := by
            simpa using congrArg ContinuousLinearMap.toLinearMap hFDeriv.symm
  have hMatrixSymmLin : (Matrix.toEuclideanLin (G xStar)).IsSymmetric := by
    -- Rewrite the Fréchet derivative back to the matrix owner used in this file.
    rw [hToLin]
    simpa using hFDerivSymm
  have hHermitian : (G xStar).IsHermitian :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := G xStar)).mp hMatrixSymmLin
  -- Over `ℝ`, Hermitian and symmetric matrix spellings coincide.
  simpa [Matrix.isHermitian_iff_isSymm] using hHermitian

/-- Helper for Chapter05 Theorem 5.1.3: the determinant lower bound `β` yields one explicit
uniform coordinate constant for every selected basis extracted from the window. -/
def selectedDetCoordinateConstant (β : ℝ) : ℝ :=
  (n : ℝ) * (β⁻¹ * ((Nat.factorial n : ℝ) * (n : ℝ)))

/-- Helper for Chapter05 Theorem 5.1.3: the explicit determinant-based coordinate constant is
nonnegative as soon as `β > 0`. -/
lemma selectedDetCoordinateConstant_nonneg {β : ℝ} (hβ : 0 < β) :
    0 ≤ selectedDetCoordinateConstant (n := n) β := by
  -- The explicit coordinate constant is a product of nonnegative factors with `β⁻¹ ≥ 0`.
  dsimp [selectedDetCoordinateConstant]
  positivity


/-- Helper for Chapter05 Theorem 5.1.3: a determinant witness for a selected step family yields a
concrete `ℓ¹` bound for the coordinates of that basis. This isolates the basis-dependent part of
the endpoint norm upgrade behind one explicit matrix estimate. -/
theorem selectedBasisReprBound_of_detLowerBound
    {m : ℕ} {β : ℝ} {u : ℕ → Point} {ρ : Fin n → Fin m}
    (hβ : 0 < β)
    (hlin : LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)))
    (hdet : β ≤ |Matrix.det (fun i j ↦ (u (ρ j)) i)|)
    (hStepBound : ∀ i : Fin m, ‖u i‖ ≤ 1) :
    ∃ b : Module.Basis (Fin n) ℝ Point, (∀ j : Fin n, b j = u (ρ j)) ∧
      ∀ z : Point,
        ∑ a : Fin n, ‖b.repr z a‖ ≤ selectedDetCoordinateConstant (n := n) β * ‖z‖ := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ Point := by
    simpa using
      (show Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) by simp)
  have hspan : Submodule.span ℝ (Set.range fun j : Fin n ↦ u (ρ j)) = ⊤ := by
    exact hlin.span_eq_top_of_card_eq_finrank' hcard
  let b : Module.Basis (Fin n) ℝ Point := Module.Basis.mk hlin (by simpa [hspan])
  have hb_apply : ∀ j : Fin n, b j = u (ρ j) := by
    intro j
    simpa [b, Module.Basis.mk_apply]
  let U : MatrixN := fun i j ↦ (u (ρ j)) i
  have hUdet_ne : U.det ≠ 0 := by
    intro hzero
    have : β ≤ 0 := by simpa [U, hzero] using hdet
    exact (not_le_of_gt hβ) this
  have hUdet_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hUdet_ne
  have hUcoord_bound : ∀ i j : Fin n, |U i j| ≤ (1 : ℝ) := by
    intro i j
    have hij : ‖(u (ρ j)) i‖ ≤ ‖u (ρ j)‖ := by
      simpa using PiLp.norm_apply_le (x := u (ρ j)) i
    simpa [U, Real.norm_eq_abs] using hij.trans (hStepBound (ρ j))
  have hAdj_bound : ∀ i j : Fin n, ‖U.adjugate i j‖ ≤ (Nat.factorial n : ℝ) := by
    intro i j
    have hEntries :
        ∀ i' j' : Fin n, |(U.updateRow j (Pi.single i 1)) i' j'| ≤ (1 : ℝ) := by
      intro i' j'
      by_cases hrow : i' = j
      · subst hrow
        by_cases hij : j' = i
        · simp [Matrix.updateRow, Pi.single, hij]
        · simp [Matrix.updateRow, Pi.single, hij]
      · rw [Matrix.updateRow_ne hrow]
        exact hUcoord_bound i' j'
    rw [Matrix.adjugate_apply]
    simpa [Real.norm_eq_abs] using
      (Matrix.det_le (A := U.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) hEntries)
  let C0 : ℝ := (Nat.factorial n : ℝ) * (n : ℝ)
  have hCramerCoord : ∀ a : Fin n, ∀ z : Point, ‖Matrix.cramer U z a‖ ≤ C0 * ‖z‖ := by
    intro a z
    calc
      ‖Matrix.cramer U z a‖ = ‖(Matrix.mulVec U.adjugate z) a‖ := by
            rw [Matrix.cramer_eq_adjugate_mulVec]
      _ = ‖∑ i : Fin n, U.adjugate a i * z i‖ := by
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin n, ‖U.adjugate a i * z i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖U.adjugate a i‖ * ‖z i‖ := by
            simp [norm_mul]
      _ ≤ ∑ i : Fin n, (Nat.factorial n : ℝ) * ‖z‖ := by
            gcongr
            · exact hAdj_bound a i
            · simpa using PiLp.norm_apply_le (x := z) i
      _ = C0 * ‖z‖ := by
            simp [C0, mul_assoc, mul_left_comm, mul_comm]
  let C : ℝ := (n : ℝ) * (β⁻¹ * C0)
  refine ⟨b, hb_apply, ?_⟩
  intro z
  have hmul : Matrix.mulVec U (fun a : Fin n ↦ b.repr z a) = z := by
    ext i
    -- Compare the `i`-th coordinate of the matrix action directly with the basis expansion.
    simpa [Matrix.mulVec, dotProduct, U, hb_apply, mul_comm] using
      congrArg (fun w : Point ↦ w i) (b.sum_repr z)
  have hInvMul : Matrix.mulVec U⁻¹ z = fun a : Fin n ↦ b.repr z a := by
    calc
      Matrix.mulVec U⁻¹ z = Matrix.mulVec U⁻¹ (Matrix.mulVec U (fun a : Fin n ↦ b.repr z a)) := by
            rw [hmul]
      _ = Matrix.mulVec (U⁻¹ * U) (fun a : Fin n ↦ b.repr z a) := by
            rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (1 : MatrixN) (fun a : Fin n ↦ b.repr z a) := by
            rw [Matrix.nonsing_inv_mul _ hUdet_unit]
      _ = fun a : Fin n ↦ b.repr z a := by simp
  have hCramerEq : U.det • (fun a : Fin n ↦ b.repr z a) = Matrix.cramer U z := by
    calc
      U.det • (fun a : Fin n ↦ b.repr z a) = U.det • (Matrix.mulVec U⁻¹ z) := by rw [hInvMul]
      _ = Matrix.cramer U z := by
            simpa [Matrix.smul_mulVec] using Matrix.det_smul_inv_mulVec_eq_cramer U z hUdet_unit
  have hreprCoord : ∀ a : Fin n, ‖b.repr z a‖ ≤ β⁻¹ * (C0 * ‖z‖) := by
    intro a
    have hca : U.det * b.repr z a = Matrix.cramer U z a := by
      simpa using congrFun hCramerEq a
    have hβdet : β ≤ ‖U.det‖ := by
      simpa [Real.norm_eq_abs, U] using hdet
    have hmul_le : β * ‖b.repr z a‖ ≤ ‖Matrix.cramer U z a‖ := by
      calc
        β * ‖b.repr z a‖ ≤ ‖U.det‖ * ‖b.repr z a‖ := by
              gcongr
        _ = ‖Matrix.cramer U z a‖ := by
              rw [← hca, norm_mul]
    have hrewrite : β⁻¹ * (β * ‖b.repr z a‖) = ‖b.repr z a‖ := by
      field_simp [hβ.ne']
    calc
      ‖b.repr z a‖ = β⁻¹ * (β * ‖b.repr z a‖) := hrewrite.symm
      _ ≤ β⁻¹ * ‖Matrix.cramer U z a‖ := by
            gcongr
      _ ≤ β⁻¹ * (C0 * ‖z‖) := by
            gcongr
            exact hCramerCoord a z
  calc
    ∑ a : Fin n, ‖b.repr z a‖ ≤ ∑ a : Fin n, β⁻¹ * (C0 * ‖z‖) := by
          gcongr
          exact hreprCoord a
    _ = C * ‖z‖ := by
          simp [C, C0, mul_assoc, mul_left_comm, mul_comm]
    _ = selectedDetCoordinateConstant (n := n) β * ‖z‖ := by
          rfl

/-- Helper for Chapter05 Theorem 5.1.3: once basis coordinates have a uniform `ℓ¹` bound, a
bound for a matrix action on the basis vectors upgrades directly to an operator-norm bound. This
is the final assembly step needed after the selected-basis perturbation estimates are proved. -/
theorem operatorNorm_le_of_basis_sum_norm_bound
    (b : Module.Basis (Fin n) ℝ Point) {M : MatrixN} {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin M (b a)‖ ≤ η) :
    ‖M‖ ≤ C * η := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M)
  have hbound :
      ∀ z : Point, ‖T z‖ ≤ (C * η) * ‖z‖ := by
    intro z
    -- Expand `z` in the chosen basis and bound the image termwise.
    calc
      ‖T z‖ = ‖T (∑ a : Fin n, (b.repr z a) • b a)‖ := by
            rw [b.sum_repr z]
      _ = ‖∑ a : Fin n, T ((b.repr z a) • b a)‖ := by
            rw [map_sum]
      _ = ‖∑ a : Fin n, (b.repr z a) • T (b a)‖ := by
            congr 1
            ext a
            simp
      _ ≤ ∑ a : Fin n, ‖(b.repr z a) • T (b a)‖ := norm_sum_le _ _
      _ = ∑ a : Fin n, ‖b.repr z a‖ * ‖T (b a)‖ := by
            simp [norm_smul]
      _ ≤ ∑ a : Fin n, ‖b.repr z a‖ * η := by
            gcongr
            have himageT : ‖T (b a)‖ ≤ η := by
              change ‖Matrix.toEuclideanLin M (b a)‖ ≤ η
              simpa [T] using himage a
            exact himageT
      _ = (∑ a : Fin n, ‖b.repr z a‖) * η := by
            rw [Finset.sum_mul]
      _ ≤ (C * ‖z‖) * η := by
            gcongr
            exact hrepr z
      _ = (C * η) * ‖z‖ := by ring
  -- Route correction: this packages the old ad hoc endpoint norm reduction into one reusable
  -- operator-norm lemma, so the remaining theorem only needs the selected-basis action bounds.
  have hOpNorm :
      ‖T‖ ≤ C * η := by
    exact ContinuousLinearMap.opNorm_le_bound T (by positivity) hbound
  calc
    ‖M‖ = ‖T‖ := by
          simpa [T] using (Matrix.l2_opNorm_toEuclideanCLM M).symm
    _ ≤ C * η := hOpNorm

/-- Helper for Chapter05 Theorem 5.1.3: the SR1 residual norm is controlled by the current
matrix norm and the secant norms. This is the coarse size estimate used before the skip
inequality converts denominator information into a one-step operator-norm bound. -/
lemma sr1Residual_norm_le
    (H : MatrixN) (s y : Point) :
    ‖sr1Residual H y s‖ ≤ ‖s‖ + ‖H‖ * ‖y‖ := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H)
  have hTy : T y = Matrix.toEuclideanLin H y := by
    simpa [T] using
      congrArg (fun f : Point →ₗ[ℝ] Point ↦ f y) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H)
  -- Expand the residual and bound the matrix action by the operator norm of `H`.
  calc
    ‖sr1Residual H y s‖ = ‖s - T y‖ := by
          rw [sr1Residual, hTy]
    _ ≤ ‖s‖ + ‖T y‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + ‖T‖ * ‖y‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖s‖ + ‖H‖ * ‖y‖ := by
          rw [show ‖T‖ = ‖H‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM H]

/-- Helper for Chapter05 Theorem 5.1.3: the rank-one matrix `w wᵀ` has operator norm at most
`‖w‖²`. This packages the only matrix-specific estimate needed in the one-step SR1 norm bound. -/
lemma vecMulVec_opNorm_le_sq
    (w : Point) :
    ‖Matrix.vecMulVec w w‖ ≤ ‖w‖ ^ (2 : ℕ) := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Matrix.vecMulVec w w))
  have hbound :
      ∀ z : Point, ‖T z‖ ≤ (‖w‖ ^ (2 : ℕ)) * ‖z‖ := by
    intro z
    have hTz : T z = dotProduct z w • w := by
      change Matrix.toEuclideanLin (Matrix.vecMulVec w w) z = dotProduct z w • w
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp [Matrix.vecMulVec_mulVec, dotProduct_comm]
    -- Evaluate the rank-one map on `z`, then use Cauchy-Schwarz on the resulting scalar.
    calc
      ‖T z‖ = ‖dotProduct z w • w‖ := by
            rw [hTz]
      _ = ‖dotProduct z w‖ * ‖w‖ := by
            rw [norm_smul]
      _ ≤ (‖w‖ * ‖z‖) * ‖w‖ := by
            gcongr
            simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
              mul_comm] using
              (norm_inner_le_norm (𝕜 := ℝ) z w)
      _ = (‖w‖ ^ (2 : ℕ)) * ‖z‖ := by
            ring
  have hOpNorm :
      ‖T‖ ≤ ‖w‖ ^ (2 : ℕ) := by
    exact ContinuousLinearMap.opNorm_le_bound T (by positivity) hbound
  calc
    ‖Matrix.vecMulVec w w‖ = ‖T‖ := by
          simpa [T] using (Matrix.l2_opNorm_toEuclideanCLM (Matrix.vecMulVec w w)).symm
    _ ≤ ‖w‖ ^ (2 : ℕ) := hOpNorm

/-- Helper for Chapter05 Theorem 5.1.3: a skip-rule lower bound on the SR1 denominator and a
positive secant lower bound `c` control one SR1 update in operator norm by the current matrix and
the residual size. This isolates the uniform norm-recursion ingredient needed by the finite
window perturbation argument. -/
lemma sr1Update_opNorm_le_of_skip_and_secantLowerBound
    {H : MatrixN} {s y : Point} {r c : ℝ}
    (hr : 0 < r) (hc_pos : 0 < c) (hc : c ≤ ‖y‖)
    (hskip : SR1SkippingRuleHolds H s y r) :
    ‖sr1Update H s y‖ ≤ ‖H‖ + (r * c)⁻¹ * ‖sr1Residual H y s‖ := by
  let residual : Point := sr1Residual H y s
  have hdenLower :
      r * c * ‖residual‖ ≤ |dotProduct residual y| := by
    -- Replace `‖y‖` by the smaller positive lower bound `c` inside the skip inequality.
    have hskip' : r * ‖y‖ * ‖residual‖ ≤ |dotProduct residual y| := by
      simpa [SR1SkippingRuleHolds, residual] using hskip
    have hrc : r * c * ‖residual‖ ≤ r * ‖y‖ * ‖residual‖ := by
      gcongr
    exact le_trans hrc hskip'
  have hcorr :
      ‖(dotProduct residual y)⁻¹ • Matrix.vecMulVec residual residual‖ ≤
        (r * c)⁻¹ * ‖residual‖ := by
    by_cases hres : residual = 0
    · -- A zero residual kills the SR1 correction completely.
      simp [hres]
    · have hresnorm : ‖residual‖ ≠ 0 := norm_ne_zero_iff.mpr hres
      have hinv :
          |dotProduct residual y|⁻¹ ≤ (r * c * ‖residual‖)⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le (by positivity) hdenLower
      have hsq :
          ‖(dotProduct residual y)⁻¹ • Matrix.vecMulVec residual residual‖ ≤
            (r * c * ‖residual‖)⁻¹ * ‖residual‖ ^ (2 : ℕ) := by
        calc
          ‖(dotProduct residual y)⁻¹ • Matrix.vecMulVec residual residual‖
              = |dotProduct residual y|⁻¹ * ‖Matrix.vecMulVec residual residual‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_inv]
          _ ≤ |dotProduct residual y|⁻¹ * ‖residual‖ ^ (2 : ℕ) := by
                gcongr
                exact vecMulVec_opNorm_le_sq residual
          _ ≤ (r * c * ‖residual‖)⁻¹ * ‖residual‖ ^ (2 : ℕ) := by
                exact mul_le_mul_of_nonneg_right hinv (by positivity)
      have hcancel :
          (r * c * ‖residual‖)⁻¹ * ‖residual‖ ^ (2 : ℕ) =
            (r * c)⁻¹ * ‖residual‖ := by
        rw [pow_two]
        field_simp [hr.ne', hc_pos.ne', hresnorm]
      exact hsq.trans_eq hcancel
  -- The update is the old matrix plus one rank-one correction controlled above.
  calc
    ‖sr1Update H s y‖
        = ‖H + (dotProduct residual y)⁻¹ • Matrix.vecMulVec residual residual‖ := by
            simp [sr1Update, residual]
    _ ≤ ‖H‖ + ‖(dotProduct residual y)⁻¹ • Matrix.vecMulVec residual residual‖ := norm_add_le _ _
    _ ≤ ‖H‖ + (r * c)⁻¹ * ‖residual‖ := by
          simpa [add_comm] using add_le_add_left hcorr ‖H‖
    _ = ‖H‖ + (r * c)⁻¹ * ‖sr1Residual H y s‖ := by
          simp [residual]

/-- Helper for Chapter05 Theorem 5.1.3: once the selected basis has a uniform coordinate bound,
bounding a composed matrix action on those basis vectors upgrades directly to an operator-norm
bound for the composed matrix. -/
theorem selectedBasisAction_to_composedOpNorm
    (b : Module.Basis (Fin n) ℝ Point)
    {M A : MatrixN} {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (M * A) (b a)‖ ≤ η) :
    ‖M * A‖ ≤ C * η := by
  -- This is exactly the generic basis-to-operator upgrade applied to the composed error map.
  exact operatorNorm_le_of_basis_sum_norm_bound b hC hη hrepr himage

/-- Helper for Theorem 5 1 3: a selected-basis bound for the composed error `M * A` upgrades to
an arbitrary-vector action bound once the selected basis has the coordinate estimate `hrepr`. -/
lemma selectedComposedBound_apply_le
    (b : Module.Basis (Fin n) ℝ Point)
    {M A : MatrixN} {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (M * A) (b a)‖ ≤ η) :
    ∀ z : Point, ‖Matrix.toEuclideanLin (M * A) z‖ ≤ (C * η) * ‖z‖ := by
  have hOp : ‖M * A‖ ≤ C * η :=
    selectedBasisAction_to_composedOpNorm b hC hη hrepr himage
  intro z
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (M * A))
  -- Upgrade the basiswise control to operator norm, then evaluate that operator on `z`.
  calc
    ‖Matrix.toEuclideanLin (M * A) z‖ = ‖T z‖ := by
          simpa [T] using (congrArg (fun f : Point →ₗ[ℝ] Point ↦ ‖f z‖)
            (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (M * A))).symm
    _ ≤ ‖T‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M * A‖ * ‖z‖ := by
          rw [show ‖T‖ = ‖M * A‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (M * A)]
    _ ≤ (C * η) * ‖z‖ := by
          gcongr
    _ = C * η * ‖z‖ := by ring

/-- Helper for Theorem 5 1 3: a selected-basis bound for the composed difference `(Wv - Wf) * A`
also bounds the raw matrix difference `Wv - Wf` after one application of `A⁻¹`. -/
lemma opNorm_le_of_selectedComposedBound
    (b : Module.Basis (Fin n) ℝ Point)
    {A Wv Wf : MatrixN} {C η : ℝ}
    (hA_unit : IsUnit A)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (((Wv - Wf) * A)) (b a)‖ ≤ η) :
    ‖Wv - Wf‖ ≤ (C * η) * ‖A⁻¹‖ := by
  letI := hA_unit.invertible
  have hComposed : ‖(Wv - Wf) * A‖ ≤ C * η :=
    selectedBasisAction_to_composedOpNorm b hC hη hrepr himage
  let Tdiff : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Wv - Wf))
  let Tcomp : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) ((Wv - Wf) * A))
  let Tinv : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) A⁻¹)
  have hfactor :
      Tdiff = Tcomp.comp Tinv := by
    -- Compare the raw difference with the composed difference followed by one application of
    -- `A⁻¹`, so the proof pays the inverse norm exactly once.
    ext z i
    simp [Tdiff, Tcomp, Tinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.mul_assoc]
  calc
    ‖Wv - Wf‖ = ‖Tdiff‖ := by
          simpa [Tdiff] using (Matrix.l2_opNorm_toEuclideanCLM (Wv - Wf)).symm
    _ = ‖Tcomp.comp Tinv‖ := by rw [hfactor]
    _ ≤ ‖Tcomp‖ * ‖Tinv‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖(Wv - Wf) * A‖ * ‖A⁻¹‖ := by
          rw [show ‖Tcomp‖ = ‖(Wv - Wf) * A‖ by
            simpa [Tcomp] using Matrix.l2_opNorm_toEuclideanCLM ((Wv - Wf) * A)]
          rw [show ‖Tinv‖ = ‖A⁻¹‖ by
            simpa [Tinv] using Matrix.l2_opNorm_toEuclideanCLM (A⁻¹)]
    _ ≤ (C * η) * ‖A⁻¹‖ := by
          gcongr

/-- Helper for Theorem 5 1 3: once the selected-basis composed difference is controlled, the raw
matrix difference acts on every vector with the same coordinate constant and one extra `A⁻¹`
factor. -/
lemma selectedMatrixDiff_apply_le_of_composedBound
    (b : Module.Basis (Fin n) ℝ Point)
    {A Wv Wf : MatrixN} {C η : ℝ}
    (hA_unit : IsUnit A)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (((Wv - Wf) * A)) (b a)‖ ≤ η) :
    ∀ z : Point,
      ‖Matrix.toEuclideanLin (Wv - Wf) z‖ ≤ ((C * η) * ‖A⁻¹‖) * ‖z‖ := by
  have hOp :
      ‖Wv - Wf‖ ≤ (C * η) * ‖A⁻¹‖ :=
    opNorm_le_of_selectedComposedBound b hA_unit hC hη hrepr himage
  intro z
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Wv - Wf))
  -- Apply the raw operator-norm bound obtained from the composed selected-basis estimate.
  calc
    ‖Matrix.toEuclideanLin (Wv - Wf) z‖ = ‖T z‖ := by
          simpa [T] using (congrArg (fun f : Point →ₗ[ℝ] Point ↦ ‖f z‖)
            (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (Wv - Wf))).symm
    _ ≤ ‖T‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Wv - Wf‖ * ‖z‖ := by
          rw [show ‖T‖ = ‖Wv - Wf‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (Wv - Wf)]
    _ ≤ ((C * η) * ‖A⁻¹‖) * ‖z‖ := by
          gcongr

/-- Helper for Chapter05 Theorem 5.1.3: selected-basis control of the composed matrix error
transports the SR1 residual from the actual secant `v` to the frozen secant `A u`. This packages
the raw matrix-difference estimate into the exact residual normal form used in the activation-time
denominator comparison. -/
lemma selectedResidual_sub_le_of_composedBound
    (b : Module.Basis (Fin n) ℝ Point)
    {A Wv Wf : MatrixN} {u v : Point} {C η : ℝ}
    (hA_unit : IsUnit A)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (((Wv - Wf) * A)) (b a)‖ ≤ η) :
    ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ ≤
      ‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
        ((C * η) * ‖A⁻¹‖) * ‖Matrix.toEuclideanLin A u‖ := by
  have hdiff :
      ‖Wv - Wf‖ ≤ (C * η) * ‖A⁻¹‖ :=
    opNorm_le_of_selectedComposedBound b hA_unit hC hη hrepr himage
  -- Expand the two residuals directly, then substitute the selected-basis operator-norm control
  -- for the raw matrix difference term.
  calc
    ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖
        ≤ ‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
            ‖Wv - Wf‖ * ‖Matrix.toEuclideanLin A u‖ := by
          let T₁ : Point →L[ℝ] Point :=
            ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) Wv)
          let TΔ : Point →L[ℝ] Point :=
            ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Wv - Wf))
          have hsplit :
              sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u =
                Matrix.toEuclideanLin Wv (Matrix.toEuclideanLin A u - v) +
                  (-Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u)) := by
            -- Split the residual difference into one secant perturbation term and one matrix
            -- perturbation term.
            calc
              sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u
                  = (u - Matrix.toEuclideanLin Wv v) -
                      (u - Matrix.toEuclideanLin Wf (Matrix.toEuclideanLin A u)) := by
                        simp [sr1Residual]
              _ =
                  Matrix.toEuclideanLin Wf (Matrix.toEuclideanLin A u) -
                    Matrix.toEuclideanLin Wv v := by
                      abel
              _ =
                  Matrix.toEuclideanLin Wv (Matrix.toEuclideanLin A u - v) +
                    (-Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u)) := by
                  simp [Matrix.toEuclideanLin, sub_eq_add_neg, add_assoc, add_left_comm]
          calc
            ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖
                =
                  ‖Matrix.toEuclideanLin Wv (Matrix.toEuclideanLin A u - v) +
                      (-Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u))‖ := by
                        rw [hsplit]
            _ ≤ ‖Matrix.toEuclideanLin Wv (Matrix.toEuclideanLin A u - v)‖ +
                  ‖-Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u)‖ :=
                    norm_add_le _ _
            _ ≤ ‖Wv‖ * ‖Matrix.toEuclideanLin A u - v‖ +
                  ‖Wv - Wf‖ * ‖Matrix.toEuclideanLin A u‖ := by
                    gcongr
                    · let T : Point →L[ℝ] Point := T₁
                      calc
                        ‖Matrix.toEuclideanLin Wv (Matrix.toEuclideanLin A u - v)‖
                            = ‖T₁ (Matrix.toEuclideanLin A u - v)‖ := by
                                rfl
                        _ ≤ ‖T‖ * ‖Matrix.toEuclideanLin A u - v‖ :=
                              ContinuousLinearMap.le_opNorm _ _
                        _ = ‖Wv‖ * ‖Matrix.toEuclideanLin A u - v‖ := by
                              rw [show ‖T₁‖ = ‖Wv‖ by
                                simpa [T₁] using Matrix.l2_opNorm_toEuclideanCLM Wv]
                    · let T : Point →L[ℝ] Point := TΔ
                      have hTΔ :
                          TΔ (Matrix.toEuclideanLin A u) =
                            Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u) := by
                        simpa [TΔ] using
                          congrArg
                            (fun f : Point →ₗ[ℝ] Point ↦ f (Matrix.toEuclideanLin A u))
                            (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (Wv - Wf))
                      calc
                        ‖-Matrix.toEuclideanLin (Wv - Wf) (Matrix.toEuclideanLin A u)‖
                            = ‖TΔ (Matrix.toEuclideanLin A u)‖ := by
                                -- Rewrite the negated matrix action through the stored
                                -- continuous-linear map before applying the operator norm bound.
                                rw [norm_neg, ← hTΔ]
                        _ ≤ ‖T‖ * ‖Matrix.toEuclideanLin A u‖ :=
                              ContinuousLinearMap.le_opNorm _ _
                        _ = ‖Wv - Wf‖ * ‖Matrix.toEuclideanLin A u‖ := by
                              rw [show ‖TΔ‖ = ‖Wv - Wf‖ by
                                simpa [TΔ] using Matrix.l2_opNorm_toEuclideanCLM (Wv - Wf)]
            _ = ‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
                  ‖Wv - Wf‖ * ‖Matrix.toEuclideanLin A u‖ := by
                  rw [norm_sub_rev]
    _ ≤ ‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
          (((C * η) * ‖A⁻¹‖) * ‖Matrix.toEuclideanLin A u‖) := by
            gcongr

/-- Helper for Chapter05 Theorem 5.1.3: once the actual-to-frozen composed error is controlled
on the selected basis, the actual and frozen SR1 denominators at a selected stage differ by a
fully explicit quantity. This is the transport estimate feeding the remaining zero-denominator
activation branch. -/
lemma selectedDenominatorTransport_le_of_composedBound
    (b : Module.Basis (Fin n) ℝ Point)
    {A Wv Wf : MatrixN} {u v : Point} {C η : ℝ}
    (hA_unit : IsUnit A)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin (((Wv - Wf) * A)) (b a)‖ ≤ η) :
    |dotProduct (sr1Residual Wv v u) v -
        dotProduct (sr1Residual Wf (Matrix.toEuclideanLin A u) u) (Matrix.toEuclideanLin A u)| ≤
      (‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
          ((C * η) * ‖A⁻¹‖) * ‖Matrix.toEuclideanLin A u‖) * ‖v‖ +
        ‖sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
  have hres :
      ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ ≤
        ‖Wv‖ * ‖v - Matrix.toEuclideanLin A u‖ +
          ((C * η) * ‖A⁻¹‖) * ‖Matrix.toEuclideanLin A u‖ :=
    selectedResidual_sub_le_of_composedBound
      (b := b)
      (A := A)
      (Wv := Wv)
      (Wf := Wf)
      (u := u)
      (v := v)
      (C := C)
      (η := η)
      hA_unit
      hC
      hη
      hrepr
      himage
  -- Compare the two pairings directly, then substitute the residual estimate already normalized
  -- to the selected-basis endpoint data.
  have hdot :
      |dotProduct (sr1Residual Wv v u) v -
          dotProduct (sr1Residual Wf (Matrix.toEuclideanLin A u) u) (Matrix.toEuclideanLin A u)| ≤
        ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ * ‖v‖ +
          ‖sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
    calc
      |dotProduct (sr1Residual Wv v u) v -
          dotProduct (sr1Residual Wf (Matrix.toEuclideanLin A u) u) (Matrix.toEuclideanLin A u)|
          =
            |dotProduct
                (sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                v +
              dotProduct
                (sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                (v - Matrix.toEuclideanLin A u)| := by
              simp [dotProduct_sub, sub_eq_add_neg, add_assoc, add_left_comm]
      _ ≤
          |dotProduct
              (sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u)
              v| +
            |dotProduct
              (sr1Residual Wf (Matrix.toEuclideanLin A u) u)
              (v - Matrix.toEuclideanLin A u)| := by
            simpa [Real.norm_eq_abs] using
              norm_add_le
                (dotProduct
                  (sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                  v)
                (dotProduct
                  (sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                  (v - Matrix.toEuclideanLin A u))
      _ ≤
          ‖sr1Residual Wv v u - sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ * ‖v‖ +
            ‖sr1Residual Wf (Matrix.toEuclideanLin A u) u‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
            gcongr
            · simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
                mul_comm] using
                (norm_inner_le_norm
                  (𝕜 := ℝ)
                  (sr1Residual Wv v u -
                    sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                  v)
            · simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
                mul_comm] using
                (norm_inner_le_norm
                  (𝕜 := ℝ)
                  (sr1Residual Wf (Matrix.toEuclideanLin A u) u)
                  (v - Matrix.toEuclideanLin A u))
  exact hdot.trans <| by
    gcongr

/-- Helper for Chapter05 Theorem 5.1.3: once the composed endpoint error is controlled in
operator norm, the selected-basis action estimate follows immediately because each selected basis
vector is one of the bounded window steps. -/
theorem selectedBasisAction_le_of_composedOpNorm
    {m : ℕ} {A M : MatrixN} {u : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {η : ℝ}
    (hη : 0 ≤ η)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hStepBound : ∀ i : Fin m, ‖u i‖ ≤ 1)
    (hOp : ‖M * A‖ ≤ η) :
    ∀ a : Fin n, ‖Matrix.toEuclideanLin (M * A) (b a)‖ ≤ η := by
  intro a
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (M * A))
  -- Evaluate the composed matrix on one selected basis vector, then use the unit-step bound.
  calc
    ‖Matrix.toEuclideanLin (M * A) (b a)‖ = ‖T (b a)‖ := by
          simpa [T] using (congrArg (fun f : Point →ₗ[ℝ] Point ↦ ‖f (b a)‖)
            (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (M * A))).symm
    _ ≤ ‖T‖ * ‖b a‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M * A‖ * ‖b a‖ := by
          rw [show ‖T‖ = ‖M * A‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (M * A)]
    _ ≤ ‖M * A‖ * 1 := by
          gcongr
          simpa [hb a] using hStepBound (ρ a)
    _ ≤ η * 1 := by
          gcongr
    _ = η := by ring

/-- Helper for Chapter05 Theorem 5.1.3: the difference of two Euclidean pairings is controlled by
the residual difference and the secant difference. This is the generic denominator-comparison
estimate used before specializing to SR1 residuals. -/
lemma abs_dotProduct_sub_le
    (r₁ r₂ y₁ y₂ : Point) :
    |dotProduct r₁ y₁ - dotProduct r₂ y₂| ≤
      ‖r₁ - r₂‖ * ‖y₁‖ + ‖r₂‖ * ‖y₁ - y₂‖ := by
  calc
    |dotProduct r₁ y₁ - dotProduct r₂ y₂|
        = |dotProduct (r₁ - r₂) y₁ + dotProduct r₂ (y₁ - y₂)| := by
            -- Split the pairing difference into one residual perturbation term and one secant
            -- perturbation term before applying Cauchy-Schwarz separately to each factor.
            simp [dotProduct_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    _ ≤ |dotProduct (r₁ - r₂) y₁| + |dotProduct r₂ (y₁ - y₂)| := by
          simpa [Real.norm_eq_abs] using
            (norm_add_le (dotProduct (r₁ - r₂) y₁) (dotProduct r₂ (y₁ - y₂)))
    _ ≤ ‖r₁ - r₂‖ * ‖y₁‖ + ‖r₂‖ * ‖y₁ - y₂‖ := by
          gcongr
          · simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
              mul_comm] using (norm_inner_le_norm (𝕜 := ℝ) (r₁ - r₂) y₁)
          · simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
              mul_comm] using (norm_inner_le_norm (𝕜 := ℝ) r₂ (y₁ - y₂))

/-- Helper for Chapter05 Theorem 5.1.3: changing both the current matrix and the secant vector
perturbs the SR1 residual by the sum of one matrix-error term and one secant-error term. This is
the matrix-level half of the denominator-transport estimate. -/
lemma sr1Residual_sub_le
    (H₁ H₂ : MatrixN) (s y₁ y₂ : Point) :
    ‖sr1Residual H₁ y₁ s - sr1Residual H₂ y₂ s‖ ≤
      ‖H₁‖ * ‖y₁ - y₂‖ + ‖H₁ - H₂‖ * ‖y₂‖ := by
  let T₁ : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H₁)
  let TΔ : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (H₁ - H₂))
  have hT₁ :
      T₁ (y₂ - y₁) = Matrix.toEuclideanLin H₁ (y₂ - y₁) := by
    simpa [T₁] using
      congrArg (fun f : Point →ₗ[ℝ] Point ↦ f (y₂ - y₁))
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H₁)
  have hTΔ :
      TΔ y₂ = Matrix.toEuclideanLin (H₁ - H₂) y₂ := by
    simpa [TΔ] using
      congrArg (fun f : Point →ₗ[ℝ] Point ↦ f y₂)
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (H₁ - H₂))
  have hsplit :
      sr1Residual H₁ y₁ s - sr1Residual H₂ y₂ s =
        Matrix.toEuclideanLin H₁ (y₂ - y₁) +
          (-Matrix.toEuclideanLin (H₁ - H₂) y₂) := by
    -- Expand both residuals once and regroup the matrix-action error into two linear pieces.
    calc
      sr1Residual H₁ y₁ s - sr1Residual H₂ y₂ s
          = (s - Matrix.toEuclideanLin H₁ y₁) - (s - Matrix.toEuclideanLin H₂ y₂) := by
              simp [sr1Residual]
      _ = Matrix.toEuclideanLin H₂ y₂ - Matrix.toEuclideanLin H₁ y₁ := by abel
      _ = Matrix.toEuclideanLin H₁ (y₂ - y₁) +
            (-Matrix.toEuclideanLin (H₁ - H₂) y₂) := by
            simp [Matrix.toEuclideanLin, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
              sub_eq_add_neg]
  calc
    ‖sr1Residual H₁ y₁ s - sr1Residual H₂ y₂ s‖
        = ‖Matrix.toEuclideanLin H₁ (y₂ - y₁) +
            (-Matrix.toEuclideanLin (H₁ - H₂) y₂)‖ := by rw [hsplit]
    _ ≤ ‖Matrix.toEuclideanLin H₁ (y₂ - y₁)‖ +
          ‖-Matrix.toEuclideanLin (H₁ - H₂) y₂‖ := norm_add_le _ _
    _ ≤ ‖H₁‖ * ‖y₂ - y₁‖ + ‖H₁ - H₂‖ * ‖y₂‖ := by
          gcongr
          · calc
              ‖Matrix.toEuclideanLin H₁ (y₂ - y₁)‖ = ‖T₁ (y₂ - y₁)‖ := by rw [hT₁]
              _ ≤ ‖T₁‖ * ‖y₂ - y₁‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖H₁‖ * ‖y₂ - y₁‖ := by
                    rw [show ‖T₁‖ = ‖H₁‖ by
                      simpa [T₁] using Matrix.l2_opNorm_toEuclideanCLM H₁]
          · calc
              ‖-Matrix.toEuclideanLin (H₁ - H₂) y₂‖ = ‖TΔ y₂‖ := by rw [hTΔ, norm_neg]
              _ ≤ ‖TΔ‖ * ‖y₂‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖H₁ - H₂‖ * ‖y₂‖ := by
                    rw [show ‖TΔ‖ = ‖H₁ - H₂‖ by
                      simpa [TΔ] using Matrix.l2_opNorm_toEuclideanCLM (H₁ - H₂)]
    _ = ‖H₁‖ * ‖y₁ - y₂‖ + ‖H₁ - H₂‖ * ‖y₂‖ := by
          rw [norm_sub_rev]

/-- Helper for Chapter05 Theorem 5.1.3: if a symmetric prefix matrix is exact on one frozen
secant `A z`, then pairing the actual residual against `A z` rewrites directly to the secant
defect `A u - v`. This is the sharp numerator transport used when later SR1 updates should almost
preserve previously activated selected basis vectors without reintroducing any `‖H‖` factor. -/
lemma actualResidual_dotProduct_le_of_exactFrozenVector
    {A H : MatrixN} (hA : A.IsSymm) (hH : H.IsSymm)
    {u v z : Point}
    (hexact : Matrix.toEuclideanLin H (Matrix.toEuclideanLin A z) = z) :
    |dotProduct (sr1Residual H v u) (Matrix.toEuclideanLin A z)| ≤
      ‖v - Matrix.toEuclideanLin A u‖ * ‖z‖ := by
  have hrewrite :
      dotProduct (sr1Residual H v u) (Matrix.toEuclideanLin A z) =
        dotProduct (Matrix.toEuclideanLin A u - v) z := by
    -- Move the symmetric matrix actions across the pairing so the exact frozen vector `z`
    -- absorbs the whole matrix term.
    calc
      dotProduct (sr1Residual H v u) (Matrix.toEuclideanLin A z)
          = dotProduct u (Matrix.toEuclideanLin A z) -
              dotProduct (Matrix.toEuclideanLin H v) (Matrix.toEuclideanLin A z) := by
                simp [sr1Residual, dotProduct_sub]
      _ = dotProduct u (Matrix.toEuclideanLin A z) -
            dotProduct v (Matrix.toEuclideanLin H (Matrix.toEuclideanLin A z)) := by
              rw [dotProduct_toEuclideanLin_of_isSymm hH]
      _ = dotProduct u (Matrix.toEuclideanLin A z) - dotProduct v z := by
            rw [hexact]
      _ = dotProduct (Matrix.toEuclideanLin A u) z - dotProduct v z := by
            rw [dotProduct_toEuclideanLin_of_isSymm hA]
      _ = dotProduct (Matrix.toEuclideanLin A u - v) z := by
            simp [dotProduct_sub]
  calc
    |dotProduct (sr1Residual H v u) (Matrix.toEuclideanLin A z)|
        = |dotProduct (Matrix.toEuclideanLin A u - v) z| := by
            rw [hrewrite]
    _ ≤ ‖Matrix.toEuclideanLin A u - v‖ * ‖z‖ := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
            mul_comm] using
            (norm_inner_le_norm (𝕜 := ℝ) (Matrix.toEuclideanLin A u - v) z)
    _ = ‖v - Matrix.toEuclideanLin A u‖ * ‖z‖ := by
          rw [norm_sub_rev]

/-- Helper for Chapter05 Theorem 5.1.3: once a symmetric prefix is already exact on one frozen
selected vector `A z`, a single actual SR1 stage perturbs that selected action by at most a
constant multiple of the secant defect. This is the old-activated-vector transport step in the
selected-basis induction. -/
lemma sr1Update_exactFrozenVector_error_le_of_smallDefect
    {A H : MatrixN} (hA : A.IsSymm) (hH : H.IsSymm)
    {u v z : Point} {r c : ℝ}
    (hr : 0 < r) (hc_pos : 0 < c) (hc : c ≤ ‖v‖)
    (hexact : Matrix.toEuclideanLin H (Matrix.toEuclideanLin A z) = z)
    (hskip : SR1SkippingRuleHolds H u v r) :
    ‖Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A z) - z‖ ≤
      (r * c)⁻¹ * ‖v - Matrix.toEuclideanLin A u‖ * ‖z‖ := by
  let residual : Point := sr1Residual H v u
  have hdenLower :
      r * c * ‖residual‖ ≤ |dotProduct residual v| := by
    -- Use the skip rule with the positive lower bound `c ≤ ‖v‖` to control the denominator.
    have hskip' : r * ‖v‖ * ‖residual‖ ≤ |dotProduct residual v| := by
      simpa [SR1SkippingRuleHolds, residual] using hskip
    have hrc : r * c * ‖residual‖ ≤ r * ‖v‖ * ‖residual‖ := by
      gcongr
    exact le_trans hrc hskip'
  have hnumerator :
      |dotProduct residual (Matrix.toEuclideanLin A z)| ≤
        ‖v - Matrix.toEuclideanLin A u‖ * ‖z‖ := by
    -- Rewrite the residual pairing against the already exact frozen vector directly to the
    -- secant defect.
    simpa [residual] using
      actualResidual_dotProduct_le_of_exactFrozenVector hA hH hexact (u := u) (v := v) (z := z)
  by_cases hres : residual = 0
  · -- A zero residual makes the SR1 correction vanish, so the exact frozen action persists.
    have hupdate : sr1Update H u v = H := by
      simp [sr1Update, residual, hres]
    have hzero :
        ‖Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A z) - z‖ = 0 := by
      simp [hupdate, hexact]
    rw [hzero]
    positivity
  · have hresnorm : ‖residual‖ ≠ 0 := norm_ne_zero_iff.mpr hres
    have hinv :
        |dotProduct residual v|⁻¹ ≤ (r * c * ‖residual‖)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hdenLower
    have hsplit :
        Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A z) - z =
          (dotProduct residual v)⁻¹ •
            (dotProduct residual (Matrix.toEuclideanLin A z) • residual) := by
      -- Expand the SR1 correction once and cancel the already exact base action on `A z`.
      calc
        Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A z) - z
            =
              Matrix.toEuclideanLin H (Matrix.toEuclideanLin A z) +
                Matrix.toEuclideanLin
                  ((dotProduct residual v)⁻¹ • Matrix.vecMulVec residual residual)
                  (Matrix.toEuclideanLin A z) - z := by
                    simp [sr1Update, residual]
        _ =
            Matrix.toEuclideanLin
              ((dotProduct residual v)⁻¹ • Matrix.vecMulVec residual residual)
              (Matrix.toEuclideanLin A z) := by
                rw [hexact]
                abel
        _ =
            (dotProduct residual v)⁻¹ •
              (dotProduct residual (Matrix.toEuclideanLin A z) • residual) := by
                -- Rewrite the rank-one action in two stable steps: first pull out the scalar,
                -- then use the dedicated `vecMulVec` action formula on the bare matrix term.
                have hmulVecRaw :
                    Matrix.toEuclideanLin (Matrix.vecMulVec residual residual)
                      (Matrix.toEuclideanLin A z) =
                      WithLp.toLp 2
                        (MulOpposite.op
                          (dotProduct residual (Matrix.toEuclideanLin A z)) • residual.ofLp) := by
                  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
                have hscaled :
                    (dotProduct residual v)⁻¹ •
                        Matrix.toEuclideanLin (Matrix.vecMulVec residual residual)
                          (Matrix.toEuclideanLin A z) =
                      (dotProduct residual v)⁻¹ •
                        (dotProduct residual (Matrix.toEuclideanLin A z) • residual) := by
                  rw [hmulVecRaw]
                  simpa [smul_smul] using
                    congrArg
                      (fun w : Point ↦ (dotProduct residual v)⁻¹ • w)
                      hmulVecRaw
                calc
                  Matrix.toEuclideanLin
                      ((dotProduct residual v)⁻¹ • Matrix.vecMulVec residual residual)
                      (Matrix.toEuclideanLin A z)
                      =
                        (dotProduct residual v)⁻¹ •
                          Matrix.toEuclideanLin (Matrix.vecMulVec residual residual)
                            (Matrix.toEuclideanLin A z) := by
                          simp
                  _ =
                      (dotProduct residual v)⁻¹ •
                        (dotProduct residual (Matrix.toEuclideanLin A z) • residual) := hscaled
    calc
      ‖Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A z) - z‖
          =
            |dotProduct residual v|⁻¹ *
              |dotProduct residual (Matrix.toEuclideanLin A z)| * ‖residual‖ := by
                rw [hsplit]
                simp [norm_smul, abs_mul, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ (r * c * ‖residual‖)⁻¹ *
            |dotProduct residual (Matrix.toEuclideanLin A z)| * ‖residual‖ := by
              gcongr
      _ ≤ (r * c * ‖residual‖)⁻¹ *
            (‖v - Matrix.toEuclideanLin A u‖ * ‖z‖) * ‖residual‖ := by
              gcongr
      _ = (r * c)⁻¹ * ‖v - Matrix.toEuclideanLin A u‖ * ‖z‖ := by
            field_simp [hr.ne', hc_pos.ne', hresnorm]

/-- Helper for Chapter05 Theorem 5.1.3: if each selected frozen stage is already exact on its
chosen basis vector or has nonzero SR1 denominator at its activation time, then every later
frozen prefix stays exact on the selected basis vectors that have already been activated. -/
theorem selectedFrozenPrefixExact_onActivatedBasis_of_stageSplit
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hstage :
      ∀ a : Fin n,
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
            (Matrix.toEuclideanLin A (b a)) = b a ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
              (Matrix.toEuclideanLin A (b a))
              (b a))
            (Matrix.toEuclideanLin A (b a)) ≠ 0) :
    ∀ {t : ℕ}, t ≤ m → ∀ a : Fin n, (ρ a : ℕ) < t →
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
        (Matrix.toEuclideanLin A (b a)) = b a := by
  intro t ht
  induction t with
  | zero =>
      intro a ha
      exact (Nat.not_lt_zero _ ha).elim
  | succ t ih =>
      intro a ha
      by_cases hfresh : (ρ a : ℕ) = t
      · rcases hstage a with hsec | hden
        · have hsec' :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (u t)) = u t := by
            simpa [hb a, hfresh] using hsec
          -- If the freshly activated selected vector is already exact, the frozen SR1 stage is a
          -- literal no-op and the exactness persists to the next prefix.
          calc
            Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
                (Matrix.toEuclideanLin A (b a))
                =
                  Matrix.toEuclideanLin
                    (sr1Update
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t)))
                    (Matrix.toEuclideanLin A (b a)) := by
                      simp [sr1WindowFold]
            _ =
                Matrix.toEuclideanLin
                  (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                  (Matrix.toEuclideanLin A (b a)) := by
                    rw [sr1Update_eq_self_of_exactSecant _ _ _ hsec']
            _ = b a := by
                  simpa [hfresh] using hsec
        · have hden' :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (u t)) ≠ 0 := by
            simpa [hb a, hfresh] using hden
          -- Otherwise the fresh selected stage is a genuine SR1 jump, so the update enforces the
          -- new exact secant equation on that selected vector.
          calc
            Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
                (Matrix.toEuclideanLin A (b a))
                =
                  Matrix.toEuclideanLin
                    (sr1Update
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t)))
                    (Matrix.toEuclideanLin A (b a)) := by
                      simp [sr1WindowFold]
            _ = u t := by
                  simpa [hb a, hfresh] using
                    sr1Update_toEuclideanLin_apply
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t))
                      hden'
            _ = b a := by simpa [hb a, hfresh]
      · have hprev : (ρ a : ℕ) < t := by
          exact lt_of_le_of_ne (Nat.le_of_lt_succ ha) hfresh
        have hprefix :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (b a)) = b a :=
          ih (Nat.le_of_succ_le ht) a hprev
        have hFoldSymm :
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t).IsSymm := by
          -- Every frozen prefix stays symmetric because the seed matrix is symmetric.
          exact sr1WindowFold_isSymm hH0 t
        have horth :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (b a)) = 0 := by
          -- Once one selected vector is exact for the current frozen prefix, the next frozen
          -- residual is orthogonal to it and the update preserves that exactness.
          simpa using
            (frozenSecantResidual_dotProduct_eq_zero
              (A := A)
              (H := sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (s := u t)
              (t := b a)
              hA
              hFoldSymm
              hprefix)
        calc
          Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
              (Matrix.toEuclideanLin A (b a))
              =
                Matrix.toEuclideanLin
                  (sr1Update
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (u t)
                    (Matrix.toEuclideanLin A (u t)))
                  (Matrix.toEuclideanLin A (b a)) := by
                    simp [sr1WindowFold]
          _ =
              Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (b a)) := by
                  rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
          _ = b a := hprefix

/-- Helper for Chapter05 Theorem 5.1.3: to propagate exactness up to a partial time `t`, it is
enough to know the frozen stage split only for selected indices already activated before `t`. -/
theorem selectedFrozenPrefixExact_partial_of_stageSplit
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hb : ∀ a : Fin n, b a = u (ρ a)) :
    ∀ {t : ℕ}, t ≤ m →
      (∀ a : Fin n, (ρ a : ℕ) < t →
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
            (Matrix.toEuclideanLin A (b a)) = b a ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
              (Matrix.toEuclideanLin A (b a))
              (b a))
            (Matrix.toEuclideanLin A (b a)) ≠ 0) →
      ∀ a : Fin n, (ρ a : ℕ) < t →
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a)) = b a := by
  intro t ht
  induction t with
  | zero =>
      intro _hstage a ha
      exact (Nat.not_lt_zero _ ha).elim
  | succ t ih =>
      intro hstage a ha
      by_cases hfresh : (ρ a : ℕ) = t
      · have hstageFresh :
          Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
              (Matrix.toEuclideanLin A (b a)) = b a ∨
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
                (Matrix.toEuclideanLin A (b a))
                (b a))
              (Matrix.toEuclideanLin A (b a)) ≠ 0 := by
          -- The fresh activated vector sits exactly at the current frontier, so the partial
          -- stage hypothesis already provides the needed split at time `ρ a = t`.
          exact hstage a <| by simpa [hfresh] using ha
        rcases hstageFresh with hsec | hden
        · have hsec' :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (u t)) = u t := by
            simpa [hb a, hfresh] using hsec
          -- In the exact fresh branch the frozen SR1 update is a no-op on the new selected
          -- vector, so the next prefix remains exact there.
          calc
            Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
                (Matrix.toEuclideanLin A (b a))
                =
                  Matrix.toEuclideanLin
                    (sr1Update
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t)))
                    (Matrix.toEuclideanLin A (b a)) := by
                      simp [sr1WindowFold]
            _ =
                Matrix.toEuclideanLin
                  (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                  (Matrix.toEuclideanLin A (b a)) := by
                    rw [sr1Update_eq_self_of_exactSecant _ _ _ hsec']
            _ = b a := by
                  simpa [hfresh] using hsec
        · have hden' :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (u t)) ≠ 0 := by
            simpa [hb a, hfresh] using hden
          -- In the nonzero fresh branch the frozen SR1 update enforces the exact secant
          -- equation on the newly activated selected vector.
          calc
            Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
                (Matrix.toEuclideanLin A (b a))
                =
                  Matrix.toEuclideanLin
                    (sr1Update
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t)))
                    (Matrix.toEuclideanLin A (b a)) := by
                      simp [sr1WindowFold]
            _ = u t := by
                  simpa [hb a, hfresh] using
                    sr1Update_toEuclideanLin_apply
                      (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                      (u t)
                      (Matrix.toEuclideanLin A (u t))
                      hden'
            _ = b a := by simpa [hb a, hfresh]
      · have hprev : (ρ a : ℕ) < t := by
          exact lt_of_le_of_ne (Nat.le_of_lt_succ ha) hfresh
        have hprefix :
            Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (b a)) = b a :=
          ih
            (Nat.le_of_succ_le ht)
            (fun a ha' ↦ hstage a (Nat.lt_trans ha' (Nat.lt_succ_self t)))
            a
            hprev
        have hFoldSymm :
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t).IsSymm := by
          -- Symmetry of every frozen prefix is the only structural input needed in the old
          -- activated branch.
          exact sr1WindowFold_isSymm hH0 t
        have horth :
            dotProduct
              (sr1Residual
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (u t))
                (u t))
              (Matrix.toEuclideanLin A (b a)) = 0 := by
          -- Once an older selected vector is already exact for the current frozen prefix, the
          -- next frozen residual is orthogonal to it and the update preserves exactness.
          simpa using
            (frozenSecantResidual_dotProduct_eq_zero
              (A := A)
              (H := sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (s := u t)
              (t := b a)
              hA
              hFoldSymm
              hprefix)
        calc
          Matrix.toEuclideanLin
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
              (Matrix.toEuclideanLin A (b a))
              =
                Matrix.toEuclideanLin
                  (sr1Update
                    (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                    (u t)
                    (Matrix.toEuclideanLin A (u t)))
                  (Matrix.toEuclideanLin A (b a)) := by
                    simp [sr1WindowFold]
          _ =
              Matrix.toEuclideanLin
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (Matrix.toEuclideanLin A (b a)) := by
                  rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
          _ = b a := hprefix

/-- Helper for Chapter05 Theorem 5.1.3: the frozen SR1 skip rule already supplies the selected
stage split needed to propagate exactness on every activated selected basis vector. -/
theorem selectedFrozenPrefixExact_onActivatedBasis
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ} {r : ℝ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm) (hr : 0 < r)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hskip :
      ∀ j : ℕ, j < m →
        SR1SkippingRuleHolds
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
          (u j)
          (Matrix.toEuclideanLin A (u j))
          r) :
    ∀ {t : ℕ}, t ≤ m → ∀ a : Fin n, (ρ a : ℕ) < t →
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
        (Matrix.toEuclideanLin A (b a)) = b a := by
  refine selectedFrozenPrefixExact_onActivatedBasis_of_stageSplit hA hH0 hb ?_
  intro a
  by_cases hdenom :
      dotProduct
        (sr1Residual
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
          (Matrix.toEuclideanLin A (b a))
          (b a))
        (Matrix.toEuclideanLin A (b a)) = 0
  · left
    have hExact :
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
          (Matrix.toEuclideanLin A (u (ρ a))) = u (ρ a) := by
      -- A zero frozen denominator together with the frozen skip rule resets the selected stage to
      -- the exact secant equation immediately.
      exact
        exactSecant_of_exactSkipRule_zeroDenominator
          hA_unit
          hr
          (hskip (ρ a) (ρ a).2)
          (by simpa [hb a] using hdenom)
    simpa [hb a] using hExact
  · right
    exact hdenom

/-- Helper for Chapter05 Theorem 5.1.3: once the frozen endpoint is known and the composed error
is controlled on the selected basis, the remaining endpoint estimate is a direct operator-norm
assembly. -/
theorem endpointError_le_of_basisAction
    {m : ℕ} {A Wv Wf : MatrixN}
    (hA_unit : IsUnit A)
    (b : Module.Basis (Fin n) ℝ Point)
    {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : Fin n, ‖Matrix.toEuclideanLin ((Wv - Wf) * A) (b a)‖ ≤ η)
    (hEndpoint : Wf = A⁻¹) :
    ‖Wv - A⁻¹‖ ≤ (C * η) * ‖A⁻¹‖ := by
  letI := hA_unit.invertible
  have hComposed :
      ‖(Wv - Wf) * A‖ ≤ C * η := by
    -- First upgrade the basis-wise bound on the composed error to an operator-norm bound.
    exact selectedBasisAction_to_composedOpNorm b hC hη hrepr himage
  let Tv : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Wv - Wf))
  let Tcomp : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) ((Wv - Wf) * A))
  let Tinv : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) A⁻¹)
  have hfactor :
      Tv = Tcomp.comp Tinv := by
    -- Rewrite the raw endpoint error as the composed error followed by one application of
    -- `A⁻¹`, so the final norm bound only pays one extra factor of `‖A⁻¹‖`.
    ext z i
    simp [Tv, Tcomp, Tinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.mul_assoc]
  have hOp :
      ‖Wv - Wf‖ ≤ ‖(Wv - Wf) * A‖ * ‖A⁻¹‖ := by
    calc
      ‖Wv - Wf‖ = ‖Tv‖ := by
            simpa [Tv] using (Matrix.l2_opNorm_toEuclideanCLM (Wv - Wf)).symm
      _ = ‖Tcomp.comp Tinv‖ := by rw [hfactor]
      _ ≤ ‖Tcomp‖ * ‖Tinv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(Wv - Wf) * A‖ * ‖A⁻¹‖ := by
            rw [show ‖Tcomp‖ = ‖(Wv - Wf) * A‖ by
                  simpa [Tcomp] using Matrix.l2_opNorm_toEuclideanCLM ((Wv - Wf) * A)]
            rw [show ‖Tinv‖ = ‖A⁻¹‖ by
                  simpa [Tinv] using Matrix.l2_opNorm_toEuclideanCLM (A⁻¹)]
      _ = ‖(Wv - Wf) * A‖ * ‖A⁻¹‖ := rfl
  calc
    ‖Wv - A⁻¹‖ = ‖Wv - Wf‖ := by simp [hEndpoint]
    _ ≤ ‖(Wv - Wf) * A‖ * ‖A⁻¹‖ := hOp
    _ ≤ (C * η) * ‖A⁻¹‖ := by
          gcongr
    _ = (C * η) * ‖A⁻¹‖ := rfl

/-- Helper for Chapter05 Theorem 5.1.3: if every selected frozen activation stage satisfies the
exact-or-nonzero split, then the frozen SR1 endpoint is already the inverse `A⁻¹`. -/
theorem selectedFrozenEndpoint_eq_limitInverse_of_stageSplit
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hstage :
      ∀ a : Fin n,
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
            (Matrix.toEuclideanLin A (b a)) = b a ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a))
              (Matrix.toEuclideanLin A (b a))
              (b a))
            (Matrix.toEuclideanLin A (b a)) ≠ 0) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  let F : MatrixN := sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m
  have hExactBasis :
      ∀ a : Fin n, Matrix.toEuclideanLin F (Matrix.toEuclideanLin A (b a)) = b a := by
    intro a
    -- By the endpoint time `m`, every selected activation has already happened, so the propagated
    -- frozen exactness theorem applies to each chosen basis vector.
    simpa [F] using
      selectedFrozenPrefixExact_onActivatedBasis_of_stageSplit
        (A := A)
        (H0 := H0)
        (u := u)
        (m := m)
        (ρ := ρ)
        (b := b)
        hA
        hH0
        hb
        hstage
        (t := m)
        le_rfl
        a
        (ρ a).2
  let T : Point →ₗ[ℝ] Point := (Matrix.toEuclideanLin F).comp (Matrix.toEuclideanLin A)
  have hTbasis : ∀ a : Fin n, T (b a) = b a := by
    intro a
    -- Package the endpoint action as one linear map that is already known on the basis `b`.
    simpa [T] using hExactBasis a
  have hTall : ∀ z : Point, T z = z := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range fun a : Fin n ↦ b a) := by
      -- The selected family `b` is a basis, so its span is all of `Point`.
      simpa [b.span_eq] using (show z ∈ (⊤ : Submodule ℝ Point) by simp)
    simpa [T] using
      linearMap_eqOn_span_of_eqOn_range T (fun a : Fin n ↦ b a) hTbasis hz
  have hmul : F * A = 1 := by
    -- Once the composed endpoint acts as the identity on every vector, the matrix product is `1`.
    apply Matrix.toEuclideanLin.injective
    ext z i
    exact congrArg (fun w : Point ↦ w i) <| by
      simpa [F, T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hTall z
  letI := hA_unit.invertible
  -- Cancel the frozen Hessian on the right exactly once to identify the frozen endpoint.
  change F = A⁻¹
  calc
    F = F * 1 := by simp
    _ = F * (A * A⁻¹) := by rw [Matrix.mul_inv_of_invertible]
    _ = (F * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * A⁻¹ := by rw [hmul]
    _ = A⁻¹ := by simp

/-- Helper for Chapter05 Theorem 5.1.3: exactness of the frozen endpoint on the selected basis is
already enough to identify that endpoint with `A⁻¹`.
Route correction: the endpoint consumer should use the current-prefix exactness package at
`t = m`, not reopen the older activation-time stage-split payload. -/
theorem selectedFrozenEndpoint_eq_limitInverse_of_currentPrefixExact
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA_unit : IsUnit A)
    (hExactBasis :
      ∀ a : Fin n,
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m)
            (Matrix.toEuclideanLin A (b a)) = b a) :
    sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹ := by
  let F : MatrixN := sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m
  let T : Point →ₗ[ℝ] Point := (Matrix.toEuclideanLin F).comp (Matrix.toEuclideanLin A)
  have hTbasis : ∀ a : Fin n, T (b a) = b a := by
    intro a
    -- Package the endpoint action as one composed linear map that is already exact on the basis.
    simpa [F, T] using hExactBasis a
  have hTall : ∀ z : Point, T z = z := by
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range fun a : Fin n ↦ b a) := by
      -- The selected family `b` is a basis, so its span is all of `Point`.
      simpa [b.span_eq] using (show z ∈ (⊤ : Submodule ℝ Point) by simp)
    simpa [T] using
      linearMap_eqOn_span_of_eqOn_range T (fun a : Fin n ↦ b a) hTbasis hz
  have hmul : F * A = 1 := by
    -- Compare the endpoint product with the identity on every selected basis vector.
    apply Matrix.toEuclideanLin.injective
    ext z i
    exact congrArg (fun w : Point ↦ w i) <| by
      simpa [F, T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hTall z
  letI := hA_unit.invertible
  -- Cancel the frozen Hessian on the right exactly once to identify the frozen endpoint.
  change F = A⁻¹
  calc
    F = F * 1 := by simp
    _ = F * (A * A⁻¹) := by rw [Matrix.mul_inv_of_invertible]
    _ = (F * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * A⁻¹ := by rw [hmul]
    _ = A⁻¹ := by simp

/-- Helper for Chapter05 Theorem 5.1.3: the fresh selected-stage composed error is exactly the
difference between the actual and frozen SR1 updates evaluated on the frozen secant `A u`.
This normal form is the starting point for the remaining fresh-activation transport estimate. -/
lemma sr1Update_sameBaseDiff_apply_freshSecant
    {A H : MatrixN} {u v : Point} :
    Matrix.toEuclideanLin
        (((sr1Update H u v - sr1Update H u (Matrix.toEuclideanLin A u)) * A))
        u =
      Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A u) -
        Matrix.toEuclideanLin
          (sr1Update H u (Matrix.toEuclideanLin A u))
          (Matrix.toEuclideanLin A u) := by
  -- Push the right multiplication by `A` down to the vector `u`, then compare the two update
  -- actions term-by-term before any norm estimate is taken.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, sub_eq_add_neg,
    add_assoc]

/-- Helper for Chapter05 Theorem 5.1.3: in the nonzero frozen-denominator branch, the same-base
fresh selected-stage difference reduces to the actual SR1 action error on `A u`. -/
lemma sr1Update_sameBaseDiff_apply_freshSecant_of_nonzero
    {A H : MatrixN} {u v : Point}
    (hden :
      dotProduct
        (sr1Residual H (Matrix.toEuclideanLin A u) u)
        (Matrix.toEuclideanLin A u) ≠ 0) :
    Matrix.toEuclideanLin
        (((sr1Update H u v - sr1Update H u (Matrix.toEuclideanLin A u)) * A))
        u =
      Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A u) - u := by
  -- Once the frozen stage is a genuine SR1 jump, its update is exact on `A u`, so only the
  -- actual update error remains.
  rw [sr1Update_sameBaseDiff_apply_freshSecant]
  rw [sr1Update_toEuclideanLin_apply H u (Matrix.toEuclideanLin A u) hden]

/-- Helper for Theorem 5 1 3: when the actual stage is already exact on the actual secant `v`,
the same-base fresh selected-stage difference reduces to comparing the current prefix action on
`A u` against the frozen same-base update action on `A u`. -/
lemma sr1Update_sameBaseDiff_apply_freshSecant_of_exactActual
    {A H : MatrixN} {u v : Point}
    (hactual : Matrix.toEuclideanLin H v = u) :
    Matrix.toEuclideanLin
        (((sr1Update H u v - sr1Update H u (Matrix.toEuclideanLin A u)) * A))
        u =
      Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u) -
        Matrix.toEuclideanLin
          (sr1Update H u (Matrix.toEuclideanLin A u))
          (Matrix.toEuclideanLin A u) := by
  -- The actual exact-secant branch makes the actual SR1 update a literal no-op.
  rw [sr1Update_sameBaseDiff_apply_freshSecant]
  rw [sr1Update_eq_self_of_exactSecant H u v hactual]

/-- Helper for Theorem 5 1 3: when the actual stage is already exact on `v` and the frozen
same-base denominator is nonzero, the fresh selected-stage composed difference is exactly the
current prefix action on the secant defect `A u - v`. This isolates the remaining hard branch in
the endpoint transport proof. -/
lemma sr1Update_sameBaseDiff_apply_freshSecant_of_exactActual_nonzeroFrozen
    {A H : MatrixN} {u v : Point}
    (hactual : Matrix.toEuclideanLin H v = u)
    (hfrozen :
      dotProduct
        (sr1Residual H (Matrix.toEuclideanLin A u) u)
        (Matrix.toEuclideanLin A u) ≠ 0) :
    Matrix.toEuclideanLin
        (((sr1Update H u v - sr1Update H u (Matrix.toEuclideanLin A u)) * A))
        u =
      Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u - v) := by
  -- Rewrite the actual update to a literal no-op, then use the nonzero frozen denominator
  -- to collapse the frozen update action on `A u`.
  rw [sr1Update_sameBaseDiff_apply_freshSecant_of_exactActual
    (A := A) (H := H) (u := u) (v := v) hactual]
  rw [sr1Update_toEuclideanLin_apply H u (Matrix.toEuclideanLin A u) hfrozen]
  calc
    Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u) - u
        = Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u) - Matrix.toEuclideanLin H v := by
            rw [hactual]
    _ = Matrix.toEuclideanLin H (Matrix.toEuclideanLin A u - v) := by
          simp

/-- Helper for Chapter05 Theorem 5.1.3: once the actual SR1 update is exact on the actual
secant `v`, the fresh selected-stage error on the frozen secant `A u` is controlled by the
operator norm of that update times the secant defect. -/
lemma sr1Update_freshSecant_error_le_of_opNorm
    {A H : MatrixN} {u v : Point}
    (hden :
      dotProduct
        (sr1Residual H v u)
        v ≠ 0) :
    ‖Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A u) - u‖ ≤
      ‖sr1Update H u v‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (sr1Update H u v))
  have hTv : T v = u := by
    -- The actual SR1 update is exact on the actual secant `v`.
    change Matrix.toEuclideanLin (sr1Update H u v) v = u
    exact sr1Update_toEuclideanLin_apply H u v hden
  have hsplit :
      T (Matrix.toEuclideanLin A u) - u =
        T (Matrix.toEuclideanLin A u - v) := by
    -- Rewrite the fresh-stage error as the update applied to the secant defect alone.
    calc
      T (Matrix.toEuclideanLin A u) - u = T (Matrix.toEuclideanLin A u) - T v := by
            rw [hTv]
      _ = T (Matrix.toEuclideanLin A u - v) := by
            simp
  calc
    ‖Matrix.toEuclideanLin (sr1Update H u v) (Matrix.toEuclideanLin A u) - u‖
        = ‖T (Matrix.toEuclideanLin A u) - u‖ := by
            simpa [T, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    _ = ‖T (Matrix.toEuclideanLin A u - v)‖ := by
          rw [hsplit]
    _ ≤ ‖T‖ * ‖Matrix.toEuclideanLin A u - v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖sr1Update H u v‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
          rw [show ‖T‖ = ‖sr1Update H u v‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM (sr1Update H u v)]
          rw [norm_sub_rev]

/-- Helper for Chapter05 Theorem 5.1.3: in the nonzero frozen-denominator branch, the composed
fresh selected-stage difference is bounded by the actual update norm times the secant defect. -/
lemma sr1Update_sameBaseDiff_apply_freshSecant_le_of_opNorm
    {A H : MatrixN} {u v : Point}
    (hdenFrozen :
      dotProduct
        (sr1Residual H (Matrix.toEuclideanLin A u) u)
        (Matrix.toEuclideanLin A u) ≠ 0)
    (hdenActual :
      dotProduct
        (sr1Residual H v u)
        v ≠ 0) :
    ‖Matrix.toEuclideanLin
        (((sr1Update H u v - sr1Update H u (Matrix.toEuclideanLin A u)) * A))
        u‖ ≤
      ‖sr1Update H u v‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
  -- Reduce the composed difference to the actual fresh-stage error on `A u`.
  rw [sr1Update_sameBaseDiff_apply_freshSecant_of_nonzero
    (A := A) (H := H) (u := u) (v := v) hdenFrozen]
  exact
    sr1Update_freshSecant_error_le_of_opNorm
      (A := A) (H := H) (u := u) (v := v) hdenActual

/-- Helper for Theorem 5 1 3: the next actual SR1 matrix is exact on the actual secant as soon
as the current stage is already exact or has nonzero denominator. This packages the two actual
selected-stage branches into one stable conclusion used by the fresh-step transport. -/
lemma sr1Update_apply_actualSecant_of_exact_or_nonzero
    {H : MatrixN} {u v : Point}
    (hstage :
      Matrix.toEuclideanLin H v = u ∨
        dotProduct (sr1Residual H v u) v ≠ 0) :
    Matrix.toEuclideanLin (sr1Update H u v) v = u := by
  rcases hstage with hactual | hden
  · -- In the exact branch the actual SR1 update is a literal no-op.
    rw [sr1Update_eq_self_of_exactSecant H u v hactual]
    exact hactual
  · -- In the nonzero branch the actual SR1 update enforces the fresh secant equation.
    exact sr1Update_toEuclideanLin_apply H u v hden

/-- Helper for Theorem 5 1 3: once the next actual matrix is exact on the actual secant `v` and
the next frozen matrix is exact on the frozen secant `A u`, the fresh composed error is exactly
the next actual matrix applied to the secant defect `A u - v`. -/
lemma freshSelectedComposedError_eq_of_nextExact
    {A WvNext WfNext : MatrixN} {u v : Point}
    (hactualNext : Matrix.toEuclideanLin WvNext v = u)
    (hfrozenNext :
      Matrix.toEuclideanLin WfNext (Matrix.toEuclideanLin A u) = u) :
    Matrix.toEuclideanLin (((WvNext - WfNext) * A)) u =
      Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u - v) := by
  -- Push the right multiplication by `A` down to `u`, then use the exact secant equations on the
  -- next actual and frozen matrices to isolate the transported defect `A u - v`.
  calc
    Matrix.toEuclideanLin (((WvNext - WfNext) * A)) u
        = Matrix.toEuclideanLin (WvNext - WfNext) (Matrix.toEuclideanLin A u) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ =
        Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u) -
          Matrix.toEuclideanLin WfNext (Matrix.toEuclideanLin A u) := by
            simp
    _ = Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u) - u := by
          rw [hfrozenNext]
    _ = Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u) -
          Matrix.toEuclideanLin WvNext v := by
            rw [hactualNext]
    _ = Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u - v) := by
          simp

/-- Helper for Theorem 5 1 3: after both next-stage exactness facts are available, the fresh
selected composed error is bounded by the next actual operator norm times the secant defect. -/
lemma freshSelectedComposedError_le_of_nextExact
    {A WvNext WfNext : MatrixN} {u v : Point}
    (hactualNext : Matrix.toEuclideanLin WvNext v = u)
    (hfrozenNext :
      Matrix.toEuclideanLin WfNext (Matrix.toEuclideanLin A u) = u) :
    ‖Matrix.toEuclideanLin (((WvNext - WfNext) * A)) u‖ ≤
      ‖WvNext‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) WvNext)
  -- Rewrite the fresh composed error to the secant defect, then use the operator norm of the
  -- next actual matrix on that defect.
  rw [freshSelectedComposedError_eq_of_nextExact
    (A := A) (WvNext := WvNext) (WfNext := WfNext) (u := u) (v := v)
    hactualNext hfrozenNext]
  calc
    ‖Matrix.toEuclideanLin WvNext (Matrix.toEuclideanLin A u - v)‖
        = ‖T (Matrix.toEuclideanLin A u - v)‖ := by
            simpa [T] using
              (congrArg (fun f : Point →ₗ[ℝ] Point ↦ ‖f (Matrix.toEuclideanLin A u - v)‖)
                (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin WvNext)).symm
    _ ≤ ‖T‖ * ‖Matrix.toEuclideanLin A u - v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖WvNext‖ * ‖v - Matrix.toEuclideanLin A u‖ := by
          rw [show ‖T‖ = ‖WvNext‖ by
            simpa [T] using Matrix.l2_opNorm_toEuclideanCLM WvNext]
          rw [norm_sub_rev]

/-- Helper for Chapter05 Theorem 5.1.3: every selected window step has unit norm, because a
basis vector cannot come from the zero branch of the normalized-window hypothesis. -/
lemma selectedBasis_stepNorm_eq_one
    {m : ℕ} {u : ℕ → Point} {ρ : Fin n → Fin m}
    {b : Module.Basis (Fin n) ℝ Point}
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hNormalizedWindow : ∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1) :
    ∀ a : Fin n, ‖u (ρ a)‖ = 1 := by
  intro a
  rcases hNormalizedWindow (ρ a) with hu0 | hu1
  · -- A selected basis vector cannot be the zero vector, so only the unit-norm branch survives.
    have hb0 : b a = 0 := by simpa [hb a] using hu0
    exact False.elim <| b.ne_zero a hb0
  · exact hu1

/-- Helper for Chapter05 Theorem 5.1.3: the actual SR1 prefix at each selected activation time
already satisfies the exact-secant-or-nonzero alternative provided by the small-defect stage
lemma. -/
lemma selectedActualStage_exactSecantOrNonzero_of_smallDefect
    {A : MatrixN} {m : ℕ} {δ r : ℝ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hStageActual :
      ∀ {H : MatrixN} {u v : Point} {r : ℝ},
        0 < r →
        (u = 0 ∨ ‖u‖ = 1) →
        (u = 0 → v = 0) →
        ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
        SR1SkippingRuleHolds H u v r →
        Matrix.toEuclideanLin H v = u ∨
          dotProduct (sr1Residual H v u) v ≠ 0)
    (hr : 0 < r)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hSelectedUnit : ∀ a : Fin n, ‖u (ρ a)‖ = 1)
    (hZeroStages : ∀ i : Fin m, u i = 0 → v i = 0)
    (hskipWindow : ∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold H0 u v j) (u j) (v j) r)
    (hDefectStage : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) :
    ∀ a : Fin n,
      Matrix.toEuclideanLin
          (sr1WindowFold H0 u v (ρ a))
          (v (ρ a)) = b a ∨
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u v (ρ a))
            (v (ρ a))
            (b a))
          (v (ρ a)) ≠ 0 := by
  intro a
  -- Apply the stage lemma at the selected activation time `t = ρ a`.
  simpa [hb a] using
    hStageActual
      (H := sr1WindowFold H0 u v (ρ a))
      (u := u (ρ a))
      (v := v (ρ a))
      (r := r)
      hr
      (Or.inr (hSelectedUnit a))
      (hZeroStages (ρ a))
      (hDefectStage (ρ a))
      (hskipWindow (ρ a) (ρ a).2)

/-- Helper for Chapter05 Theorem 5.1.3: the stagewise zero-or-positive-secants dichotomy
specializes directly to every index of the SR1 window. This keeps the zero-stage branch explicit
instead of incorrectly pretending that every stage enjoys a positive secant lower bound. -/
lemma windowStageZeroOrSecantLower_of_smallDefect
    {A : MatrixN} {m : ℕ} {c δ : ℝ} {u v : ℕ → Point}
    (hSecantLower :
      ∀ {u v : Point},
        (u = 0 ∨ ‖u‖ = 1) →
        (u = 0 → v = 0) →
        ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
        (u = 0 ∧ v = 0 ∧ Matrix.toEuclideanLin A u = 0) ∨
          (c ≤ ‖v‖ ∧ c ≤ ‖Matrix.toEuclideanLin A u‖))
    (hNormalizedWindow : ∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1)
    (hZeroStages : ∀ i : Fin m, u i = 0 → v i = 0)
    (hDefectStage : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) :
    ∀ i : Fin m,
      (u i = 0 ∧ v i = 0 ∧ Matrix.toEuclideanLin A (u i) = 0) ∨
        (c ≤ ‖v i‖ ∧ c ≤ ‖Matrix.toEuclideanLin A (u i)‖) := by
  intro i
  -- This is exactly the stage theorem applied to the current window index.
  exact
    hSecantLower
      (u := u i)
      (v := v i)
      (hNormalizedWindow i)
      (hZeroStages i)
      (hDefectStage i)

/-- Helper for Chapter05 Theorem 5.1.3: the quantitative secant lower bound specializes cleanly
to the selected activation times once the selected steps are known to have unit norm. -/
lemma selectedStageSecantLower_of_smallDefect
    {A : MatrixN} {m : ℕ} {c δ : ℝ} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hSecantLower :
      ∀ {u v : Point},
        (u = 0 ∨ ‖u‖ = 1) →
        (u = 0 → v = 0) →
        ‖v - Matrix.toEuclideanLin A u‖ ≤ δ →
        (u = 0 ∧ v = 0 ∧ Matrix.toEuclideanLin A u = 0) ∨
          (c ≤ ‖v‖ ∧ c ≤ ‖Matrix.toEuclideanLin A u‖))
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hSelectedUnit : ∀ a : Fin n, ‖u (ρ a)‖ = 1)
    (hZeroStages : ∀ i : Fin m, u i = 0 → v i = 0)
    (hDefectStage : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) :
    ∀ a : Fin n,
      c ≤ ‖v (ρ a)‖ ∧ c ≤ ‖Matrix.toEuclideanLin A (b a)‖ := by
  intro a
  rcases hSecantLower
      (u := u (ρ a))
      (v := v (ρ a))
      (Or.inr (hSelectedUnit a))
      (hZeroStages (ρ a))
      (hDefectStage (ρ a)) with
    hzero | hlower
  · -- The selected step cannot hit the zero branch because basis vectors are nonzero.
    rcases hzero with ⟨hu0, _hv0, _hAu0⟩
    have hb0 : b a = 0 := by simpa [hb a] using hu0
    exact False.elim <| b.ne_zero a hb0
  · simpa [hb a] using hlower

/-- Helper for Theorem 5 1 3: once the frozen endpoint is identified with `A⁻¹` and the
actual-to-frozen endpoint error is controlled in the composed operator norm, the requested
selected-basis action bound is immediate. -/
theorem selectedBasisEndpointAction_of_frozenEndpoint_and_composedBound
    {A : MatrixN} {m : ℕ} {δ L : ℝ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hδ_nonneg : 0 ≤ δ)
    (hL_nonneg : 0 ≤ L)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hStepBound : ∀ i : Fin m, ‖u i‖ ≤ 1)
    (hFrozenEndpoint :
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹)
    (hComposed :
      ‖((sr1WindowFold H0 u v m -
            sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m) * A)‖ ≤
        L * δ) :
    ∀ a : Fin n,
      ‖Matrix.toEuclideanLin
          (((sr1WindowFold H0 u v m - A⁻¹) * A))
          (b a)‖ ≤
        L * δ := by
  -- Rewrite the endpoint against the frozen window first, then use the composed operator-norm
  -- control to recover the basis-action estimate on the selected vectors.
  have hBasis :=
    selectedBasisAction_le_of_composedOpNorm
      (m := m)
      (A := A)
      (M := sr1WindowFold H0 u v m -
        sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m)
      (u := u)
      (ρ := ρ)
      (b := b)
      (η := L * δ)
      (by positivity)
      hb
      hStepBound
      hComposed
  intro a
  -- The remaining rewrite is only the identification of the frozen endpoint with `A⁻¹`.
  simpa [hFrozenEndpoint] using hBasis a

/-- Helper for Theorem 5 1 3: once the frozen endpoint is identified with `A⁻¹`, a basiswise
bound for the composed actual-to-frozen endpoint error rewrites directly to the desired
selected-basis action estimate against `A⁻¹`. -/
theorem selectedBasisEndpointAction_of_frozenEndpoint_and_selectedBound
    {A : MatrixN} {m : ℕ} {δ L : ℝ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hFrozenEndpoint :
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹)
    (hSelectedBound :
      ∀ a : Fin n,
        ‖Matrix.toEuclideanLin
            (((sr1WindowFold H0 u v m -
                  sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m) * A))
            (b a)‖ ≤
          L * δ) :
    ∀ a : Fin n,
      ‖Matrix.toEuclideanLin
          (((sr1WindowFold H0 u v m - A⁻¹) * A))
          (b a)‖ ≤
        L * δ := by
  intro a
  -- Rewrite the frozen endpoint only at the last step so the selected-basis estimate stays in
  -- the same composed-error normal form throughout the transport argument.
  simpa [hFrozenEndpoint] using hSelectedBound a

/-- Helper for Theorem 5 1 3: prefix-wise frozen skip data already imply exactness on every
selected basis vector whose activation time lies strictly before the current prefix length. -/
lemma selectedFrozenPrefixExact_partial_of_skip
    {A H0 : MatrixN} {u : ℕ → Point} {m : ℕ} {r : ℝ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {t : ℕ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hH0 : H0.IsSymm) (hr : 0 < r)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (ht : t ≤ m)
    (hskipPrefix :
      ∀ j : ℕ, j < t →
        SR1SkippingRuleHolds
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
          (u j)
          (Matrix.toEuclideanLin A (u j))
          r) :
    ∀ a : Fin n, (ρ a : ℕ) < t →
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
        (Matrix.toEuclideanLin A (b a)) = b a := by
  intro a ha
  -- Convert each activated-stage frozen skip rule into the exact-or-nonzero split expected by
  -- the existing partial-prefix exactness theorem.
  refine
    selectedFrozenPrefixExact_partial_of_stageSplit
      (A := A)
      (H0 := H0)
      (u := u)
      (m := m)
      (ρ := ρ)
      (b := b)
      hA
      hH0
      hb
      ht
      ?_
      a
      ha
  intro a' ha'
  by_cases hdenom :
      dotProduct
        (sr1Residual
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a'))
          (Matrix.toEuclideanLin A (b a'))
          (b a'))
        (Matrix.toEuclideanLin A (b a')) = 0
  · -- A vanishing frozen denominator resets the selected stage to exactness immediately.
    have hskipStage :
        SR1SkippingRuleHolds
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (ρ a'))
          (b a')
          (Matrix.toEuclideanLin A (b a'))
          r := by
      simpa [hb a'] using hskipPrefix (ρ a') ha'
    left
    exact
      exactSecant_of_exactSkipRule_zeroDenominator
        hA_unit
        hr
        hskipStage
        (by simpa [hb a'] using hdenom)
  · -- Otherwise the denominator is already nonzero, which is exactly the required alternative.
    right
    exact hdenom

/-- Helper for Theorem 5 1 3: a frozen skip rule at the current stage already forces the next
frozen SR1 update to be exact on the current frozen secant. -/
lemma frozenNextExact_of_skipRule
    {A Wf : MatrixN} {u : Point} {r : ℝ}
    (hA_unit : IsUnit A) (hr : 0 < r)
    (hskip : SR1SkippingRuleHolds Wf u (Matrix.toEuclideanLin A u) r) :
    Matrix.toEuclideanLin
      (sr1Update Wf u (Matrix.toEuclideanLin A u))
      (Matrix.toEuclideanLin A u) = u := by
  by_cases hdenom :
      dotProduct
        (sr1Residual Wf (Matrix.toEuclideanLin A u) u)
        (Matrix.toEuclideanLin A u) = 0
  · -- In the zero-denominator branch, the skip rule collapses to the exact frozen secant
    -- equation before the update.
    have hexact :
        Matrix.toEuclideanLin Wf (Matrix.toEuclideanLin A u) = u := by
      exact exactSecant_of_exactSkipRule_zeroDenominator hA_unit hr hskip hdenom
    rw [sr1Update_eq_self_of_exactSecant Wf u (Matrix.toEuclideanLin A u) hexact]
    exact hexact
  · -- In the nonzero branch, the SR1 update enforces the secant equation directly.
    exact sr1Update_toEuclideanLin_apply Wf u (Matrix.toEuclideanLin A u) hdenom

/-- Helper for Theorem 5 1 3: if the selected window vectors are exactly the basis vectors `b`,
then the whole SR1 window already spans `Point`. This is the ambient span fact available to the
endpoint argument independently of the still-missing fresh selected-stage transport. -/
lemma selectedWindow_span_eq_top_of_basis
    {m : ℕ} {u : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hb : ∀ a : Fin n, b a = u (ρ a)) :
    Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ := by
  apply top_unique
  intro z _hz
  have hzBasis : z ∈ Submodule.span ℝ (Set.range fun a : Fin n ↦ b a) := by
    -- The chosen basis spans all of `Point`, so every vector already lies in its span.
    simpa [b.span_eq] using (show z ∈ (⊤ : Submodule ℝ Point) by simp)
  refine Submodule.span_mono ?_ hzBasis
  intro x hx
  rcases hx with ⟨a, rfl⟩
  -- Each basis vector is one of the selected window vectors by construction.
  exact ⟨ρ a, (hb a).symm⟩

/-- Helper for Chapter05 Theorem 5.1.3: a uniform coordinate bound for the selected basis gives
an explicit positive determinant witness for the selected step matrix. This lets the final proof
reuse the finished determinant-window endpoint theorem instead of reopening the older fresh-stage
transport induction. -/
lemma selectedDetLowerBound_of_reprBound
    {C : ℝ} {m : ℕ} {u : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hC : 0 ≤ C)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hrepr : ∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖) :
    ((Nat.factorial n : ℝ) * (max C 1) ^ n)⁻¹ ≤
      |Matrix.det (fun i j ↦ (u (ρ j)) i)| := by
  let e : Module.Basis (Fin n) ℝ Point := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hEntryBound :
      ∀ i j : Fin n, |b.toMatrix e i j| ≤ max C 1 := by
    intro i j
    -- Bound one matrix entry by the full coordinate `ℓ¹` sum of the standard basis vector `e j`.
    have hsingle :
        ‖b.repr (e j) i‖ ≤ ∑ a : Fin n, ‖b.repr (e j) a‖ := by
      exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (by simp)
    calc
      |b.toMatrix e i j| = ‖b.repr (e j) i‖ := by
            rw [Module.Basis.toMatrix_apply, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin n, ‖b.repr (e j) a‖ := hsingle
      _ ≤ C * ‖e j‖ := hrepr (e j)
      _ = C := by
            simp [e]
      _ ≤ max C 1 := le_max_left _ _
  have hDetRepr :
      |b.det e| ≤ (Nat.factorial n : ℝ) * (max C 1) ^ n := by
    -- Apply the determinant entry bound to the representation matrix of the standard basis in `b`.
    simpa [Module.Basis.det_apply] using
      (Matrix.det_le (A := b.toMatrix e) (abv := AbsoluteValue.abs) hEntryBound)
  have hMulDet : b.det e * e.det b = 1 := by
    -- The two change-of-basis determinants are reciprocal.
    simpa [Module.Basis.det_self] using b.det_mul_det e b
  have hDetRepr_ne : b.det e ≠ 0 := IsUnit.ne_zero (b.isUnit_det e)
  have hAbsInv :
      |e.det b| = |b.det e|⁻¹ := by
    -- Move the reciprocal determinant identity through absolute values once.
    have hAbsMul : |e.det b| * |b.det e| = 1 := by
      simpa [abs_mul, mul_comm] using congrArg abs hMulDet
    have hInv : |b.det e|⁻¹ = |e.det b| := inv_eq_of_mul_eq_one_left <| by
      simpa [mul_comm] using hAbsMul
    exact hInv.symm
  have hCoords :
      e.det b = Matrix.det (fun i j ↦ (u (ρ j)) i) := by
    -- In the Euclidean standard basis, the selected basis columns are the coordinates of `u (ρ j)`.
    rw [Module.Basis.det_apply]
    have hMatrix : e.toMatrix b = fun i j ↦ (u (ρ j)) i := by
      ext i j
      simp [Module.Basis.toMatrix_apply, e, hb]
    rw [hMatrix]
  have hAbsPos : 0 < |b.det e| := abs_pos.mpr hDetRepr_ne
  calc
    ((Nat.factorial n : ℝ) * (max C 1) ^ n)⁻¹ ≤ |b.det e|⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hAbsPos hDetRepr
    _ = |e.det b| := hAbsInv.symm
    _ = |Matrix.det (fun i j ↦ (u (ρ j)) i)| := by rw [hCoords]

/-- Helper for Theorem 5 1 3: once the frozen endpoint is identified with `A⁻¹` and the
selected-basis composed endpoint estimate is available, the public theorem is just a final
rewrite against `A⁻¹`.
Route correction: the expensive theorem-local core is now kept as a local `have` inside the main
proof so the remaining blocker is smaller and no longer sits in a standalone declaration header. -/
lemma selectedEndpointCore_of_smallDefect
    {A : MatrixN} {m : ℕ} {δ L : ℝ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hFrozenEndpoint :
      sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m = A⁻¹)
    (hSelectedBound :
      ∀ a : Fin n,
        ‖Matrix.toEuclideanLin
            (((sr1WindowFold H0 u v m -
                  sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) m) * A))
            (b a)‖ ≤
          L * δ) :
    ∀ a : Fin n,
      ‖Matrix.toEuclideanLin
          (((sr1WindowFold H0 u v m - A⁻¹) * A))
          (b a)‖ ≤
        L * δ := by
  -- This is the final endpoint rewrite only; the genuine transport work is isolated in the local
  -- endpoint data block inside `selectedBasisEndpointAction_of_smallDefect`.
  intro a
  simpa [hFrozenEndpoint] using hSelectedBound a

/-- Helper for Chapter05 Theorem 5.1.3: a selected-basis bound for the composed difference at a
fixed prefix time rewrites directly to the corresponding action difference on the frozen secant
`A (b a)`. This is the normalization step used before the activation-time branch split. -/
lemma selectedCurrentBound_apply_atTime
    {A : MatrixN} {t : ℕ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {η : ℝ}
    (hbound :
      ∀ a : Fin n,
        ‖Matrix.toEuclideanLin
            (((sr1WindowFold H0 u v t -
                  sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t) * A))
            (b a)‖ ≤
          η) :
    ∀ a : Fin n,
      ‖Matrix.toEuclideanLin (sr1WindowFold H0 u v t) (Matrix.toEuclideanLin A (b a)) -
          Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (Matrix.toEuclideanLin A (b a))‖ ≤
        η := by
  intro a
  -- Push the right multiplication by `A` down to the single selected basis vector `b a`, so the
  -- current composed bound is available in the action-difference normal form used at activation.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, sub_eq_add_neg,
    add_assoc] using hbound a

/-- Helper for Theorem 5 1 3: in the fresh selected-stage branch, a nonzero frozen denominator
already forces the next frozen prefix to be exact on the selected frozen secant. This isolates
the easy half of the activation-time exactness split before the remaining zero-denominator
transport. -/
lemma selectedFreshNextExact_of_nonzeroFrozen
    {A : MatrixN} {t : ℕ} {H0 : MatrixN} {u : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {a : Fin n}
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hfresh : (ρ a : ℕ) = t)
    (hdenFrozen :
      dotProduct
        (sr1Residual
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a))
          (b a))
        (Matrix.toEuclideanLin A (b a)) ≠ 0) :
    Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
        (Matrix.toEuclideanLin A (b a)) = b a := by
  -- Rewrite the next frozen prefix as the current frozen SR1 update, then specialize the
  -- generic nonzero-denominator exact-secant equation at the live selected vector.
  calc
    Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
        (Matrix.toEuclideanLin A (b a))
        =
          Matrix.toEuclideanLin
            (sr1Update
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (u t)
              (Matrix.toEuclideanLin A (u t)))
            (Matrix.toEuclideanLin A (b a)) := by
              simp [sr1WindowFold]
  _ = u t := by
        simpa [hb a, hfresh] using
          sr1Update_toEuclideanLin_apply
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (u t)
            (Matrix.toEuclideanLin A (u t))
            (by simpa [hb a, hfresh] using hdenFrozen)
  _ = b a := by simpa [hb a, hfresh]

/-- Helper for Chapter05 Theorem 5.1.3: current-prefix frozen exactness at time `t`, together
with a fresh exact-or-nonzero split at stage `t`, propagates exactness to every selected basis
vector activated before time `t + 1`. -/
lemma selectedFrozenCurrentPrefixExact_succ
    {A H0 : MatrixN} {u : ℕ → Point} {m t : ℕ}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hprefix :
      ∀ a : Fin n, (ρ a : ℕ) < t →
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a)) = b a)
    (hstage :
      ∀ a : Fin n, (ρ a : ℕ) = t →
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (Matrix.toEuclideanLin A (b a)) = b a ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
              (Matrix.toEuclideanLin A (b a))
              (b a))
            (Matrix.toEuclideanLin A (b a)) ≠ 0) :
    ∀ a : Fin n, (ρ a : ℕ) < t + 1 →
      Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
        (Matrix.toEuclideanLin A (b a)) = b a := by
  intro a ha
  by_cases hfresh : (ρ a : ℕ) = t
  · -- At the fresh activation time, the current exact-or-nonzero split closes the next exactness
    -- directly on the newly activated selected vector.
    rcases hstage a hfresh with hsec | hden
    · calc
        Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
            (Matrix.toEuclideanLin A (b a))
            =
              Matrix.toEuclideanLin
                (sr1Update
                  (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                  (u t)
                  (Matrix.toEuclideanLin A (u t)))
                (Matrix.toEuclideanLin A (b a)) := by
                  simp [sr1WindowFold]
      _ =
          Matrix.toEuclideanLin
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (Matrix.toEuclideanLin A (b a)) := by
              rw [sr1Update_eq_self_of_exactSecant _ _ _ (by simpa [hb a, hfresh] using hsec)]
      _ = b a := hsec
    · -- In the nonzero branch the fresh frozen update enforces the new exact secant equation.
      exact
        selectedFreshNextExact_of_nonzeroFrozen
          (A := A)
          (H0 := H0)
          (u := u)
          (ρ := ρ)
          (b := b)
          (a := a)
          hb
          hfresh
          hden
  · have hprev : (ρ a : ℕ) < t := by
      exact lt_of_le_of_ne (Nat.le_of_lt_succ ha) hfresh
    have hprefix' :
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a)) = b a :=
      hprefix a hprev
    have hFoldSymm :
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t).IsSymm := by
      -- Every frozen prefix stays symmetric because the seed matrix is symmetric.
      exact sr1WindowFold_isSymm hH0 t
    have horth :
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (Matrix.toEuclideanLin A (u t))
            (u t))
          (Matrix.toEuclideanLin A (b a)) = 0 := by
      -- Once an older selected vector is already exact for the current frozen prefix, the next
      -- frozen residual is orthogonal to it, so the update preserves that exactness.
      simpa using
        (frozenSecantResidual_dotProduct_eq_zero
          (A := A)
          (H := sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (s := u t)
          (t := b a)
          hA
          hFoldSymm
          hprefix')
    calc
      Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
          (Matrix.toEuclideanLin A (b a))
          =
            Matrix.toEuclideanLin
              (sr1Update
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (u t)
                (Matrix.toEuclideanLin A (u t)))
              (Matrix.toEuclideanLin A (b a)) := by
                simp [sr1WindowFold]
    _ =
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a)) := by
            rw [sr1Update_apply_of_residual_orthogonal _ _ _ _ horth]
    _ = b a := hprefix'

/-- Helper for Theorem 5 1 3: at a fresh selected activation time, the next actual SR1 prefix is
exact on the actual secant as soon as the current actual stage satisfies the standard
exact-or-nonzero split. This packages the easy actual-data half of the activation-time branch
before the remaining actual-to-frozen transport. -/
lemma selectedFreshActualNextExact_of_stageSplit
    {t : ℕ} {H0 : MatrixN} {u v : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {a : Fin n}
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hfresh : (ρ a : ℕ) = t)
    (hstage :
      Matrix.toEuclideanLin
          (sr1WindowFold H0 u v (ρ a))
          (v (ρ a)) = b a ∨
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u v (ρ a))
            (v (ρ a))
            (b a))
          (v (ρ a)) ≠ 0) :
    Matrix.toEuclideanLin
        (sr1WindowFold H0 u v (t + 1))
        (v t) = b a := by
  -- Rewrite the next actual window as the current SR1 update, then apply the packaged
  -- exact-or-nonzero actual-stage conclusion at the freshly activated selected vector.
  simpa [sr1WindowFold, hb a, hfresh] using
    sr1Update_apply_actualSecant_of_exact_or_nonzero hstage

/-- Helper for Theorem 5 1 3: once a raw frozen stage split is available at the fresh activation
time, the next frozen SR1 prefix is exact on the newly activated selected vector.
Route correction: the zero-denominator branch should be discharged through
`frozenCurrentExact_of_memPrefixSpan`, while the nonzero branch stays on the existing
`selectedFreshNextExact_of_nonzeroFrozen` API. -/
lemma selectedFreshNextExact_of_rawStageSplit
    {A : MatrixN} {t : ℕ} {H0 : MatrixN} {u : ℕ → Point}
    {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point} {a : Fin n}
    (hA : A.IsSymm) (hH0 : H0.IsSymm)
    (hb : ∀ a : Fin n, b a = u (ρ a))
    (hfresh : (ρ a : ℕ) = t)
    (hstagePrefix :
      ∀ j : ℕ, j < t →
        u j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ u i) ∨
          dotProduct
            (sr1Residual
              (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) j)
              (Matrix.toEuclideanLin A (u j))
              (u j))
            (Matrix.toEuclideanLin A (u j)) ≠ 0)
    (hstageAt :
      u t ∈ Submodule.span ℝ (Set.range fun i : Fin t ↦ u i) ∨
        dotProduct
          (sr1Residual
            (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
            (Matrix.toEuclideanLin A (u t))
            (u t))
          (Matrix.toEuclideanLin A (u t)) ≠ 0) :
    Matrix.toEuclideanLin
        (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
        (Matrix.toEuclideanLin A (b a)) = b a := by
  rcases hstageAt with hmem | hdenFrozen
  · have hcurrent :
      Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (u t)) = u t := by
      -- The raw prefix-span alternative gives the current frozen exactness before the update.
      exact
        frozenCurrentExact_of_memPrefixSpan
          (A := A)
          (H0 := H0)
          (u := u)
          (t := t)
          hA
          hH0
          hstagePrefix
          hmem
    -- Once the current frozen prefix is already exact on `A (u t)`, the next frozen update is a
    -- literal no-op on the freshly activated selected vector.
    calc
      Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) (t + 1))
          (Matrix.toEuclideanLin A (b a))
          =
            Matrix.toEuclideanLin
              (sr1Update
                (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
                (u t)
                (Matrix.toEuclideanLin A (u t)))
              (Matrix.toEuclideanLin A (b a)) := by
                simp [sr1WindowFold]
    _ =
        Matrix.toEuclideanLin
          (sr1WindowFold H0 u (fun i ↦ Matrix.toEuclideanLin A (u i)) t)
          (Matrix.toEuclideanLin A (b a)) := by
            rw [sr1Update_eq_self_of_exactSecant _ _ _ hcurrent]
    _ = b a := by
          simpa [hb a, hfresh] using hcurrent
  · -- The raw nonzero-denominator branch is already the existing fresh exactness consumer.
    exact
      selectedFreshNextExact_of_nonzeroFrozen
        (A := A)
        (H0 := H0)
        (u := u)
        (ρ := ρ)
        (b := b)
        hb
        hfresh
        (by simpa [hb a, hfresh] using hdenFrozen)

/-- The endpoint acts accurately on a well-conditioned selected basis. Track
the actual secants first and absorb the small perturbation in the endpoint
norm only once. No bound on the seed or intermediate matrices is needed. -/
theorem selectedBasisEndpointAction_of_smallDefect
    {A : MatrixN} {m : ℕ} {r C : ℝ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hC : 0 ≤ C) :
    ∃ L > 0, ∃ δ0 > 0, ∀ {δ : ℝ} {H0 : MatrixN} {u v : ℕ → Point}
      {ρ : Fin n → Fin m} {b : Module.Basis (Fin n) ℝ Point},
      0 ≤ δ →
      δ ≤ δ0 →
      H0.IsSymm →
      0 < r →
      r < 1 →
      StrictMono ρ →
      (∀ a : Fin n, b a = u (ρ a)) →
      (∀ z : Point, ∑ a : Fin n, ‖b.repr z a‖ ≤ C * ‖z‖) →
      Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ →
      (∀ i : Fin m, ‖u i‖ ≤ 1) →
      (∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1) →
      (∀ i : Fin m, u i = 0 → v i = 0) →
      (∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold H0 u v j) (u j) (v j) r) →
      (∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) →
      (∀ a : Fin n,
        ‖Matrix.toEuclideanLin
            (((sr1WindowFold H0 u v m - A⁻¹) * A))
            (b a)‖ ≤ L * δ) := by

  by_cases hr : 0 < r
  case neg =>
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro δ H0 u v ρ b _ _ _ hr'
    exact (hr hr').elim
  obtain ⟨c, hc, d₁, hd₁, hsep⟩ := stageSecant_zero_or_nonzero_lowerBound_of_smallDefect hA_unit
  let B := SR1.coeff r c m
  have hB : 0 < B := SR1.coeff_pos hr hc m
  let D := C * ‖A⁻¹‖ + 1
  have hD : 0 < D := by unfold D; positivity
  let d := min d₁ (1 / (2 * D))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨2 * (‖A⁻¹‖ + B), by positivity, d, hd, ?_⟩
  intro δ H0 u v ρ b hδ hsmall hsym _ _ _ hb hrepr _ hu hnorm hzero hskip hv
  have hδ₁ := hsmall.trans (min_le_left _ _)
  have hδ₂ := hsmall.trans (min_le_right _ _)
  have hs (i : Fin m) : (u i = 0 ∧ v i = 0) ∨ c ≤ ‖v i‖ := by
    rcases hsep (hnorm i) (hzero i) ((hv i).trans hδ₁) with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h.1
  have hsm : C * ‖A⁻¹‖ * δ ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hδ₂
    unfold D at this
    linarith
  exact SR1.basisActionError_le (H := sr1WindowFold H0 u v) hA hA_unit
    hr hc hδ hC hsm hsym (fun _ _ ↦ rfl) hu hs hv hskip hb hrepr

/-- Helper for Chapter05 Theorem 5.1.3: a fixed determinant witness should yield window-uniform
constants for the finite SR1 perturbation problem. Concretely, once every normalized window has a
selected nondegenerate subfamily, sufficiently small secant defects should force the actual SR1
endpoint to stay `O(δ)`-close to the frozen inverse `A⁻¹`. -/
theorem selectedDetWindow_endpointError_le_of_smallDefect
    {A : MatrixN} {m : ℕ} {β r : ℝ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hβ : 0 < β) :
    ∃ K > 0, ∃ δ0 > 0, ∀ {δ : ℝ} {H0 : MatrixN} {u v : ℕ → Point},
      0 ≤ δ →
      δ ≤ δ0 →
      H0.IsSymm →
      0 < r →
      r < 1 →
      (∃ ρ : Fin n → Fin m,
        StrictMono ρ ∧
          (∀ j : Fin n, u (ρ j) ≠ 0) ∧
            LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)) ∧
              β ≤ |Matrix.det (fun i j ↦ (u (ρ j)) i)|) →
      Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ →
      (∀ i : Fin m, ‖u i‖ ≤ 1) →
      (∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1) →
      (∀ i : Fin m, u i = 0 → v i = 0) →
      (∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold H0 u v j) (u j) (v j) r) →
      (∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) →
      ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ K * δ := by
  let Cβ : ℝ := selectedDetCoordinateConstant (n := n) β
  have hCβ_nonneg : 0 ≤ Cβ := selectedDetCoordinateConstant_nonneg (n := n) hβ
  rcases selectedBasisEndpointAction_of_smallDefect
      (A := A) (m := m) (r := r) (C := Cβ) hA_unit hA hCβ_nonneg with
    ⟨L, hL_pos, δ0, hδ0_pos, hTransport⟩
  let K : ℝ := Cβ * L * (‖A⁻¹‖ + 1) + 1
  have hK_pos : 0 < K := by
    -- The final endpoint constant multiplies the explicit basis constant by the transport
    -- constant `L` and then adds `1` to keep the witness strictly positive in every dimension.
    dsimp [K]
    positivity
  refine ⟨K, hK_pos, δ0, hδ0_pos, ?_⟩
  intro δ H0 u v hδ_nonneg hδ hH0 hr hr_lt_one hActualWindow hspan hStepBound hNormalizedWindow
    hZeroStages hskipWindow hDefect
  rcases hActualWindow with ⟨ρ, hρmono, _hρ_nonzero, hlin, hdet⟩
  rcases selectedBasisReprBound_of_detLowerBound hβ hlin hdet hStepBound with
    ⟨b, hb, hrepr⟩
  have himage :=
    hTransport
      (δ := δ)
      (H0 := H0)
      (u := u)
      (v := v)
      (ρ := ρ)
      (b := b)
      hδ_nonneg
      hδ
      hH0
      hr
      hr_lt_one
      hρmono
      hb
      hrepr
      hspan
      hStepBound
      hNormalizedWindow
      hZeroStages
      hskipWindow
      hDefect
  have hEndpointCore :
      ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ (Cβ * (L * δ)) * ‖A⁻¹‖ := by
    -- The repaired helper already controls the composed endpoint error against `A⁻¹` directly.
    exact
      endpointError_le_of_basisAction
        (m := m)
        (A := A)
        (Wv := sr1WindowFold H0 u v m)
        (Wf := A⁻¹)
        hA_unit
        b
        (C := Cβ)
        (η := L * δ)
        hCβ_nonneg
        (by positivity)
        hrepr
        himage
        rfl
  have hCoeff_le :
      Cβ * L * ‖A⁻¹‖ ≤ Cβ * L * (‖A⁻¹‖ + 1) + 1 := by
    have hCL_nonneg : 0 ≤ Cβ * L := by positivity
    nlinarith
  calc
    ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ (Cβ * (L * δ)) * ‖A⁻¹‖ := hEndpointCore
    _ = (Cβ * L * ‖A⁻¹‖) * δ := by ring
    _ ≤ (Cβ * L * (‖A⁻¹‖ + 1) + 1) * δ := by
          exact mul_le_mul_of_nonneg_right hCoeff_le hδ_nonneg
    _ = K * δ := by
          dsimp [K]

/-- Helper for Chapter05 Theorem 5.1.3: uniformly over all normalized translated windows with a
fixed determinant witness, bounded normalized steps, and prefix-wise SR1 skipping data,
sufficiently small secant defects should force the SR1 endpoint to lie close to the frozen
inverse `A⁻¹`. This isolates the remaining quantitative perturbation bridge from the
tail-reduction theorem. -/
theorem normalizedWindowFold_close_to_limitInverse_uniform_of_selectedDetWindow
    {A : MatrixN} {m : ℕ} {β r : ℝ}
    (hA_unit : IsUnit A) (hA : A.IsSymm) (hβ : 0 < β) :
    ∀ ε > 0, ∃ δ > 0, ∀ {H0 : MatrixN} {u v : ℕ → Point},
      H0.IsSymm →
      0 < r →
      r < 1 →
      (∃ ρ : Fin n → Fin m,
        StrictMono ρ ∧
          (∀ j : Fin n, u (ρ j) ≠ 0) ∧
            LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)) ∧
              β ≤ |Matrix.det (fun i j ↦ (u (ρ j)) i)|) →
      Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ →
      (∀ i : Fin m, ‖u i‖ ≤ 1) →
      (∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1) →
      (∀ i : Fin m, u i = 0 → v i = 0) →
      (∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold H0 u v j) (u j) (v j) r) →
      (∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) →
      ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ ε := by
  intro ε hε
  rcases selectedDetWindow_endpointError_le_of_smallDefect hA_unit hA hβ with
    ⟨K, hK_pos, δ0, hδ0_pos, hEndpointError⟩
  let δ : ℝ := min δ0 (ε / (K + 1))
  have hδ_pos : 0 < δ := by
    -- Choose `δ` only after extracting the window-uniform perturbation constant `K`.
    dsimp [δ]
    refine lt_min hδ0_pos ?_
    positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro H0 u v hH0 hr hr_lt_one hActualWindow hWindowSpan hStepBound hNormalizedWindow
    hZeroStages hskipWindow hDefect
  have hEndpoint :
      ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ K * δ := by
    -- The remaining finite-window estimate is encapsulated in the uniform perturbation bridge.
    exact hEndpointError
      (δ := δ)
      (H0 := H0)
      (u := u)
      (v := v)
      (le_of_lt hδ_pos)
      (min_le_left _ _)
      hH0
      hr
      hr_lt_one
      hActualWindow
      hWindowSpan
      hStepBound
      hNormalizedWindow
      hZeroStages
      hskipWindow
      hDefect
  have hδ_le : δ ≤ ε / (K + 1) := by
    dsimp [δ]
    exact min_le_right _ _
  -- The late choice of `δ` turns the `K * δ` endpoint estimate into the requested `ε` bound.
  calc
    ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ K * δ := hEndpoint
    _ ≤ K * (ε / (K + 1)) := by
          gcongr
    _ ≤ ε := by
          have hK1_pos : 0 < K + 1 := by
            linarith
          have hfrac_nonneg : 0 ≤ ε / (K + 1) := by
            positivity
          have hrewrite :
              K * (ε / (K + 1)) = ε - ε / (K + 1) := by
            field_simp [hK1_pos.ne']
            ring
          rw [hrewrite]
          nlinarith

/-- Helper for Chapter05 Theorem 5.1.3: once a fixed window length `m` provides a uniformly
selected linearly independent raw-step subfamily in every translated window, the remaining
finite-window perturbation argument yields convergence of the shifted SR1 inverse-Hessian tail
`H (k + m)` to the frozen limit inverse `(G xStar)⁻¹`. -/
theorem windowEndpoint_close_to_limitInverse_of_smallNormalizedSecantError
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (H : ℕ → MatrixN) (xStar : Point) (r : ℝ)
    (hC2 : ∃ U ∈ nhds xStar, ContDiffOn ℝ 2 f U)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_hessian_unit : IsUnit (G xStar))
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_skip : ∀ k : ℕ, SR1SkippingRuleHolds (H k) (s k) (y k) r)
    (h_sr1 : IsSR1InverseSequenceWithSkippingRule H s y r)
    {m : ℕ}
    (hWindowData :
      n ≤ m ∧ ∃ β > 0, ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    ∀ ε > 0, ∃ δ > 0, ∀ k : ℕ,
      (∀ i : Fin m,
        ‖((‖s (k + i)‖)⁻¹) •
            (y (k + i) - Matrix.toEuclideanLin (G xStar) (s (k + i)))‖ ≤ δ) →
      ‖H (k + m) - (G xStar)⁻¹‖ ≤ ε := by
  intro ε hε
  rcases hWindowData with ⟨hm, β, hβ, hWindowDet⟩
  let A : MatrixN := G xStar
  have hActualWindow :
      ∀ k : ℕ,
        ∃ ρ : Fin n → Fin m,
          StrictMono ρ ∧
            (∀ j : Fin n, s (k + ρ j) ≠ 0) ∧
              LinearIndependent ℝ (fun j : Fin n ↦ s (k + ρ j)) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (k + ρ j)‖)⁻¹ • s (k + ρ j)) i)| :=
    selectedLocalIndependentWindow_of_selectedDetLowerBound hβ hWindowDet
  have hWindowSpan :
      ∀ k : ℕ, Submodule.span ℝ (Set.range fun i : Fin m ↦ s (k + i)) = ⊤ :=
    windowSpan_eq_top_of_selectedDetLowerBound hβ hWindowDet
  have hSymmH : ∀ k : ℕ, (H k).IsSymm :=
    IsSR1InverseSequenceWithSkippingRule.matrix_isSymm h_sr1
  have hcloseWindowUniform :
      ∀ ε > 0, ∃ δ > 0, ∀ {H0 : MatrixN} {u v : ℕ → Point},
        H0.IsSymm →
        0 < r →
        r < 1 →
        (∃ ρ : Fin n → Fin m,
          StrictMono ρ ∧
          (∀ j : Fin n, u (ρ j) ≠ 0) ∧
              LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)) ∧
                β ≤ |Matrix.det (fun i j ↦ (u (ρ j)) i)|) →
        Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ →
        (∀ i : Fin m, ‖u i‖ ≤ 1) →
        (∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1) →
        (∀ i : Fin m, u i = 0 → v i = 0) →
        (∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold H0 u v j) (u j) (v j) r) →
        (∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ) →
        ‖sr1WindowFold H0 u v m - A⁻¹‖ ≤ ε :=
    normalizedWindowFold_close_to_limitInverse_uniform_of_selectedDetWindow
      h_hessian_unit
      (limitHessian_isSymm_of_localC2 f G xStar hC2 h_hessian)
      hβ
  rcases
      hcloseWindowUniform ε hε with
    ⟨δ, hδ, hcloseWindow⟩
  refine ⟨δ, hδ, ?_⟩
  intro k hk
  let u : ℕ → Point := fun i ↦ (‖s (k + i)‖)⁻¹ • s (k + i)
  let v : ℕ → Point := fun i ↦ (‖s (k + i)‖)⁻¹ • y (k + i)
  have hRunNormalized :
      H (k + m) = sr1WindowFold (H k) u v m := by
    -- First rewrite the shifted SR1 iterate as a raw finite window, then normalize each stage.
    calc
      H (k + m)
          = sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) m := by
              exact runWindowEndpoint_eq_sr1WindowFold h_skip h_sr1 k m
      _ = sr1WindowFold (H k) u v m := by
            simpa [u, v] using
              sr1WindowFold_eq_normalizedWindowFold f x s y h_s h_y (H k) k m
  have hDefect :
      ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ := by
    intro i
    -- The theorem hypothesis is already stated in the normalized coordinates `u, v`.
    simpa [u, v, A, smul_sub] using hk i
  have hStepBound :
      ∀ i : Fin m, ‖u i‖ ≤ 1 := by
    intro i
    -- Every normalized step has norm at most `1`, with equality away from the zero-step branch.
    simpa [u] using norm_inv_smul_le_one (s (k + i))
  have hNormalizedWindow :
      ∀ i : Fin m, u i = 0 ∨ ‖u i‖ = 1 := by
    intro i
    -- The normalized coordinates also record the stronger zero-or-unit-norm dichotomy.
    simpa [u] using invNormSmul_eq_zero_or_norm_eq_one (s (k + i))
  have hZeroStages :
      ∀ i : Fin m, u i = 0 → v i = 0 := by
    intro i hi
    -- A zero normalized step comes from a zero raw step, so the normalized secant also vanishes.
    simpa [u, v] using
      normalizedSecant_eq_zero_of_normalizedStep_eq_zero
        f
        x
        s
        y
        h_s
        h_y
        (k := k + i)
        (by simpa [u] using hi)
  have hskipWindow :
      ∀ j : ℕ, j < m → SR1SkippingRuleHolds (sr1WindowFold (H k) u v j) (u j) (v j) r := by
    intro j hj
    -- Rewrite the translated SR1 prefix to the raw stage `H (k + j)` and then normalize that
    -- single stage by the common reciprocal step norm.
    have hprefixRaw :
        sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) j = H (k + j) := by
      symm
      exact runWindowEndpoint_eq_sr1WindowFold h_skip h_sr1 k j
    have hprefixNormalized :
        sr1WindowFold (H k) u v j =
          sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) j := by
      symm
      simpa [u, v] using sr1WindowFold_eq_normalizedWindowFold f x s y h_s h_y (H k) k j
    have hraw :
        SR1SkippingRuleHolds
          (sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) j)
          (s (k + j))
          (y (k + j))
          r := by
      simpa [hprefixRaw] using h_skip (k + j)
    have hnormalized :
        SR1SkippingRuleHolds
          (sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) j)
          (u j)
          (v j)
          r := by
      simpa [u, v] using
        sr1SkippingRuleHolds_normalized
          (sr1WindowFold (H k) (fun i ↦ s (k + i)) (fun i ↦ y (k + i)) j)
          (s (k + j))
          (y (k + j))
          r
          hraw
    simpa [hprefixNormalized] using hnormalized
  have hActualWindowNormalized :
      ∃ ρ : Fin n → Fin m,
        StrictMono ρ ∧
          (∀ j : Fin n, u (ρ j) ≠ 0) ∧
            LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)) ∧
              β ≤ |Matrix.det (fun i j ↦ (u (ρ j)) i)| := by
    rcases hActualWindow k with ⟨ρ, hρmono, hs_nonzero, hlin, hdet⟩
    have hu_nonzero : ∀ j : Fin n, u (ρ j) ≠ 0 := by
      intro j
      dsimp [u]
      exact smul_ne_zero (inv_ne_zero <| norm_ne_zero_iff.mpr (hs_nonzero j)) (hs_nonzero j)
    have hlin_u_scaled :
        LinearIndependent ℝ
          (fun j : Fin n ↦
            (((Units.mk0 (‖s (k + ρ j)‖)⁻¹
                (inv_ne_zero (norm_ne_zero_iff.mpr (hs_nonzero j))) : ℝˣ) : ℝ) •
              s (k + ρ j))) := by
      convert hlin.units_smul
        (fun j ↦
          Units.mk0 (‖s (k + ρ j)‖)⁻¹
            (inv_ne_zero (norm_ne_zero_iff.mpr (hs_nonzero j)))) using 1
      funext j
      simp
    have hlin_u : LinearIndependent ℝ (fun j : Fin n ↦ u (ρ j)) := by
      simpa [u] using hlin_u_scaled
    exact ⟨ρ, hρmono, hu_nonzero, hlin_u, by simpa [u] using hdet⟩
  have hWindowSpanNormalized :
      Submodule.span ℝ (Set.range fun i : Fin m ↦ u i) = ⊤ := by
    rcases hActualWindowNormalized with ⟨ρ, _hρmono, _hu_nonzero, hlin_u, _hdet⟩
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ Point := by
      simpa using
        (show Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) by simp)
    have hSelectedTop :
        Submodule.span ℝ (Set.range fun j : Fin n ↦ u (ρ j)) = ⊤ := by
      exact hlin_u.span_eq_top_of_card_eq_finrank' hcard
    have hSelectedSubset :
        Set.range (fun j : Fin n ↦ u (ρ j)) ⊆ Set.range fun i : Fin m ↦ u i := by
      intro z hz
      rcases hz with ⟨j, rfl⟩
      exact ⟨ρ j, rfl⟩
    exact top_unique <| by
      rw [← hSelectedTop]
      exact Submodule.span_mono hSelectedSubset
  -- Route correction: the tail theorem now only instantiates the uniform normalized-window bridge.
  calc
    ‖H (k + m) - (G xStar)⁻¹‖ = ‖sr1WindowFold (H k) u v m - A⁻¹‖ := by
      simpa [A, hRunNormalized]
    _ ≤ ε := by
      -- The local window bridge now uses the strict SR1 slack `r < 1` from `h_sr1`.
      exact
        hcloseWindow
          (hSymmH k)
          h_sr1.2.1
          h_sr1.2.2.1
        hActualWindowNormalized
        hWindowSpanNormalized
        hStepBound
        hNormalizedWindow
        hZeroStages
        hskipWindow
        hDefect

/-- Helper for Chapter05 Theorem 5.1.3: once the finite-window perturbation theorem is available,
the shifted SR1 convergence theorem is just a tail argument on the normalized secant defect. -/
theorem shiftedSr1_tendsto_limitInverse_of_selectedWindow
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (H : ℕ → MatrixN) (xStar : Point) (r : ℝ)
    (hC2 : ∃ U ∈ nhds xStar, ContDiffOn ℝ 2 f U)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_hessian_unit : IsUnit (G xStar))
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_skip : ∀ k : ℕ, SR1SkippingRuleHolds (H k) (s k) (y k) r)
    (h_sr1 : IsSR1InverseSequenceWithSkippingRule H s y r)
    {m : ℕ}
    (hWindowData :
      n ≤ m ∧ ∃ β > 0, ∀ k : ℕ,
        ∃ ι : Fin n → ℕ,
          StrictMono ι ∧
            (∀ j : Fin n, k ≤ ι j) ∧
              (∀ j : Fin n, ι j < k + m) ∧
                β ≤ |Matrix.det (fun i j ↦ ((‖s (ι j)‖)⁻¹ • s (ι j)) i)|) :
    Tendsto (fun k ↦ ‖H (k + m) - (G xStar)⁻¹‖) atTop (nhds (0 : ℝ)) := by
  -- Route correction: the only remaining quantitative input is the fixed-window bridge from a
  -- small normalized secant defect to endpoint closeness. Once that is packaged, the theorem is
  -- a direct `Metric.tendsto_atTop` tail argument.
  refine (Metric.tendsto_atTop).2 ?_
  intro ε hε
  rcases
      windowEndpoint_close_to_limitInverse_of_smallNormalizedSecantError
        f G x s y H xStar r hC2 h_hessian h_hessian_unit h_s h_y h_tendsto h_skip h_sr1
        hWindowData (ε / 2) (by positivity) with
    ⟨δ, hδ, hclose⟩
  rcases Filter.mem_atTop_sets.mp
      (eventually_windowNormalizedSecantError_small
        f G x s y xStar h_hessian h_s h_y h_tendsto m δ hδ) with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k hk
  have hcloseHalf : ‖H (k + m) - (G xStar)⁻¹‖ ≤ ε / 2 := hclose k (hN k hk)
  calc
    dist ‖H (k + m) - (G xStar)⁻¹‖ 0 = ‖H (k + m) - (G xStar)⁻¹‖ := by simp
    _ ≤ ε / 2 := hcloseHalf
    _ < ε := by linarith

/-- sun_yuan_otm_ch05_theorem_5_1_3_0225

Chapter05 Theorem 5.1.3: if `f` is twice continuously differentiable on some neighborhood
of `xStar`, `f` admits a local Lipschitz Hessian matrix field `G` at `xStar` (hence `G` is
bounded on some neighborhood of `xStar`), `x k → xStar`, the secant data satisfy
`s k = x (k + 1) - x k` and `y k = gradient f (x (k + 1)) - gradient f (x k)`, the SR1
skipping rule `(5.1.26)` holds for every `k`, the normalized step directions are uniformly
linearly independent, the inverse-Hessian iterates form an SR1 skipping-rule sequence with
symmetric initial inverse-Hessian approximation, and the limit Hessian matrix `G xStar` is
invertible, then the
inverse-Hessian SR1 matrices converge in norm to `(G xStar)⁻¹`. -/
theorem sr1InverseHessian_tendsto_limitHessianInverse
    (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (H : ℕ → MatrixN) (xStar : Point) (r : ℝ)
    (hC2 : ∃ U ∈ nhds xStar, ContDiffOn ℝ 2 f U)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_hessian_unit : IsUnit (G xStar))
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_skip : ∀ k : ℕ, SR1SkippingRuleHolds (H k) (s k) (y k) r)
    (h_sr1 : IsSR1InverseSequenceWithSkippingRule H s y r)
    (h_steps : HasUniformlyLinearlyIndependentSteps s) :
    Tendsto (fun k ↦ ‖H k - (G xStar)⁻¹‖) atTop (nhds (0 : ℝ)) := by
  by_cases hzero : n = 0
  · subst hzero
    -- In dimension `0`, every matrix is the unique `0 × 0` matrix, so the error is identically `0`.
    have hconst :
        (fun k ↦ ‖H k - (G xStar)⁻¹‖) = fun _ : ℕ ↦ (0 : ℝ) := by
      funext k
      have hEq : H k = (G xStar)⁻¹ := by
        ext i
        exact Fin.elim0 i
      simp [hEq]
    rw [hconst]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds (0 : ℝ)))
  · rcases eventually_secantRemainder_le_quadraticStepError
        f G x s y xStar h_hessian h_s h_y h_tendsto with
      ⟨ε, hε, γ, hTailError⟩
    rcases eventually_normalizedSecant_norm_le
        f G x s y xStar h_hessian h_s h_y h_tendsto with
      ⟨Csec, hCsec_nonneg, hTailSecantBound⟩
    have hTailBall := Tendsto.eventually_mem_ball_and_succ_mem_ball h_tendsto hε
    rcases h_steps with ⟨m, hm, β, hβ, hSelectedWindow⟩
    have hShifted :
        Tendsto (fun k ↦ ‖H (k + m) - (G xStar)⁻¹‖) atTop (nhds (0 : ℝ)) := by
      -- Route correction: the remaining work is now isolated in the fixed-window perturbation
      -- lemma, so the main theorem only has to extract one admissible window length `m`.
      exact
        shiftedSr1_tendsto_limitInverse_of_selectedWindow
          f G x s y H xStar r hC2 h_hessian h_hessian_unit h_s h_y h_tendsto h_skip h_sr1
          ⟨hm, β, hβ, hSelectedWindow⟩
    -- Remove the fixed shift once: `atTop` on `ℕ` is invariant under adding `m`.
    exact
      (tendsto_add_atTop_iff_nat m).1 <| by
        simpa using hShifted
