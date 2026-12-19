/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_5
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

section Chapter05Theorem5425

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling pass:
-- * source-facing layer here: the ratio conditions from `(5.4.135)`-`(5.4.136)`.
-- * core/canonical owners already upstream: `qErrorRatio x xStar 1` for `(5.4.134)` from
--   `Chapter01.Definition_1_5_extra_1`, `quasiNewtonHessianMatrix` for the Hessian owner from
--   `Assumption_5_4_2`, and the angle owner `InnerProductGeometry.angle` with
--   `InnerProductGeometry.cos_angle` for the squared-cosine term in `(5.4.135)`.
-- * matrix action is the mathlib owner `Matrix.toEuclideanLin`, so this file keeps only the
--   genuinely new source-facing curvature ratio from `(5.4.136)`.

/-- The source curvature ratio `(s_kᵀ B_k s_k) / (α_k s_kᵀ y_k)` from `(5.4.136)`, with
`s_k = x_(k + 1) - x_k` and `y_k = g_(k + 1) - g_k`. -/
def quasiNewtonCurvatureRatio
    (x : ℕ → Point) (B : ℕ → MatrixN) (g : ℕ → Point) (α : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦
    let s : Point := x (k + 1) - x k
    let y : Point := g (k + 1) - g k
    dotProduct s (Matrix.toEuclideanLin (B k) s) / (α k * dotProduct s y)

/-- Helper for Chapter05 Theorem 5.4.25: the one-point Hessian linearization error at `xStar`,
evaluated along the iterate sequence, is little-`o` of the iterate error. -/
lemma gradientLinearizationRatio_tendsto_zero
    (f : Point → ℝ)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (h_gradient : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (hx_tendsto : Tendsto x atTop (nhds xStar))
    (h_stationary : gradient f xStar = 0)
    (h_hessian :
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f xStar))
        xStar) :
    Tendsto
      (fun k : ℕ ↦
        ‖g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)‖ /
          ‖x k - xStar‖)
      atTop
      (nhds 0) := by
  have hRemainderNhds :
      (fun y : Point ↦
        gradient f y - gradient f xStar -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f xStar))
            (y - xStar)) =o[nhds xStar]
        fun y : Point ↦ y - xStar := by
    -- Use the derivative remainder once at `xStar`.
    simpa using h_hessian.isLittleO
  have hRemainderAtTop :
      (fun k : ℕ ↦
        gradient f (x k) - gradient f xStar -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f xStar))
            (x k - xStar)) =o[atTop]
        fun k : ℕ ↦ x k - xStar := by
    -- Reindex the local remainder along the convergent iterate tail.
    refine (hRemainderNhds.comp_tendsto hx_tendsto).congr' ?_ ?_
    · exact Eventually.of_forall fun k ↦ rfl
    · exact Eventually.of_forall fun k ↦ rfl
  have hRewrite :
      ∀ᶠ k : ℕ in atTop,
        gradient f (x k) - gradient f xStar -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f xStar))
            (x k - xStar) =
          g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar) := by
    filter_upwards with k
    -- Rewrite the stored gradient and the fixed Hessian action through their canonical owners.
    rw [show gradient f (x k) = g k by simpa using (h_gradient k).gradient, h_stationary]
    simp [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  have hLittle :
      (fun k : ℕ ↦
        g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)) =o[atTop]
        fun k : ℕ ↦ x k - xStar :=
    hRemainderAtTop.congr' hRewrite (Eventually.of_forall fun k ↦ rfl)
  have hZeroCompat :
      ∀ᶠ k : ℕ in atTop,
        x k - xStar = 0 →
          g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar) = 0 := by
    filter_upwards with k hk
    have hxk : x k = xStar := sub_eq_zero.mp hk
    -- When the denominator vanishes, the numerator also vanishes by stationarity at `xStar`.
    rw [hxk, show g k = gradient f xStar by
      simpa [hxk] using ((h_gradient k).gradient).symm, h_stationary]
    simp
  have hNormZeroCompat :
      ∀ᶠ k : ℕ in atTop,
        ‖x k - xStar‖ = 0 →
          ‖g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)‖ = 0 := by
    filter_upwards [hZeroCompat] with k hk hkNorm
    rw [norm_eq_zero] at hkNorm ⊢
    exact hk hkNorm
  exact (Asymptotics.isLittleO_iff_tendsto' hNormZeroCompat).mp (hLittle.norm_left.norm_right)

/-- Helper for Chapter05 Theorem 5.4.25: applying the inverse Hessian matrix at `xStar` to the
gradient linearization error keeps a little-`o` ratio relative to the iterate error. -/
lemma inverseGradientErrorRatio_tendsto_zero
    (f : Point → ℝ)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (h_gradient : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (hx_tendsto : Tendsto x atTop (nhds xStar))
    (h_stationary : gradient f xStar = 0)
    (h_hessian :
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f xStar))
        xStar)
    (h_posDef : (quasiNewtonHessianMatrix f xStar).PosDef) :
    Tendsto
      (fun k : ℕ ↦
        ‖Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) - (x k - xStar)‖ /
          ‖x k - xStar‖)
      atTop
      (nhds 0) := by
  let G : MatrixN := quasiNewtonHessianMatrix f xStar
  have hGradientRatio :
      Tendsto
        (fun k : ℕ ↦ ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0) :=
    gradientLinearizationRatio_tendsto_zero
      (f := f) (x := x) (g := g) (xStar := xStar) h_gradient hx_tendsto h_stationary h_hessian
  have hGdet : IsUnit G.det := by
    exact isUnit_iff_ne_zero.mpr (ne_of_gt h_posDef.det_pos)
  have hInvMul : G⁻¹ * G = 1 := by
    simpa using Matrix.nonsing_inv_mul (A := G) hGdet
  have hDiffEq :
      ∀ k : ℕ,
        Matrix.toEuclideanLin G⁻¹ (g k) - (x k - xStar) =
          Matrix.toEuclideanLin G⁻¹ (g k - Matrix.toEuclideanLin G (x k - xStar)) := by
    intro k
    have hInner :
        Matrix.toEuclideanLin G⁻¹ (Matrix.toEuclideanLin G (x k - xStar)) = x k - xStar := by
      calc
        Matrix.toEuclideanLin G⁻¹ (Matrix.toEuclideanLin G (x k - xStar))
            = Matrix.toEuclideanLin (G⁻¹ * G) (x k - xStar) := by
                rw [QuasiNewton.toEuclideanLin_mul_apply]
        _ = x k - xStar := by
              rw [hInvMul]
              simp
    -- Transport the comparison to the cheap matrix-action layer before taking norms.
    calc
      Matrix.toEuclideanLin G⁻¹ (g k) - (x k - xStar)
          =
            Matrix.toEuclideanLin G⁻¹ (g k) -
              Matrix.toEuclideanLin G⁻¹ (Matrix.toEuclideanLin G (x k - xStar)) := by
                rw [hInner]
      _ =
          Matrix.toEuclideanLin G⁻¹
            (g k - Matrix.toEuclideanLin G (x k - xStar)) := by
              simp [map_sub]
  have hNonneg :
      ∀ᶠ k : ℕ in atTop,
        0 ≤
          ‖Matrix.toEuclideanLin G⁻¹ (g k) - (x k - xStar)‖ / ‖x k - xStar‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        ‖Matrix.toEuclideanLin G⁻¹ (g k) - (x k - xStar)‖ / ‖x k - xStar‖ ≤
          ‖G⁻¹‖ *
            (‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖) := by
    refine Eventually.of_forall ?_
    intro k
    rw [hDiffEq k]
    have hApplyBound :
        ‖Matrix.toEuclideanLin G⁻¹ (g k - Matrix.toEuclideanLin G (x k - xStar))‖ ≤
          ‖G⁻¹‖ * ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ := by
      exact Matrix.l2_opNorm_mulVec G⁻¹ (g k - Matrix.toEuclideanLin G (x k - xStar))
    calc
      ‖Matrix.toEuclideanLin G⁻¹ (g k - Matrix.toEuclideanLin G (x k - xStar))‖ /
          ‖x k - xStar‖
          ≤ (‖G⁻¹‖ * ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖) / ‖x k - xStar‖ := by
              exact div_le_div_of_nonneg_right hApplyBound (norm_nonneg _)
      _ = ‖G⁻¹‖ * (‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖) := by
            rw [mul_div_assoc]
  have hMajor :
      Tendsto
        (fun k : ℕ ↦
          ‖G⁻¹‖ * (‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖))
        atTop
        (nhds 0) := by
    -- The matrix inverse contributes only a fixed multiplicative constant.
    simpa [G] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ ‖G⁻¹‖) atTop (nhds ‖G⁻¹‖)).mul hGradientRatio
  exact squeeze_zero' hNonneg hBound hMajor

/-- Helper for Chapter05 Theorem 5.4.25: the source curvature ratio rewrites to the scalar
ratio `(-s_kᵀ g_k) / (s_kᵀ y_k)` once the quasi-Newton update is expanded. -/
lemma quasiNewtonCurvatureRatio_eq_neg_stepGradientDiv_stepSecant
    (x : ℕ → Point)
    (B BInv : ℕ → MatrixN)
    (g : ℕ → Point)
    (α : ℕ → ℝ)
    (h_inverse : ∀ k : ℕ, BInv k * B k = 1 ∧ B k * BInv k = 1)
    (h_update :
      ∀ k : ℕ,
        x (k + 1) = x k - α k • Matrix.toEuclideanLin (BInv k) (g k))
    (k : ℕ) :
    quasiNewtonCurvatureRatio x B g α k =
      (-dotProduct (x (k + 1) - x k) (g k)) /
        dotProduct (x (k + 1) - x k) (g (k + 1) - g k) := by
  let s : Point := x (k + 1) - x k
  let y : Point := g (k + 1) - g k
  have hStepImage :
      Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (BInv k) (g k)) = g k := by
    -- Collapse the chosen inverse pair once at the matrix-action layer.
    calc
      Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (BInv k) (g k))
          = Matrix.toEuclideanLin (B k * BInv k) (g k) := by
              rw [QuasiNewton.toEuclideanLin_mul_apply]
      _ = g k := by
            rw [(h_inverse k).2]
            simp
  have hBs :
      Matrix.toEuclideanLin (B k) s = -(α k) • g k := by
    have hStepEq : s = -(α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
      -- The realized step is exactly the scaled inverse-Hessian direction.
      dsimp [s]
      calc
        x (k + 1) - x k = (x k - α k • Matrix.toEuclideanLin (BInv k) (g k)) - x k := by
          rw [h_update k]
        _ = -(α k • Matrix.toEuclideanLin (BInv k) (g k)) := by
            abel
        _ = -(α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
            simp
    -- Rewrite the realized step through the source update formula.
    calc
      Matrix.toEuclideanLin (B k) s
          = Matrix.toEuclideanLin (B k)
              (-(α k) • Matrix.toEuclideanLin (BInv k) (g k)) := by
                rw [hStepEq]
      _ = -(α k) • Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (BInv k) (g k)) := by
            simp
      _ = -(α k) • g k := by
            rw [hStepImage]
  have hNumerator :
      dotProduct s (Matrix.toEuclideanLin (B k) s) = -(α k) * dotProduct s (g k) := by
    -- Move the scalar from the matrix image into the Euclidean pairing.
    simp [hBs, s]
  -- Cancel the common `α k` factor in the source quotient.
  rw [quasiNewtonCurvatureRatio, hNumerator]
  by_cases hα : α k = 0
  · have hsZero : s = 0 := by
      dsimp [s]
      rw [h_update k, hα]
      simp
    simp [s, hα, hsZero]
  · dsimp [s, y]
    field_simp [hα]

/-- Helper for Chapter05 Theorem 5.4.25: once the realized step is rewritten as a nonzero scalar
multiple of the search direction, the source cosine-squared term can be evaluated on the step
vector instead. -/
lemma eventually_eq_cosSqAngle_stepDirection
    (BInv : ℕ → MatrixN)
    (g u : ℕ → Point)
    (α : ℕ → ℝ)
    (s : ℕ → Point)
    (hStepEq : ∀ k : ℕ, s k = (-α k) • Matrix.toEuclideanLin (BInv k) (g k))
    (hAlphaNe : ∀ᶠ k : ℕ in atTop, α k ≠ 0) :
    (fun k : ℕ ↦
      (Real.cos
        (InnerProductGeometry.angle
          (Matrix.toEuclideanLin (BInv k) (g k))
          (-u k))) ^ (2 : ℕ)) =ᶠ[atTop]
      fun k : ℕ ↦
        (Real.cos
          (InnerProductGeometry.angle
            (s k)
            (-u k))) ^ (2 : ℕ) := by
  filter_upwards [hAlphaNe] with k hk
  by_cases hαpos : 0 < α k
  · have hneg : -α k < 0 := by linarith
    -- A negative rescaling flips the left angle by `π`, but the squared cosine is unchanged.
    rw [hStepEq k, InnerProductGeometry.angle_smul_left_of_neg _ _ hneg,
      InnerProductGeometry.angle_neg_left]
    simp [Real.cos_pi_sub]
  · have hαneg : α k < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt hαpos) hk
    have hnegpos : 0 < -α k := by linarith
    -- A positive rescaling preserves the angle exactly.
    rw [hStepEq k, InnerProductGeometry.angle_smul_left_of_pos _ _ hnegpos]

/-- Helper for Chapter05 Theorem 5.4.25: if `s_k + u_k` is little-`o` of a common denominator and
both `s_k` and `u_k` have asymptotic unit norm on that scale, then the cosine between `s_k` and
`-u_k` tends to `1`. -/
lemma cosAngle_tendsto_one_of_smallStepPlusNewtonResidual
    (s u d : ℕ → Point)
    (hDenomNe : ∀ᶠ k : ℕ in atTop, ‖d k‖ ≠ 0)
    (hResidual : Tendsto (fun k : ℕ ↦ ‖s k + u k‖ / ‖d k‖) atTop (nhds 0))
    (hStep : Tendsto (fun k : ℕ ↦ ‖s k‖ / ‖d k‖) atTop (nhds 1))
    (hNewton : Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖d k‖) atTop (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k)))
      atTop
      (nhds 1) := by
  let a : ℕ → ℝ := fun k ↦ (‖s k + u k‖ / ‖d k‖) ^ (2 : ℕ)
  let b : ℕ → ℝ := fun k ↦ (‖s k‖ / ‖d k‖) ^ (2 : ℕ)
  let c : ℕ → ℝ := fun k ↦ (‖u k‖ / ‖d k‖) ^ (2 : ℕ)
  have ha : Tendsto a atTop (nhds 0) := by
    simpa [a] using hResidual.pow 2
  have hb : Tendsto b atTop (nhds 1) := by
    simpa [b] using hStep.pow 2
  have hc : Tendsto c atTop (nhds 1) := by
    simpa [c] using hNewton.pow 2
  have hScaledPos :
      ∀ᶠ k : ℕ in atTop,
        0 < 2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by
    filter_upwards
      [hStep.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hNewton.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hs hu
    positivity
  have hFormula :
      ∀ᶠ k : ℕ in atTop,
        Real.cos (InnerProductGeometry.angle (s k) (-u k)) =
          (b k + c k - a k) /
            (2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖))) := by
    filter_upwards [hDenomNe, hScaledPos] with k hd hpos
    have hdPos : 0 < ‖d k‖ := lt_of_le_of_ne (norm_nonneg _) hd.symm
    have hCos :
        inner ℝ (s k) (-u k) =
          Real.cos (InnerProductGeometry.angle (s k) (-u k)) * (‖s k‖ * ‖u k‖) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (InnerProductGeometry.cos_angle_mul_norm_mul_norm (s k) (-u k)).symm
    have hExpand :
        a k =
          b k + c k -
            2 * Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
              ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by
      -- Expand `‖s_k + u_k‖²` as `‖s_k - (-u_k)‖²` and rewrite the mixed term by the angle
      -- owner.
      dsimp [a, b, c]
      calc
        (‖s k + u k‖ / ‖d k‖) ^ (2 : ℕ)
            = (‖s k - (-u k)‖ / ‖d k‖) ^ (2 : ℕ) := by simp
        _ = (‖s k - (-u k)‖ ^ (2 : ℕ)) / (‖d k‖ ^ (2 : ℕ)) := by
              rw [div_pow]
        _ =
            (‖s k‖ ^ (2 : ℕ) - 2 * inner ℝ (s k) (-u k) + ‖-u k‖ ^ (2 : ℕ)) /
              (‖d k‖ ^ (2 : ℕ)) := by
                rw [norm_sub_sq_real]
        _ =
            ((‖s k‖ ^ (2 : ℕ)) / (‖d k‖ ^ (2 : ℕ))) +
              ((‖u k‖ ^ (2 : ℕ)) / (‖d k‖ ^ (2 : ℕ))) -
                2 * Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
                  ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by
                  rw [hCos]
                  rw [norm_neg]
                  field_simp [hd]
                  ring
        _ = (‖s k‖ / ‖d k‖) ^ (2 : ℕ) + (‖u k‖ / ‖d k‖) ^ (2 : ℕ) -
              2 * Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
                ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by
                  rw [div_pow, div_pow]
    have hDenomNe :
        2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) ≠ 0 := by
      exact ne_of_gt hpos
    have hSolve :
        b k + c k - a k =
          2 * Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
            ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by
      linarith [hExpand]
    apply (eq_div_iff hDenomNe).2
    calc
      Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
          (2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)))
          =
            2 * Real.cos (InnerProductGeometry.angle (s k) (-u k)) *
              ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)) := by ring
      _ = b k + c k - a k := hSolve.symm
  have hNumerator :
      Tendsto (fun k : ℕ ↦ b k + c k - a k) atTop (nhds 2) := by
    have hNumerator' := (hb.add hc).sub ha
    have hNumerator'' :
        Tendsto (fun k : ℕ ↦ b k + c k - a k) atTop (nhds ((1 : ℝ) + 1)) := by
      simpa [sub_eq_add_neg] using hNumerator'
    simpa [show ((1 : ℝ) + 1) = 2 by norm_num] using hNumerator''
  have hDenominator :
      Tendsto
        (fun k : ℕ ↦ 2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)))
        atTop
        (nhds 2) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2)).mul (hStep.mul hNewton)
  have hFormulaEq :
      (fun k : ℕ ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k))) =ᶠ[atTop]
        ((fun k : ℕ ↦ b k + c k - a k) /
          (fun k : ℕ ↦ 2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)))) := by
    filter_upwards [hFormula] with k hk
    exact hk
  have hQuotient :
      Tendsto
        (((fun k : ℕ ↦ b k + c k - a k) /
          (fun k : ℕ ↦ 2 * ((‖s k‖ / ‖d k‖) * (‖u k‖ / ‖d k‖)))))
        atTop
        (nhds 1) := by
    simpa using hNumerator.div hDenominator (by norm_num : (2 : ℝ) ≠ 0)
  exact Tendsto.congr' hFormulaEq.symm hQuotient

/-- Helper for Chapter05 Theorem 5.4.25: the secant vector `g_(k+1) - g_k` differs from the
Hessian action on the step by the difference of the two one-point linearization remainders, so
its error is little-`o` of `‖x_(k+1) - xStar‖ + ‖x_k - xStar‖`. -/
lemma secantLinearizationRatio_tendsto_zero_overErrorSum
    (G : MatrixN)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦ ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hErrorNe : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ≠ 0) :
    Tendsto
      (fun k : ℕ ↦
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
          (‖x (k + 1) - xStar‖ + ‖x k - xStar‖))
      atTop
      (nhds 0) := by
  let r : ℕ → Point := fun k ↦ g k - Matrix.toEuclideanLin G (x k - xStar)
  have hGradientRatioNext :
      Tendsto
        (fun k : ℕ ↦ ‖r (k + 1)‖ / ‖x (k + 1) - xStar‖)
        atTop
        (nhds 0) := by
    convert hGradientRatio.comp (tendsto_add_atTop_nat 1) using 1
    ext k
    simp [Function.comp, r]
  have hErrorNeNext :
      ∀ᶠ k : ℕ in atTop, ‖x (k + 1) - xStar‖ ≠ 0 := by
    rcases Filter.eventually_atTop.1 hErrorNe with ⟨N, hN⟩
    exact Filter.eventually_atTop.2 ⟨N, fun k hk ↦ hN (k + 1) (le_trans hk (Nat.le_succ k))⟩
  have hNonneg :
      ∀ᶠ k : ℕ in atTop,
        0 ≤
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (by positivity)
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) ≤
          ‖r (k + 1)‖ / ‖x (k + 1) - xStar‖ + ‖r k‖ / ‖x k - xStar‖ := by
    filter_upwards [hErrorNeNext, hErrorNe] with k hkNext hk
    have hkNextPos : 0 < ‖x (k + 1) - xStar‖ := lt_of_le_of_ne (norm_nonneg _) hkNext.symm
    have hkPos : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) hk.symm
    have hDecomp :
        (g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k) =
          r (k + 1) - r k := by
      -- Normalize both secant terms to the same one-point remainder family.
      dsimp [r]
      have hStep :
          x (k + 1) - x k = (x (k + 1) - xStar) - (x k - xStar) := by
        abel
      rw [hStep, map_sub]
      abel
    have hMain :
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ ≤
          ‖r (k + 1)‖ + ‖r k‖ := by
      rw [hDecomp]
      exact norm_sub_le _ _
    have hNextDiv :
        ‖r (k + 1)‖ / (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) ≤
          ‖r (k + 1)‖ / ‖x (k + 1) - xStar‖ := by
      exact
        div_le_div_of_nonneg_left (norm_nonneg _) hkNextPos
          (by nlinarith [norm_nonneg (x k - xStar)])
    have hCurrentDiv :
        ‖r k‖ / (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) ≤
          ‖r k‖ / ‖x k - xStar‖ := by
      exact
        div_le_div_of_nonneg_left (norm_nonneg _) hkPos
          (by nlinarith [norm_nonneg (x (k + 1) - xStar)])
    calc
      ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
          (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)
          ≤ (‖r (k + 1)‖ + ‖r k‖) /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
                exact div_le_div_of_nonneg_right hMain (by positivity)
      _ = ‖r (k + 1)‖ / (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) +
            ‖r k‖ / (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
              rw [add_div]
      _ ≤ ‖r (k + 1)‖ / ‖x (k + 1) - xStar‖ + ‖r k‖ / ‖x k - xStar‖ := by
            gcongr
  have hMajor :
      Tendsto
        (fun k : ℕ ↦ ‖r (k + 1)‖ / ‖x (k + 1) - xStar‖ + ‖r k‖ / ‖x k - xStar‖)
        atTop
        (nhds 0) := by
    simpa using hGradientRatioNext.add (by simpa [r] using hGradientRatio)
  exact squeeze_zero' hNonneg hBound hMajor

/-- Helper for Chapter05 Theorem 5.4.25: when two quotients share the same tail denominator, the
ratio of the numerators converges to the quotient of the two limiting quotients. -/
lemma tendsto_div_of_shared_denominator
    (a b c : ℕ → ℝ)
    {la lb : ℝ}
    (hlb : lb ≠ 0)
    (hb_ne : ∀ᶠ k : ℕ in atTop, b k ≠ 0)
    (hc_ne : ∀ᶠ k : ℕ in atTop, c k ≠ 0)
    (ha : Tendsto (fun k : ℕ ↦ a k / c k) atTop (nhds la))
    (hb : Tendsto (fun k : ℕ ↦ b k / c k) atTop (nhds lb)) :
    Tendsto (fun k : ℕ ↦ a k / b k) atTop (nhds (la / lb)) := by
  have hRewrite :
      (fun k : ℕ ↦ a k / b k) =ᶠ[atTop]
        fun k : ℕ ↦ (a k / c k) / (b k / c k) := by
    filter_upwards [hb_ne, hc_ne] with k hkB hkC
    -- Clear the shared denominator once so the limit can be read through `Tendsto.div`.
    field_simp [hkB, hkC]
  have hQuotient :
      Tendsto
        (fun k : ℕ ↦ (a k / c k) / (b k / c k))
        atTop
        (nhds (la / lb)) := by
    exact ha.div hb hlb
  exact Tendsto.congr' hRewrite.symm hQuotient

/-- Helper for Chapter05 Theorem 5.4.25: once `‖s_k + u_k‖ / ‖e_k‖ → 0` and the realized step
has the same first-order scale as `e_k`, the same residual is little-`o` of `‖s_k‖`. -/
lemma stepPlusInverseResidual_over_step_tendsto_zero_of_qErrorRatio
    (s u e : ℕ → Point)
    (hStepNe : ∀ᶠ k : ℕ in atTop, ‖s k‖ ≠ 0)
    (hErrorNe : ∀ᶠ k : ℕ in atTop, ‖e k‖ ≠ 0)
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ ‖s k + u k‖ / ‖e k‖)
        atTop
        (nhds 0))
    (hStep :
      Tendsto
        (fun k : ℕ ↦ ‖s k‖ / ‖e k‖)
        atTop
        (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦ ‖s k + u k‖ / ‖s k‖)
      atTop
      (nhds 0) := by
  -- Read the step-scale residual through the common error denominator.
  simpa using
    tendsto_div_of_shared_denominator
      (a := fun k : ℕ ↦ ‖s k + u k‖)
      (b := fun k : ℕ ↦ ‖s k‖)
      (c := fun k : ℕ ↦ ‖e k‖)
      (la := 0)
      (lb := 1)
      (hlb := by norm_num)
      hStepNe
      hErrorNe
      hResidual
      hStep

/-- Helper for Chapter05 Theorem 5.4.25: on the `Q`-superlinear branch, the frozen-Hessian
secant defect is little-`o` of the realized step norm itself. -/
lemma secantLinearizationRatio_tendsto_zero_overStep_of_qErrorRatio
    (G : MatrixN)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦ ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hqRatio : Tendsto (qErrorRatio x xStar 1) atTop (nhds 0))
    (hStepRatio :
      Tendsto
        (fun k : ℕ ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖)
        atTop
        (nhds 1))
    (hErrorNe : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ≠ 0)
    (hStepNe : ∀ᶠ k : ℕ in atTop, ‖x (k + 1) - x k‖ ≠ 0) :
    Tendsto
      (fun k : ℕ ↦
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
          ‖x (k + 1) - x k‖)
      atTop
      (nhds 0) := by
  have hSecantOverSum :
      Tendsto
        (fun k : ℕ ↦
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖))
        atTop
        (nhds 0) :=
    secantLinearizationRatio_tendsto_zero_overErrorSum
      (G := G) (x := x) (g := g) (xStar := xStar) hGradientRatio hErrorNe
  have hSumNe :
      ∀ᶠ k : ℕ in atTop,
        ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ ≠ 0 := by
    filter_upwards [hErrorNe] with k hk
    have hkPos : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) hk.symm
    linarith [norm_nonneg (x (k + 1) - xStar)]
  have hErrorSumOverError :
      Tendsto
        (fun k : ℕ ↦
          (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) / ‖x k - xStar‖)
        atTop
        (nhds 1) := by
    have hOneEq :
        (fun k : ℕ ↦ ‖x k - xStar‖ / ‖x k - xStar‖) =ᶠ[atTop]
          fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [hErrorNe] with k hk
      rw [div_self hk]
    have hOne :
        Tendsto
          (fun k : ℕ ↦ ‖x k - xStar‖ / ‖x k - xStar‖)
          atTop
          (nhds 1) := by
      exact Tendsto.congr' hOneEq.symm tendsto_const_nhds
    have hBase :
        Tendsto
          (fun k : ℕ ↦ qErrorRatio x xStar 1 k + ‖x k - xStar‖ / ‖x k - xStar‖)
          atTop
          (nhds (0 + 1)) := by
      simpa using hqRatio.add hOne
    simpa [qErrorRatio_apply, Real.rpow_one, add_div] using hBase
  have hErrorSumOverStep :
      Tendsto
        (fun k : ℕ ↦
          (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) / ‖x (k + 1) - x k‖)
        atTop
        (nhds 1) := by
    -- First compare both scales against the common denominator `‖x_k - x*‖`.
    simpa using
      tendsto_div_of_shared_denominator
        (a := fun k : ℕ ↦ ‖x (k + 1) - xStar‖ + ‖x k - xStar‖)
        (b := fun k : ℕ ↦ ‖x (k + 1) - x k‖)
        (c := fun k : ℕ ↦ ‖x k - xStar‖)
        (la := 1)
        (lb := 1)
        (hlb := by norm_num)
        hStepNe
        hErrorNe
        hErrorSumOverError
        hStepRatio
  have hRewrite :
      (fun k : ℕ ↦
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
          ‖x (k + 1) - x k‖) =ᶠ[atTop]
        fun k : ℕ ↦
          (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) *
            ((‖x (k + 1) - xStar‖ + ‖x k - xStar‖) / ‖x (k + 1) - x k‖) := by
    filter_upwards [hSumNe] with k hk
    field_simp [hk]
  have hMul :
      Tendsto
        (fun k : ℕ ↦
          (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) *
            ((‖x (k + 1) - xStar‖ + ‖x k - xStar‖) / ‖x (k + 1) - x k‖))
        atTop
        (nhds 0) := by
    simpa [zero_mul] using hSecantOverSum.mul hErrorSumOverStep
  exact Tendsto.congr' hRewrite.symm hMul

/-- Helper for Chapter05 Theorem 5.4.25: on the reverse branch, an eventual lower bound
`c * ‖x_k - xStar‖ ≤ ‖s_k‖` upgrades the secant linearization defect from the error-sum scale
to the step scale itself. -/
lemma secantLinearizationRatio_tendsto_zero_overStep_of_reverseLowerBound
    (G : MatrixN)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (s : ℕ → Point)
    (hStep : ∀ k : ℕ, s k = x (k + 1) - x k)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦ ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hErrorNe : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ≠ 0)
    (hStepNe : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hLower : ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * ‖x k - xStar‖ ≤ ‖s k‖) :
    Tendsto
      (fun k : ℕ ↦
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖)
      atTop
      (nhds 0) := by
  let e : ℕ → Point := fun k ↦ x k - xStar
  rcases hLower with ⟨c, hc_pos, hc⟩
  have hSecantOverSum :
      Tendsto
        (fun k : ℕ ↦
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖))
        atTop
        (nhds 0) :=
    secantLinearizationRatio_tendsto_zero_overErrorSum
      (G := G) (x := x) (g := g) (xStar := xStar) hGradientRatio hErrorNe
  have hNonneg :
      ∀ᶠ k : ℕ in atTop,
        0 ≤ ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖ := by
    filter_upwards [hStepNe] with k hk
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖ ≤
          (1 + 2 / c) *
            (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) := by
    filter_upwards [hStepNe, hc] with k hkStep hkLower
    have hkStepNormPos : 0 < ‖s k‖ := norm_pos_iff.mpr hkStep
    have hkError :
        ‖e k‖ ≤ ‖s k‖ / c := by
      have hkLower' : c * ‖e k‖ ≤ ‖s k‖ := by simpa [e] using hkLower
      exact (le_div_iff₀ hc_pos).2 <| by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hkLower'
    have hNextDecomp :
        x (k + 1) - xStar = s k + e k := by
      dsimp [e]
      rw [hStep k]
      abel
    have hErrorSumBound :
        ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ ≤ (1 + 2 / c) * ‖s k‖ := by
      calc
        ‖x (k + 1) - xStar‖ + ‖x k - xStar‖
            ≤ (‖s k‖ + ‖e k‖) + ‖e k‖ := by
                rw [hNextDecomp]
                gcongr
                exact norm_add_le _ _
        _ ≤ (‖s k‖ + ‖s k‖ / c) + ‖s k‖ / c := by
              gcongr
        _ = (1 + 2 / c) * ‖s k‖ := by ring
    have hErrorSumPos : 0 < ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := by
      calc
        0 < ‖s k‖ := hkStepNormPos
        _ ≤ ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := by
              rw [hNextDecomp]
              calc
                ‖s k‖ = ‖(s k + e k) - e k‖ := by abel_nf
                _ ≤ ‖s k + e k‖ + ‖e k‖ := norm_sub_le _ _
    have hRewrite :
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖
          =
            (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ / ‖s k‖) := by
      rw [hStep k]
    rw [hRewrite]
    have hDiv :
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ / ‖s k‖
          ≤
            ((1 + 2 / c) * ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖) /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
      have hScale :
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              ((1 + 2 / c) * ‖s k‖)
            ≤
              ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
                (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
        exact
          div_le_div_of_nonneg_left
            (norm_nonneg _)
            hErrorSumPos
            hErrorSumBound
      have hConstPos : 0 < 1 + 2 / c := by positivity
      calc
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ / ‖s k‖
            =
              (1 + 2 / c) *
                (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
                  ((1 + 2 / c) * ‖s k‖)) := by
                  field_simp [hConstPos.ne', hkStepNormPos.ne']
        _ ≤
            (1 + 2 / c) *
              (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
                (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) := by
                  exact mul_le_mul_of_nonneg_left hScale (by positivity)
        _ =
            ((1 + 2 / c) * ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖) /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
                field_simp [ne_of_gt hErrorSumPos]
    calc
      ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ / ‖s k‖
          ≤
            ((1 + 2 / c) * ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖) /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := hDiv
      _ = (1 + 2 / c) *
            (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)) := by
            field_simp [ne_of_gt hErrorSumPos]
  have hMajor :
      Tendsto
        (fun k : ℕ ↦
          (1 + 2 / c) *
            (‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
              (‖x (k + 1) - xStar‖ + ‖x k - xStar‖)))
        atTop
        (nhds 0) := by
    -- Multiply the error-sum estimate by the fixed reverse lower-bound constant once.
    simpa [zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 + 2 / c : ℝ)) atTop (nhds (1 + 2 / c))).mul
        hSecantOverSum
  exact squeeze_zero' hNonneg hBound hMajor

/-- Helper for Chapter05 Theorem 5.4.25: if the inverse-Hessian direction already tracks the
current error and the combined residual `s_k + u_k` is little-`o` of that same error scale, then
the next `Q`-error ratio also tends to zero. -/
lemma qErrorRatio_tendsto_zero_of_residual_and_inverseError
    (x : ℕ → Point)
    (xStar : Point)
    (u : ℕ → Point)
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hInverse :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    Tendsto (qErrorRatio x xStar 1) atTop (nhds 0) := by
  have hNonneg :
      ∀ᶠ k : ℕ in atTop, 0 ≤ qErrorRatio x xStar 1 k := by
    exact Eventually.of_forall fun k ↦ by
      change 0 ≤ ‖x (k + 1) - xStar‖ / Real.rpow ‖x k - xStar‖ (1 : ℝ)
      simpa using div_nonneg (norm_nonneg (x (k + 1) - xStar)) (norm_nonneg (x k - xStar))
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        qErrorRatio x xStar 1 k ≤
          ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ +
            (‖u k - (x k - xStar)‖ / ‖x k - xStar‖) := by
    refine Eventually.of_forall ?_
    intro k
    have hSplit :
        x (k + 1) - xStar =
          ((x (k + 1) - x k) + u k) - (u k - (x k - xStar)) := by
      -- Rewrite the next error as the combined residual minus the inverse-direction defect.
      abel
    have hNorm :
        ‖x (k + 1) - xStar‖ ≤
          ‖(x (k + 1) - x k) + u k‖ + ‖u k - (x k - xStar)‖ := by
      simpa [hSplit] using
        (norm_sub_le ((x (k + 1) - x k) + u k) (u k - (x k - xStar)))
    change ‖x (k + 1) - xStar‖ / Real.rpow ‖x k - xStar‖ (1 : ℝ) ≤
        ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ +
          (‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
    simpa using
      (show ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ≤
          ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ +
            (‖u k - (x k - xStar)‖ / ‖x k - xStar‖) from by
        calc
          ‖x (k + 1) - xStar‖ / ‖x k - xStar‖
              ≤ (‖(x (k + 1) - x k) + u k‖ + ‖u k - (x k - xStar)‖) / ‖x k - xStar‖ := by
                  exact div_le_div_of_nonneg_right hNorm (norm_nonneg _)
          _ = ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ +
                (‖u k - (x k - xStar)‖ / ‖x k - xStar‖) := by
                  simp [add_div])
  -- The next error is controlled by the sum of the residual and inverse-direction defects.
  exact squeeze_zero' hNonneg hBound (by simpa using hResidual.add hInverse)

/-- Helper for Chapter05 Theorem 5.4.25: if the inverse-Hessian direction differs from the
current error by little-`o` of the error norm, then its normalized norm converges to `1`. -/
lemma normInverseDirectionRatio_tendsto_one_of_inverseError
    (x : ℕ → Point)
    (xStar : Point)
    (u : ℕ → Point)
    (hErrorNe : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ≠ 0)
    (hInverse :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
  have hNormDist :
      Tendsto (fun k : ℕ ↦ dist (‖u k‖ / ‖x k - xStar‖) (1 : ℝ)) atTop (nhds 0) := by
    have hNonneg :
        ∀ᶠ k : ℕ in atTop, 0 ≤ dist (‖u k‖ / ‖x k - xStar‖) (1 : ℝ) := by
      exact Eventually.of_forall fun k ↦ dist_nonneg
    have hBound :
        ∀ᶠ k : ℕ in atTop,
          dist (‖u k‖ / ‖x k - xStar‖) (1 : ℝ) ≤
            ‖u k - (x k - xStar)‖ / ‖x k - xStar‖ := by
      filter_upwards [hErrorNe] with k hk
      have hRewrite :
          dist (‖u k‖ / ‖x k - xStar‖) (1 : ℝ) =
            |‖u k‖ - ‖x k - xStar‖| / ‖x k - xStar‖ := by
        rw [Real.dist_eq, show ‖u k‖ / ‖x k - xStar‖ - 1 =
            (‖u k‖ - ‖x k - xStar‖) / ‖x k - xStar‖ by field_simp [hk]]
        rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      rw [hRewrite]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (norm_nonneg _)
    exact squeeze_zero' hNonneg hBound hInverse
  -- Turn the distance-to-`1` statement into ordinary convergence.
  exact tendsto_iff_dist_tendsto_zero.2 hNormDist

/-- Helper for Chapter05 Theorem 5.4.25: the `Q`-superlinear error ratio and the inverse-Hessian
remainder force the combined residual `s_k + G⁻¹ g_k` to be little-`o` of the current error. -/
lemma stepPlusInverseDirectionResidual_tendsto_zero_of_qErrorRatio
    (x : ℕ → Point)
    (xStar : Point)
    (u : ℕ → Point)
    (hqRatio : Tendsto (qErrorRatio x xStar 1) atTop (nhds 0))
    (hInverse :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖)
      atTop
      (nhds 0) := by
  have hNonneg :
      ∀ᶠ k : ℕ in atTop, 0 ≤ ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        ‖(x (k + 1) - x k) + u k‖ / ‖x k - xStar‖ ≤
          qErrorRatio x xStar 1 k + (‖u k - (x k - xStar)‖ / ‖x k - xStar‖) := by
    refine Eventually.of_forall ?_
    intro k
    have hSplit :
        (x (k + 1) - x k) + u k = (x (k + 1) - xStar) + (u k - (x k - xStar)) := by
      -- Repackage the residual through the next error and the inverse-direction defect.
      abel
    rw [hSplit]
    calc
      ‖(x (k + 1) - xStar) + (u k - (x k - xStar))‖ / ‖x k - xStar‖
          ≤ (‖x (k + 1) - xStar‖ + ‖u k - (x k - xStar)‖) / ‖x k - xStar‖ := by
              exact div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = qErrorRatio x xStar 1 k + (‖u k - (x k - xStar)‖ / ‖x k - xStar‖) := by
            simp [qErrorRatio_apply, Real.rpow_one, add_div]
  -- The residual is squeezed between `0` and two terms already known to vanish.
  exact squeeze_zero' hNonneg hBound (by simpa using hqRatio.add hInverse)

/-- Helper for Chapter05 Theorem 5.4.25: if `vₖ - uₖ` is little-`o` of `uₖ`, then the normalized
pairing `⟪uₖ, vₖ⟫ / ‖uₖ‖²` tends to `1`. -/
lemma dotProductDivNormSq_tendsto_one_of_subRatio
    (u v : ℕ → Point)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hsub : Tendsto (fun k : ℕ ↦ ‖v k - u k‖ / ‖u k‖) atTop (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ))
      atTop
      (nhds 1) := by
  have hAbs :
      Tendsto
        (fun k : ℕ ↦ |dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ) - 1|)
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ k : ℕ in atTop,
          0 ≤ |dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ) - 1| := by
      exact Eventually.of_forall fun k ↦ abs_nonneg _
    have hBound :
        ∀ᶠ k : ℕ in atTop,
          |dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ) - 1| ≤
            ‖v k - u k‖ / ‖u k‖ := by
      filter_upwards [hu_ne] with k hk
      have hu_norm_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hk
      have hu_sq_pos : 0 < ‖u k‖ ^ (2 : ℕ) := by
        positivity
      have hNormSq :
          dotProduct (u k) (u k) = ‖u k‖ ^ (2 : ℕ) := by
        simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq (u k)).symm
      have hInnerBound :
          |dotProduct (u k) (v k - u k)| ≤ ‖u k‖ * ‖v k - u k‖ := by
        have hInnerEq :
            inner ℝ (u k) (v k - u k) = dotProduct (u k) (v k - u k) := by
          simpa [dotProduct, mul_comm] using
            EuclideanSpace.inner_eq_star_dotProduct (u k) (v k - u k)
        rw [← hInnerEq]
        simpa using abs_real_inner_le_norm (u k) (v k - u k)
      have hRewrite :
          |dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ) - 1| =
            |dotProduct (u k) (v k - u k)| / ‖u k‖ ^ (2 : ℕ) := by
        have hDotSplit :
            dotProduct (u k) (v k) = dotProduct (u k) (v k - u k) + ‖u k‖ ^ (2 : ℕ) := by
          calc
            dotProduct (u k) (v k)
                = dotProduct (u k) ((v k - u k) + u k) := by
                    congr 1
                    abel
            _ = dotProduct (u k) (v k - u k) + dotProduct (u k) (u k) := by
                  rw [dotProduct_add]
            _ = dotProduct (u k) (v k - u k) + ‖u k‖ ^ (2 : ℕ) := by
                  rw [hNormSq]
        calc
          |dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ) - 1|
              = |(dotProduct (u k) (v k) - ‖u k‖ ^ (2 : ℕ)) / ‖u k‖ ^ (2 : ℕ)| := by
                  field_simp [hu_sq_pos.ne']
          _ = |dotProduct (u k) (v k - u k) / ‖u k‖ ^ (2 : ℕ)| := by
                rw [hDotSplit]
                ring_nf
          _ = |dotProduct (u k) (v k - u k)| / ‖u k‖ ^ (2 : ℕ) := by
                rw [abs_div, abs_of_pos hu_sq_pos]
      rw [hRewrite]
      calc
        |dotProduct (u k) (v k - u k)| / ‖u k‖ ^ (2 : ℕ)
            ≤ (‖u k‖ * ‖v k - u k‖) / ‖u k‖ ^ (2 : ℕ) := by
                exact div_le_div_of_nonneg_right hInnerBound (by positivity)
        _ = ‖v k - u k‖ / ‖u k‖ := by
              field_simp [hu_norm_pos.ne']
    exact squeeze_zero' hNonneg hBound hsub
  have hDist :
      Tendsto
        (fun k : ℕ ↦
          dist (dotProduct (u k) (v k) / ‖u k‖ ^ (2 : ℕ)) 1)
        atTop
        (nhds 0) := by
    simpa [Real.dist_eq] using hAbs
  exact tendsto_iff_dist_tendsto_zero.2 hDist

/-- Helper for Chapter05 Theorem 5.4.25: a symmetric matrix can be moved from the left input of
the Euclidean dot product to the right input. -/
lemma dotProduct_move_toEuclideanLin_left
    {M : MatrixN}
    (hMsymm : M.IsSymm)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin M u) v =
      dotProduct u (Matrix.toEuclideanLin M v) := by
  -- Rewrite the left action through the transpose and then use symmetry.
  calc
    dotProduct (Matrix.toEuclideanLin M u) v
        = dotProduct u (Matrix.toEuclideanLin M.transpose v) := by
            rw [QuasiNewton.dotProduct_toEuclideanLin_eq_transpose]
    _ = dotProduct u (Matrix.toEuclideanLin M v) := by
          rw [hMsymm.eq]

/-- Helper for Chapter05 Theorem 5.4.25: a symmetric invertible weight preserves the Euclidean
dot product when one vector is transported by `S` and the other by `S⁻¹`. -/
lemma dotProduct_weightedTransport_eq
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      dotProduct s y := by
  have hCancel :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y) = y := by
    -- Collapse the inverse transport back to the original vector once.
    simpa using toEuclideanLin_inverse_cancel_right S hSdet y
  calc
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)
        = dotProduct s (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y)) := by
            simpa using
              dotProduct_move_toEuclideanLin_left hSsymm s (Matrix.toEuclideanLin S⁻¹ y)
    _ = dotProduct s y := by
          rw [hCancel]

/-- Helper for Chapter05 Theorem 5.4.25: if the Newton residual is little-`o` of `‖s_k‖` and the
frozen-Hessian secant defect is also little-`o` of `‖s_k‖`, then the source curvature scalar
`(-s_kᵀ g_k) / (s_kᵀ y_k)` converges to `1`. -/
lemma forwardWeightedCurvature_tendsto_one_of_smallResiduals
    (G : MatrixN)
    (s u y g : ℕ → Point)
    (h_posDef : G.PosDef)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hg : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k)
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ ‖s k + u k‖ / ‖s k‖)
        atTop
        (nhds 0))
    (hSecant :
      Tendsto
        (fun k : ℕ ↦ ‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖)
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (y k))
      atTop
      (nhds 1) := by
  let q : ℕ → ℝ := fun k ↦ dotProduct (s k) (Matrix.toEuclideanLin G (s k))
  have hDet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp h_posDef.isUnit
  have hqPos :
      ∀ᶠ k : ℕ in atTop, 0 < q k := by
    filter_upwards [hs_ne] with k hs
    simpa [q] using dotProductToEuclideanLin_pos_of_posDef h_posDef hs
  have hqNe :
      ∀ᶠ k : ℕ in atTop, q k ≠ 0 := by
    filter_upwards [hqPos] with k hk
    exact hk.ne'
  have hNumeratorModel :
      Tendsto (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / q k) atTop (nhds 1) := by
    have hAbs :
        Tendsto
          (fun k : ℕ ↦ |(-dotProduct (s k) (g k)) / q k - 1|)
          atTop
          (nhds 0) := by
      have hNonneg :
          ∀ᶠ k : ℕ in atTop, 0 ≤ |(-dotProduct (s k) (g k)) / q k - 1| := by
        exact Eventually.of_forall fun k ↦ abs_nonneg _
      have hBound :
          ∀ᶠ k : ℕ in atTop,
            |(-dotProduct (s k) (g k)) / q k - 1| ≤
              (‖G‖ * Matrix.trace G⁻¹) * (‖s k + u k‖ / ‖s k‖) := by
        filter_upwards [hs_ne, hqPos] with k hs hkPos
        have hs_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
        have hLowerBase :
            ‖s k‖ ^ (2 : ℕ) ≤ Matrix.trace G⁻¹ * q k := by
          have hInvInv : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv (A := G) hDet
          simpa [show q k = dotProduct (s k) (Matrix.toEuclideanLin G (s k)) by rfl, hInvInv] using
            normSq_le_trace_mul_inverseQuadratic_of_posDef
              (B := G⁻¹)
              h_posDef.inv
              (s k)
        have hNumeratorDiff :
            (-dotProduct (s k) (g k)) - q k =
              -dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k)) := by
          rw [show g k = Matrix.toEuclideanLin G (u k) by simpa using (hg k).symm]
          have hMapAdd :
              Matrix.toEuclideanLin G (s k + u k) =
                Matrix.toEuclideanLin G (s k) + Matrix.toEuclideanLin G (u k) := by
            exact (Matrix.toEuclideanLin G).map_add (s k) (u k)
          calc
            -dotProduct (s k) (Matrix.toEuclideanLin G (u k)) -
                dotProduct (s k) (Matrix.toEuclideanLin G (s k))
                =
                  -(dotProduct (s k) (Matrix.toEuclideanLin G (s k)) +
                    dotProduct (s k) (Matrix.toEuclideanLin G (u k))) := by
                      ring
            _ = -dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k)) := by
                  rw [hMapAdd]
                  simp [dotProduct_add]
        have hLower :
            ‖s k‖ ^ (2 : ℕ) / q k ≤ Matrix.trace G⁻¹ := by
          exact (div_le_iff₀ hkPos).2 hLowerBase
        have hInnerEq :
            inner ℝ (s k) (Matrix.toEuclideanLin G (s k + u k)) =
              dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k)) := by
          simpa [dotProduct, mul_comm] using
            EuclideanSpace.inner_eq_star_dotProduct
              (s k)
              (Matrix.toEuclideanLin G (s k + u k))
        have hInnerBound :
            |dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k))| ≤
              ‖G‖ * ‖s k‖ * ‖s k + u k‖ := by
          have hInner :
              |dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k))| ≤
                ‖s k‖ * ‖Matrix.toEuclideanLin G (s k + u k)‖ := by
            rw [← hInnerEq]
            simpa using abs_real_inner_le_norm (s k) (Matrix.toEuclideanLin G (s k + u k))
          have hApply :
              ‖Matrix.toEuclideanLin G (s k + u k)‖ ≤ ‖G‖ * ‖s k + u k‖ := by
            exact Matrix.l2_opNorm_mulVec G (s k + u k)
          calc
            |dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k))|
                ≤ ‖s k‖ * ‖Matrix.toEuclideanLin G (s k + u k)‖ := hInner
            _ ≤ ‖s k‖ * (‖G‖ * ‖s k + u k‖) := by
                  gcongr
            _ = ‖G‖ * ‖s k‖ * ‖s k + u k‖ := by
                  ring
        have hFactor :
            (‖s k‖ * ‖s k + u k‖) / q k =
              (‖s k‖ ^ (2 : ℕ) / q k) * (‖s k + u k‖ / ‖s k‖) := by
          field_simp [hkPos.ne', hs_pos.ne']
        calc
          |(-dotProduct (s k) (g k)) / q k - 1|
              = |((-dotProduct (s k) (g k)) - q k) / q k| := by
                  field_simp [hkPos.ne']
          _ = |dotProduct (s k) (Matrix.toEuclideanLin G (s k + u k))| / q k := by
                rw [hNumeratorDiff, abs_div, abs_of_pos hkPos, abs_neg]
          _ ≤ (‖G‖ * ‖s k‖ * ‖s k + u k‖) / q k := by
                exact div_le_div_of_nonneg_right hInnerBound hkPos.le
          _ = ‖G‖ * ((‖s k‖ * ‖s k + u k‖) / q k) := by ring
          _ = ‖G‖ * ((‖s k‖ ^ (2 : ℕ) / q k) * (‖s k + u k‖ / ‖s k‖)) := by
                rw [hFactor]
          _ ≤ ‖G‖ * (Matrix.trace G⁻¹ * (‖s k + u k‖ / ‖s k‖)) := by
                apply mul_le_mul_of_nonneg_left
                · exact
                    mul_le_mul_of_nonneg_right
                      hLower
                      (div_nonneg (norm_nonneg _) (norm_nonneg _))
                exact norm_nonneg _
          _ = (‖G‖ * Matrix.trace G⁻¹) * (‖s k + u k‖ / ‖s k‖) := by
                ring
      have hMajor :
          Tendsto
            (fun k : ℕ ↦ (‖G‖ * Matrix.trace G⁻¹) * (‖s k + u k‖ / ‖s k‖))
            atTop
            (nhds 0) := by
        simpa [zero_mul] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ ↦ ‖G‖ * Matrix.trace G⁻¹) atTop
              (nhds (‖G‖ * Matrix.trace G⁻¹))).mul hResidual
      exact squeeze_zero' hNonneg hBound hMajor
    exact tendsto_iff_dist_tendsto_zero.2 <| by
      simpa [Real.dist_eq] using hAbs
  have hDenominatorModel :
      Tendsto (fun k : ℕ ↦ dotProduct (s k) (y k) / q k) atTop (nhds 1) := by
    have hAbs :
        Tendsto
          (fun k : ℕ ↦ |dotProduct (s k) (y k) / q k - 1|)
          atTop
          (nhds 0) := by
      have hNonneg :
          ∀ᶠ k : ℕ in atTop, 0 ≤ |dotProduct (s k) (y k) / q k - 1| := by
        exact Eventually.of_forall fun k ↦ abs_nonneg _
      have hBound :
          ∀ᶠ k : ℕ in atTop,
            |dotProduct (s k) (y k) / q k - 1| ≤
              Matrix.trace G⁻¹ * (‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖) := by
        filter_upwards [hs_ne, hqPos] with k hs hkPos
        have hs_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
        have hLowerBase :
            ‖s k‖ ^ (2 : ℕ) ≤ Matrix.trace G⁻¹ * q k := by
          have hInvInv : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv (A := G) hDet
          simpa [show q k = dotProduct (s k) (Matrix.toEuclideanLin G (s k)) by rfl, hInvInv] using
            normSq_le_trace_mul_inverseQuadratic_of_posDef
              (B := G⁻¹)
              h_posDef.inv
              (s k)
        have hLower :
            ‖s k‖ ^ (2 : ℕ) / q k ≤ Matrix.trace G⁻¹ := by
          exact (div_le_iff₀ hkPos).2 hLowerBase
        have hDiff :
            dotProduct (s k) (y k) - q k =
              dotProduct (s k) (y k - Matrix.toEuclideanLin G (s k)) := by
          rw [show q k = dotProduct (s k) (Matrix.toEuclideanLin G (s k)) by rfl, dotProduct_sub]
        have hInnerEq :
            inner ℝ (s k) (y k - Matrix.toEuclideanLin G (s k)) =
              dotProduct (s k) (y k - Matrix.toEuclideanLin G (s k)) := by
          simpa [dotProduct, mul_comm] using
            EuclideanSpace.inner_eq_star_dotProduct
              (s k)
              (y k - Matrix.toEuclideanLin G (s k))
        have hInnerBound :
            |dotProduct (s k) (y k - Matrix.toEuclideanLin G (s k))| ≤
              ‖s k‖ * ‖y k - Matrix.toEuclideanLin G (s k)‖ := by
          rw [← hInnerEq]
          simpa using abs_real_inner_le_norm (s k) (y k - Matrix.toEuclideanLin G (s k))
        have hFactor :
            (‖s k‖ * ‖y k - Matrix.toEuclideanLin G (s k)‖) / q k =
              (‖s k‖ ^ (2 : ℕ) / q k) * (‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖) := by
          field_simp [hkPos.ne', hs_pos.ne']
        calc
          |dotProduct (s k) (y k) / q k - 1|
              = |(dotProduct (s k) (y k) - q k) / q k| := by
                  field_simp [hkPos.ne']
          _ = |dotProduct (s k) (y k - Matrix.toEuclideanLin G (s k))| / q k := by
                rw [hDiff, abs_div, abs_of_pos hkPos]
          _ ≤ (‖s k‖ * ‖y k - Matrix.toEuclideanLin G (s k)‖) / q k := by
                exact div_le_div_of_nonneg_right hInnerBound hkPos.le
          _ = ((‖s k‖ * ‖y k - Matrix.toEuclideanLin G (s k)‖) / q k) := by rfl
          _ = (‖s k‖ ^ (2 : ℕ) / q k) * (‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖) := by
                rw [hFactor]
          _ ≤ Matrix.trace G⁻¹ * (‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖) := by
                exact
                  mul_le_mul_of_nonneg_right
                    hLower
                    (div_nonneg (norm_nonneg _) (norm_nonneg _))
      have hMajor :
          Tendsto
            (fun k : ℕ ↦ Matrix.trace G⁻¹ * (‖y k - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖))
            atTop
            (nhds 0) := by
        simpa [zero_mul] using
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ ↦ Matrix.trace G⁻¹) atTop (nhds (Matrix.trace G⁻¹))).mul hSecant
      exact squeeze_zero' hNonneg hBound hMajor
    exact tendsto_iff_dist_tendsto_zero.2 <| by
      simpa [Real.dist_eq] using hAbs
  have hDenominatorNe :
      ∀ᶠ k : ℕ in atTop, dotProduct (s k) (y k) ≠ 0 := by
    filter_upwards
      [hDenominatorModel.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    intro hZero
    rw [hZero, zero_div] at hk
    linarith
  simpa [q] using
    tendsto_div_of_shared_denominator
      (a := fun k : ℕ ↦ -dotProduct (s k) (g k))
      (b := fun k : ℕ ↦ dotProduct (s k) (y k))
      (c := q)
      (la := 1)
      (lb := 1)
      (hlb := by norm_num)
      hDenominatorNe
      hqNe
      hNumeratorModel
      hDenominatorModel

/-- Helper for Chapter05 Theorem 5.4.25: once the cosine itself tends to `1` and the inverse
direction has asymptotically the same norm as the realized step, Lemma 5.4.5 turns the angle and
norm defects into a direct little-`o` bound for `s_k + u_k` on the step scale. -/
lemma stepPlusInverseResidual_over_step_tendsto_zero_of_cos_and_normRatio
    (s u : ℕ → Point)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hCos :
      Tendsto
        (fun k : ℕ ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k)))
        atTop
        (nhds 1))
    (hNormRatio :
      Tendsto
        (fun k : ℕ ↦ ‖u k‖ / ‖s k‖)
        atTop
        (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦ ‖s k + u k‖ / ‖s k‖)
      atTop
      (nhds 0) := by
  let angleDefect : ℕ → ℝ := fun k ↦
    1 - (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ)
  let alpha : ℕ → ℝ := fun k ↦ |1 - ‖u k‖ / ‖s k‖| + Real.sqrt (angleDefect k)
  have hCosSq :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1) := by
    simpa using hCos.pow 2
  have hAngleDefect :
      Tendsto angleDefect atTop (nhds 0) := by
    -- Rewrite the squared-cosine defect as `1 - cos²` before taking its limit.
    simpa [angleDefect, sub_eq_add_neg] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hCosSq
  have hAngleDefectSqrt :
      Tendsto (fun k : ℕ ↦ Real.sqrt (angleDefect k)) atTop (nhds 0) := by
    -- The square-root defect is continuous at `0`, so it has the same vanishing limit.
    change Tendsto (((fun x : ℝ ↦ Real.sqrt x) ∘ angleDefect)) atTop (nhds 0)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hAngleDefect)
  have hNormDefect :
      Tendsto (fun k : ℕ ↦ |1 - ‖u k‖ / ‖s k‖|) atTop (nhds 0) := by
    -- The norm-ratio defect is just the absolute distance from the known limit `1`.
    simpa [sub_eq_add_neg] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hNormRatio).abs
  have hAlpha :
      Tendsto alpha atTop (nhds 0) := by
    -- Add the norm defect and the angular defect into one control parameter.
    simpa [alpha] using hNormDefect.add hAngleDefectSqrt
  have hNonneg :
      ∀ᶠ k : ℕ in atTop, 0 ≤ ‖s k + u k‖ / ‖s k‖ := by
    filter_upwards [hs_ne] with k hk
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hBound :
      ∀ᶠ k : ℕ in atTop, ‖s k + u k‖ / ‖s k‖ ≤ 3 * alpha k := by
    have hEventuallyCosPos :
        ∀ᶠ k : ℕ in atTop, 0 < Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
      exact hCos.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hs_ne, hu_ne, hEventuallyCosPos] with k hs hu hcos_pos
    have hs_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
    have hs_ne' : ‖s k‖ ≠ 0 := hs_pos.ne'
    have hu_ne' : ‖u k‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hCosEq :
        inner ℝ (s k) (-u k) =
          Real.cos (InnerProductGeometry.angle (s k) (-u k)) * (‖s k‖ * ‖u k‖) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (InnerProductGeometry.cos_angle_mul_norm_mul_norm (s k) (-u k)).symm
    have hInnerPos :
        0 < inner ℝ (s k) (-u k) := by
      rw [hCosEq]
      positivity
    have hNormalizedInnerEq :
        inner ℝ (s k) (-u k) / (‖s k‖ * ‖-u k‖) =
          Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
      calc
        inner ℝ (s k) (-u k) / (‖s k‖ * ‖-u k‖)
            =
              (Real.cos (InnerProductGeometry.angle (s k) (-u k)) * (‖s k‖ * ‖u k‖)) /
                (‖s k‖ * ‖-u k‖) := by
                  rw [hCosEq]
        _ = Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
              rw [norm_neg]
              field_simp [hs_ne', hu_ne']
    have hAngleDefectNonneg :
        0 ≤ angleDefect k := by
      have hCosAbs : |Real.cos (InnerProductGeometry.angle (s k) (-u k))| ≤ 1 :=
        Real.abs_cos_le_one _
      have hSqLe :
          (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ) ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.cos (InnerProductGeometry.angle (s k) (-u k))), hCosAbs]
      exact sub_nonneg.mpr hSqLe
    have hNormControl :
        |1 - ‖-u k‖ / ‖s k‖| ≤ alpha k := by
      rw [norm_neg]
      have hSqrtNonneg : 0 ≤ Real.sqrt (angleDefect k) := Real.sqrt_nonneg _
      exact le_add_of_nonneg_right hSqrtNonneg
    have hAngleControl :
        1 - (inner ℝ (s k) (-u k) / (‖s k‖ * ‖-u k‖)) ^ (2 : ℕ) ≤ alpha k ^ (2 : ℕ) := by
      rw [hNormalizedInnerEq]
      have hSqrtNonneg : 0 ≤ Real.sqrt (angleDefect k) := Real.sqrt_nonneg _
      have hSqrtSq : (Real.sqrt (angleDefect k)) ^ (2 : ℕ) = angleDefect k := by
        simpa [pow_two] using Real.sq_sqrt hAngleDefectNonneg
      have hLe : angleDefect k ≤ alpha k ^ (2 : ℕ) := by
        calc
          angleDefect k = (Real.sqrt (angleDefect k)) ^ (2 : ℕ) := hSqrtSq.symm
          _ ≤ alpha k ^ (2 : ℕ) := by
                have hAlphaGe : Real.sqrt (angleDefect k) ≤ alpha k := by
                  dsimp [alpha]
                  nlinarith [abs_nonneg (1 - ‖u k‖ / ‖s k‖), Real.sqrt_nonneg (angleDefect k)]
                nlinarith [hAlphaGe, Real.sqrt_nonneg (angleDefect k)]
      exact hLe
    have hCore :
        ‖s k - (-u k)‖ ≤ (3 * alpha k) * ‖s k‖ := by
      -- Apply the abstract converse-geometry estimate from Lemma 5.4.5 at this single stage.
      exact
        norm_sub_le_three_mul_of_inner_pos_and_controls
          (u := s k)
          (v := -u k)
          (α := alpha k)
          hInnerPos
          hNormControl
          hAngleControl
    have hDiv :
        ‖s k + u k‖ / ‖s k‖ ≤ 3 * alpha k := by
      rw [show ‖s k + u k‖ = ‖s k - (-u k)‖ by simp]
      exact (div_le_iff₀ hs_pos).2 (by simpa [mul_assoc] using hCore)
    exact hDiv
  have hMajor :
      Tendsto (fun k : ℕ ↦ 3 * alpha k) atTop (nhds 0) := by
    -- The step-scale residual is dominated by a control parameter that vanishes.
    simpa [alpha, zero_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (3 : ℝ)) atTop (nhds 3)).mul hAlpha
  exact squeeze_zero' hNonneg hBound hMajor

/-- Helper for Chapter05 Theorem 5.4.25: the source angle-squared limit forces the normalized
Newton direction `-u_k / ‖u_k‖` to be asymptotically equal to the cosine multiple of the
normalized step `s_k / ‖s_k‖`. -/
lemma normalizedDirectionResidual_tendsto_zero_of_angleSq
    (s u : ℕ → Point)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦
        ‖((‖u k‖)⁻¹ • (-u k)) -
            (Real.cos (InnerProductGeometry.angle (s k) (-u k))) • ((‖s k‖)⁻¹ • s k)‖)
      atTop
      (nhds 0) := by
  let c : ℕ → ℝ := fun k ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k))
  have hAngleDefect :
      Tendsto (fun k : ℕ ↦ 1 - (c k) ^ (2 : ℕ)) atTop (nhds 0) := by
    -- Rewrite the source angle condition as a vanishing `1 - cos²` defect.
    simpa [c, sub_eq_add_neg] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hAngle
  have hAngleDefectSqrt :
      Tendsto (fun k : ℕ ↦ Real.sqrt (1 - (c k) ^ (2 : ℕ))) atTop (nhds 0) := by
    -- The square-root defect has the same limit because `sqrt` is continuous at `0`.
    change Tendsto (((fun x : ℝ ↦ Real.sqrt x) ∘ fun k : ℕ ↦ 1 - (c k) ^ (2 : ℕ)))
      atTop (nhds 0)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hAngleDefect)
  have hRewrite :
      (fun k : ℕ ↦
        ‖((‖u k‖)⁻¹ • (-u k)) - c k • ((‖s k‖)⁻¹ • s k)‖) =ᶠ[atTop]
        fun k : ℕ ↦ Real.sqrt (1 - (c k) ^ (2 : ℕ)) := by
    filter_upwards [hs_ne, hu_ne] with k hs hu
    have hs_norm_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
    have hu_norm_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hu
    have hNormStep :
        ‖(‖s k‖)⁻¹ • s k‖ = 1 := by
      calc
        ‖(‖s k‖)⁻¹ • s k‖ = ‖(‖s k‖)⁻¹‖ * ‖s k‖ := norm_smul _ _
        _ = |(‖s k‖)⁻¹| * ‖s k‖ := by rw [Real.norm_eq_abs]
        _ = 1 := by
              rw [abs_inv, abs_of_pos hs_norm_pos]
              field_simp [hs_norm_pos.ne']
    have hNormNewton :
        ‖(‖u k‖)⁻¹ • (-u k)‖ = 1 := by
      calc
        ‖(‖u k‖)⁻¹ • (-u k)‖ = ‖(‖u k‖)⁻¹‖ * ‖-u k‖ := norm_smul _ _
        _ = |(‖u k‖)⁻¹| * ‖-u k‖ := by rw [Real.norm_eq_abs]
        _ = 1 := by
              rw [norm_neg, abs_inv, abs_of_pos hu_norm_pos]
              field_simp [hu_norm_pos.ne']
    have hInner :
        inner ℝ ((‖u k‖)⁻¹ • (-u k)) ((‖s k‖)⁻¹ • s k) = c k := by
      have hCos :
          inner ℝ (s k) (-u k) = c k * (‖s k‖ * ‖u k‖) := by
        simpa [c, mul_comm, mul_left_comm, mul_assoc] using
          (InnerProductGeometry.cos_angle_mul_norm_mul_norm (s k) (-u k)).symm
      calc
        inner ℝ ((‖u k‖)⁻¹ • (-u k)) ((‖s k‖)⁻¹ • s k)
            = ((‖u k‖)⁻¹ * (‖s k‖)⁻¹) * inner ℝ (-u k) (s k) := by
                simp [inner_smul_left, inner_smul_right, mul_comm, mul_left_comm]
        _ = ((‖u k‖)⁻¹ * (‖s k‖)⁻¹) * inner ℝ (s k) (-u k) := by
              rw [real_inner_comm]
        _ = ((‖u k‖)⁻¹ * (‖s k‖)⁻¹) * (c k * (‖s k‖ * ‖u k‖)) := by
              rw [hCos]
        _ = c k := by
              field_simp [hs_norm_pos.ne', hu_norm_pos.ne']
    have hSq :
        ‖((‖u k‖)⁻¹ • (-u k)) - c k • ((‖s k‖)⁻¹ • s k)‖ ^ (2 : ℕ) =
          1 - (c k) ^ (2 : ℕ) := by
      have hNormScaled :
          ‖c k • ((‖s k‖)⁻¹ • s k)‖ ^ (2 : ℕ) = (c k) ^ (2 : ℕ) := by
        rw [norm_smul, hNormStep, mul_one, Real.norm_eq_abs, sq_abs]
      calc
        ‖((‖u k‖)⁻¹ • (-u k)) - c k • ((‖s k‖)⁻¹ • s k)‖ ^ (2 : ℕ)
            =
              ‖(‖u k‖)⁻¹ • (-u k)‖ ^ (2 : ℕ) -
                2 * inner ℝ ((‖u k‖)⁻¹ • (-u k)) (c k • ((‖s k‖)⁻¹ • s k)) +
                ‖c k • ((‖s k‖)⁻¹ • s k)‖ ^ (2 : ℕ) := by
                  simpa using
                    normSubSqReal ((‖u k‖)⁻¹ • (-u k)) (c k • ((‖s k‖)⁻¹ • s k))
        _ = 1 - (c k) ^ (2 : ℕ) := by
              rw [hNormNewton, inner_smul_right, hInner, hNormScaled]
              ring
    have hNonneg : 0 ≤ 1 - (c k) ^ (2 : ℕ) := by
      have hCosAbs : |c k| ≤ 1 := by
        simpa [c] using Real.abs_cos_le_one (InnerProductGeometry.angle (s k) (-u k))
      nlinarith
    have hSqrtEq := congrArg Real.sqrt hSq
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), hNonneg] using hSqrtEq
  exact Tendsto.congr' hRewrite.symm hAngleDefectSqrt

/-- Helper for Chapter05 Theorem 5.4.25: the frozen-Hessian weighted unit-direction factor differs
from the cosine term by a quantity controlled by the normalized-direction residual. -/
lemma weightedDirectionSubCosAbs_tendsto_zero_of_angleSq
    (G : MatrixN)
    (s u : ℕ → Point)
    (h_posDef : G.PosDef)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦
        |dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖u k‖)⁻¹ • (-u k))) /
            dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖s k‖)⁻¹ • s k)) -
          Real.cos (InnerProductGeometry.angle (s k) (-u k))|)
      atTop
      (nhds 0) := by
  let c : ℕ → ℝ := fun k ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k))
  let a : ℕ → Point := fun k ↦ (‖s k‖)⁻¹ • s k
  let b : ℕ → Point := fun k ↦ (‖u k‖)⁻¹ • (-u k)
  let weightedDir : ℕ → ℝ := fun k ↦
    dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
      dotProduct (a k) (Matrix.toEuclideanLin G (a k))
  have hNormalizedDirectionResidual :
      Tendsto
        (fun k : ℕ ↦ ‖b k - c k • a k‖)
        atTop
        (nhds 0) := by
    -- The source angle-squared limit already controls the normalized direction defect.
    simpa [a, b, c] using
      normalizedDirectionResidual_tendsto_zero_of_angleSq
        (s := s)
        (u := u)
        hs_ne
        hu_ne
        hAngle
  have hNonneg :
      ∀ᶠ k : ℕ in atTop, 0 ≤ |weightedDir k - c k| := by
    exact Eventually.of_forall fun k ↦ abs_nonneg _
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        |weightedDir k - c k| ≤ (‖G‖ * Matrix.trace G⁻¹) * ‖b k - c k • a k‖ := by
    filter_upwards [hs_ne, hu_ne] with k hs hu
    have hs_norm_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
    have hu_norm_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hu
    have ha_ne : a k ≠ 0 := by
      dsimp [a]
      exact smul_ne_zero (inv_ne_zero hs_norm_pos.ne') hs
    have hDenPos :
        0 < dotProduct (a k) (Matrix.toEuclideanLin G (a k)) :=
      dotProductToEuclideanLin_pos_of_posDef h_posDef ha_ne
    have hNormA : ‖a k‖ = 1 := by
      dsimp [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_norm_pos)]
      field_simp [hs_norm_pos.ne']
    have hDet : IsUnit G.det :=
      (Matrix.isUnit_iff_isUnit_det G).mp h_posDef.isUnit
    have hDenLowerBase :
        ‖a k‖ ^ (2 : ℕ) ≤
          Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      have hInvInv : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv (A := G) hDet
      simpa [hInvInv] using
        normSq_le_trace_mul_inverseQuadratic_of_posDef
          (B := G⁻¹)
          h_posDef.inv
          (a k)
    have hDenLower :
        1 ≤ Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      simpa [hNormA] using hDenLowerBase
    have hNumRewrite :
        dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k)) =
          dotProduct (a k) (Matrix.toEuclideanLin G (b k)) -
            c k * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      simp [dotProduct_sub, dotProduct_smul, map_sub, map_smul]
    have hDiffEq :
        weightedDir k - c k =
          dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k)) /
            dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      calc
        weightedDir k - c k
            =
              dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
                dotProduct (a k) (Matrix.toEuclideanLin G (a k)) - c k := by
                  rfl
        _ =
            (dotProduct (a k) (Matrix.toEuclideanLin G (b k)) -
                c k * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) /
              dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                field_simp [hDenPos.ne']
        _ =
            dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k)) /
              dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                rw [hNumRewrite]
    have hInnerEq :
        inner ℝ (a k) (Matrix.toEuclideanLin G (b k - c k • a k)) =
          dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k)) := by
      simpa [dotProduct, mul_comm] using
        EuclideanSpace.inner_eq_star_dotProduct
          (a k)
          (Matrix.toEuclideanLin G (b k - c k • a k))
    have hInnerBound :
        |dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k))| ≤
          ‖G‖ * ‖b k - c k • a k‖ := by
      have hInner :
          |dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k))| ≤
            ‖a k‖ * ‖Matrix.toEuclideanLin G (b k - c k • a k)‖ := by
        rw [← hInnerEq]
        simpa using abs_real_inner_le_norm
          (a k)
          (Matrix.toEuclideanLin G (b k - c k • a k))
      have hApply :
          ‖Matrix.toEuclideanLin G (b k - c k • a k)‖ ≤
            ‖G‖ * ‖b k - c k • a k‖ := by
        exact Matrix.l2_opNorm_mulVec G (b k - c k • a k)
      calc
        |dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k))|
            ≤ ‖a k‖ * ‖Matrix.toEuclideanLin G (b k - c k • a k)‖ := hInner
        _ ≤ ‖a k‖ * (‖G‖ * ‖b k - c k • a k‖) := by
              gcongr
        _ = ‖G‖ * ‖b k - c k • a k‖ := by
              rw [hNormA]
              ring
    have hScaledBound :
        ‖G‖ * ‖b k - c k • a k‖ ≤
          (‖G‖ * (Matrix.trace G⁻¹ *
            dotProduct (a k) (Matrix.toEuclideanLin G (a k)))) * ‖b k - c k • a k‖ := by
      calc
        ‖G‖ * ‖b k - c k • a k‖ = (‖G‖ * ‖b k - c k • a k‖) * 1 := by
              ring
        _ ≤
            (‖G‖ * ‖b k - c k • a k‖) *
              (Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
                gcongr
        _ =
            (‖G‖ * (Matrix.trace G⁻¹ *
              dotProduct (a k) (Matrix.toEuclideanLin G (a k)))) * ‖b k - c k • a k‖ := by
                ring
    rw [hDiffEq, abs_div, abs_of_pos hDenPos]
    calc
      |dotProduct (a k) (Matrix.toEuclideanLin G (b k - c k • a k))| /
          dotProduct (a k) (Matrix.toEuclideanLin G (a k))
          ≤ (‖G‖ * ‖b k - c k • a k‖) /
              dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                exact div_le_div_of_nonneg_right hInnerBound hDenPos.le
      _ ≤
          ((‖G‖ * (Matrix.trace G⁻¹ *
            dotProduct (a k) (Matrix.toEuclideanLin G (a k)))) * ‖b k - c k • a k‖) /
              dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                exact div_le_div_of_nonneg_right hScaledBound hDenPos.le
      _ = (‖G‖ * Matrix.trace G⁻¹) * ‖b k - c k • a k‖ := by
            field_simp [hDenPos.ne']
  have hMajor :
      Tendsto
        (fun k : ℕ ↦ (‖G‖ * Matrix.trace G⁻¹) * ‖b k - c k • a k‖)
        atTop
        (nhds 0) := by
    -- The weighted-direction discrepancy is controlled by the normalized direction defect.
    simpa [zero_mul] using
      (tendsto_const_nhds :
        Tendsto
          (fun _ : ℕ ↦ ‖G‖ * Matrix.trace G⁻¹)
          atTop
          (nhds (‖G‖ * Matrix.trace G⁻¹))).mul hNormalizedDirectionResidual
  exact squeeze_zero' hNonneg hBound hMajor

/-- Helper for Chapter05 Theorem 5.4.25: the weighted unit-direction factor built from the
positive-definite frozen Hessian has the same squared limit as the source cosine term. -/
lemma weightedDirectionSq_tendsto_one_of_angleSq
    (G : MatrixN)
    (s u : ℕ → Point)
    (h_posDef : G.PosDef)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1)) :
    Tendsto
      (fun k : ℕ ↦
        (dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖u k‖)⁻¹ • (-u k))) /
            dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖s k‖)⁻¹ • s k))) ^
          (2 : ℕ))
      atTop
      (nhds 1) := by
  let c : ℕ → ℝ := fun k ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k))
  let a : ℕ → Point := fun k ↦ (‖s k‖)⁻¹ • s k
  let b : ℕ → Point := fun k ↦ (‖u k‖)⁻¹ • (-u k)
  let weightedDir : ℕ → ℝ := fun k ↦
    dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
      dotProduct (a k) (Matrix.toEuclideanLin G (a k))
  have hWeightedDirSubCosAbs :
      Tendsto (fun k : ℕ ↦ |weightedDir k - c k|) atTop (nhds 0) := by
    simpa [weightedDir, a, b, c] using
      weightedDirectionSubCosAbs_tendsto_zero_of_angleSq
        (G := G)
        (s := s)
        (u := u)
        h_posDef
        hs_ne
        hu_ne
        hAngle
  have hWeightedDirSqDiff :
      Tendsto
        (fun k : ℕ ↦ weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ k : ℕ in atTop, 0 ≤ |weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ)| := by
      exact Eventually.of_forall fun k ↦ abs_nonneg _
    have hSmallDiff :
        ∀ᶠ k : ℕ in atTop, |weightedDir k - c k| < 1 := by
      exact hWeightedDirSubCosAbs.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) > 0))
    have hBound :
        ∀ᶠ k : ℕ in atTop,
          |weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ)| ≤ 3 * |weightedDir k - c k| := by
      filter_upwards [hSmallDiff] with k hk
      have hCosAbs : |c k| ≤ 1 := by
        simpa [c] using Real.abs_cos_le_one (InnerProductGeometry.angle (s k) (-u k))
      have hPlusBound :
          |weightedDir k + c k| ≤ 3 := by
        have hDecomp :
            weightedDir k + c k = (weightedDir k - c k) + 2 * c k := by
          ring
        have hTwoBound : |2 * c k| ≤ 2 := by
          calc
            |2 * c k| = 2 * |c k| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ ≤ 2 * 1 := by
                  gcongr
            _ = 2 := by ring
        rw [hDecomp]
        calc
          |(weightedDir k - c k) + 2 * c k|
              ≤ |weightedDir k - c k| + |2 * c k| := abs_add_le _ _
          _ ≤ 1 + 2 := by
                linarith
          _ = 3 := by norm_num
      have hFact :
          weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ) =
            (weightedDir k - c k) * (weightedDir k + c k) := by
        ring
      calc
        |weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ)|
            = |weightedDir k - c k| * |weightedDir k + c k| := by
                rw [hFact, abs_mul]
        _ ≤ |weightedDir k - c k| * 3 := by
              gcongr
        _ = 3 * |weightedDir k - c k| := by ring
    have hMajor :
        Tendsto (fun k : ℕ ↦ 3 * |weightedDir k - c k|) atTop (nhds 0) := by
      simpa [zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (3 : ℝ)) atTop (nhds 3)).mul
          hWeightedDirSubCosAbs
    exact tendsto_iff_dist_tendsto_zero.2 <| by
      simpa [Real.dist_eq] using squeeze_zero' hNonneg hBound hMajor
  have hWeightedDirSq :
      Tendsto (fun k : ℕ ↦ weightedDir k ^ (2 : ℕ)) atTop (nhds 1) := by
    have hAngleC :
        Tendsto (fun k : ℕ ↦ c k ^ (2 : ℕ)) atTop (nhds 1) := by
      simpa [c] using hAngle
    have hRewrite :
        (fun k : ℕ ↦ weightedDir k ^ (2 : ℕ)) =ᶠ[atTop]
          fun k : ℕ ↦ (weightedDir k ^ (2 : ℕ) - c k ^ (2 : ℕ)) + c k ^ (2 : ℕ) := by
      exact Eventually.of_forall fun k ↦ by ring
    -- The weighted direction factor shares the same squared limit as the source cosine.
    exact Tendsto.congr' hRewrite.symm <| by simpa using hWeightedDirSqDiff.add hAngleC
  simpa [weightedDir, a, b] using hWeightedDirSq

/-- Helper for Chapter05 Theorem 5.4.25: the frozen-Hessian model quotient factors into the
inverse-Hessian norm ratio times the weighted unit-direction factor. -/
lemma modelQuotient_eq_eventually_normRatio_mul_weightedDir
    (G : MatrixN)
    (s u g : ℕ → Point)
    (h_posDef : G.PosDef)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hGradientRecover : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k) :
    (fun k : ℕ ↦
      (-dotProduct (s k) (g k)) / dotProduct (s k) (Matrix.toEuclideanLin G (s k))) =ᶠ[atTop]
      fun k : ℕ ↦
        (‖u k‖ / ‖s k‖) *
          (dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖u k‖)⁻¹ • (-u k))) /
            dotProduct ((‖s k‖)⁻¹ • s k) (Matrix.toEuclideanLin G ((‖s k‖)⁻¹ • s k))) := by
  let a : ℕ → Point := fun k ↦ (‖s k‖)⁻¹ • s k
  let b : ℕ → Point := fun k ↦ (‖u k‖)⁻¹ • (-u k)
  let weightedDir : ℕ → ℝ := fun k ↦
    dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
      dotProduct (a k) (Matrix.toEuclideanLin G (a k))
  filter_upwards [hs_ne, hu_ne] with k hs hu
  have hs_norm_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
  have hu_norm_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hu
  have ha_ne : a k ≠ 0 := by
    dsimp [a]
    exact smul_ne_zero (inv_ne_zero hs_norm_pos.ne') hs
  have hDenPos :
      0 < dotProduct (a k) (Matrix.toEuclideanLin G (a k)) :=
    dotProductToEuclideanLin_pos_of_posDef h_posDef ha_ne
  have hStepScale :
      ‖s k‖ • a k = s k := by
    dsimp [a]
    rw [smul_smul, mul_inv_cancel₀ hs_norm_pos.ne', one_smul]
  have hNewtonScale :
      ‖u k‖ • b k = -u k := by
    dsimp [b]
    rw [smul_smul, mul_inv_cancel₀ hu_norm_pos.ne', one_smul]
  have hNum :
      -dotProduct (s k) (g k) =
        ‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k)) := by
    -- Rewrite the model numerator through unit directions so the norm ratio becomes explicit.
    calc
      -dotProduct (s k) (g k)
          = dotProduct (s k) (Matrix.toEuclideanLin G (-u k)) := by
              rw [← hGradientRecover k]
              simp
      _ = dotProduct (‖s k‖ • a k) (Matrix.toEuclideanLin G (‖u k‖ • b k)) := by
            rw [hStepScale, hNewtonScale]
      _ = ‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k)) := by
            simp [mul_left_comm, mul_assoc]
  have hDen :
      dotProduct (s k) (Matrix.toEuclideanLin G (s k)) =
        ‖s k‖ ^ (2 : ℕ) * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    -- The denominator is the same weighted quadratic form evaluated on the unit step direction.
    calc
      dotProduct (s k) (Matrix.toEuclideanLin G (s k))
          = dotProduct (‖s k‖ • a k) (Matrix.toEuclideanLin G (‖s k‖ • a k)) := by
              rw [hStepScale]
      _ = ‖s k‖ ^ (2 : ℕ) * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
            simp [pow_two, mul_assoc]
  calc
    (-dotProduct (s k) (g k)) / dotProduct (s k) (Matrix.toEuclideanLin G (s k))
        =
          (‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k))) /
            (‖s k‖ ^ (2 : ℕ) * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
              rw [hNum, hDen]
    _ = (‖u k‖ / ‖s k‖) * weightedDir k := by
          dsimp [weightedDir]
          field_simp [hs_norm_pos.ne', hDenPos.ne']

/-- Helper for Chapter05 Theorem 5.4.25: once the frozen-Hessian model quotient tends to `1`,
the angle-squared hypothesis selects the positive cosine branch and forces the inverse-Hessian
direction norm ratio `‖u_k‖ / ‖s_k‖` to tend to `1`. -/
lemma normRatioAndCosPos_of_angleSq_and_modelQuotient
    (G : MatrixN)
    (s u g : ℕ → Point)
    (h_posDef : G.PosDef)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1))
    (hGradientRecover : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k)
    (hModelQuotient :
      Tendsto
        (fun k : ℕ ↦
          (-dotProduct (s k) (g k)) / dotProduct (s k) (Matrix.toEuclideanLin G (s k)))
        atTop
        (nhds 1)) :
    Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖s k‖) atTop (nhds 1) ∧
      ∀ᶠ k : ℕ in atTop, 0 < Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
  let c : ℕ → ℝ := fun k ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k))
  let a : ℕ → Point := fun k ↦ (‖s k‖)⁻¹ • s k
  let b : ℕ → Point := fun k ↦ (‖u k‖)⁻¹ • (-u k)
  let weightedDir : ℕ → ℝ := fun k ↦
    dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
      dotProduct (a k) (Matrix.toEuclideanLin G (a k))
  have hModelRewrite :
      (fun k : ℕ ↦
        (-dotProduct (s k) (g k)) / dotProduct (s k) (Matrix.toEuclideanLin G (s k))) =ᶠ[atTop]
        fun k : ℕ ↦ (‖u k‖ / ‖s k‖) * weightedDir k := by
    simpa [weightedDir, a, b] using
      modelQuotient_eq_eventually_normRatio_mul_weightedDir
        (G := G)
        (s := s)
        (u := u)
        (g := g)
        h_posDef
        hs_ne
        hu_ne
        hGradientRecover
  have hWeightedDirSubCosAbs :
      Tendsto (fun k : ℕ ↦ |weightedDir k - c k|) atTop (nhds 0) := by
    simpa [weightedDir, a, b, c] using
      weightedDirectionSubCosAbs_tendsto_zero_of_angleSq
        (G := G)
        (s := s)
        (u := u)
        h_posDef
        hs_ne
        hu_ne
        hAngle
  have hWeightedDirSubCos :
      Tendsto (fun k : ℕ ↦ weightedDir k - c k) atTop (nhds 0) := by
    -- Turn the absolute-value estimate into ordinary convergence to zero.
    exact tendsto_iff_dist_tendsto_zero.2 <| by
      simpa [Real.dist_eq] using hWeightedDirSubCosAbs
  have hWeightedDirSq :
      Tendsto (fun k : ℕ ↦ weightedDir k ^ (2 : ℕ)) atTop (nhds 1) := by
    simpa [weightedDir, a, b] using
      weightedDirectionSq_tendsto_one_of_angleSq
        (G := G)
        (s := s)
        (u := u)
        h_posDef
        hs_ne
        hu_ne
        hAngle
  have hModelAsProduct :
      Tendsto (fun k : ℕ ↦ (‖u k‖ / ‖s k‖) * weightedDir k) atTop (nhds 1) := by
    -- Rewrite the frozen-Hessian model quotient as norm ratio times weighted direction factor.
    exact Tendsto.congr' hModelRewrite hModelQuotient
  have hModelPos :
      ∀ᶠ k : ℕ in atTop, 0 < (‖u k‖ / ‖s k‖) * weightedDir k := by
    exact hModelAsProduct.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hWeightedDirPos :
      ∀ᶠ k : ℕ in atTop, 0 < weightedDir k := by
    filter_upwards [hs_ne, hu_ne, hModelPos] with k hs hu hk
    have hRatioPos : 0 < ‖u k‖ / ‖s k‖ := by
      positivity
    by_contra hNonpos
    have hMulNonpos : (‖u k‖ / ‖s k‖) * weightedDir k ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hRatioPos.le (le_of_not_gt hNonpos)
    linarith
  have hWeightedDir :
      Tendsto weightedDir atTop (nhds 1) := by
    have hSqrt' :
        Tendsto (fun k : ℕ ↦ Real.sqrt (weightedDir k ^ (2 : ℕ))) atTop (nhds 1) := by
      change Tendsto (((fun x : ℝ ↦ Real.sqrt x) ∘ fun k : ℕ ↦ weightedDir k ^ (2 : ℕ)))
        atTop (nhds 1)
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hWeightedDirSq)
    have hRewrite :
        weightedDir =ᶠ[atTop]
          fun k : ℕ ↦ Real.sqrt (weightedDir k ^ (2 : ℕ)) := by
      filter_upwards [hWeightedDirPos] with k hk
      simpa [abs_of_pos hk] using (Real.sqrt_sq_eq_abs (weightedDir k)).symm
    -- The positive branch lets the square-root owner recover the unsquared limit.
    exact Tendsto.congr' hRewrite.symm hSqrt'
  have hCos :
      Tendsto c atTop (nhds 1) := by
    -- Subtract the already-vanishing weighted-direction discrepancy from the weighted limit.
    have hRewrite :
        c =ᶠ[atTop] fun k : ℕ ↦ weightedDir k - (weightedDir k - c k) := by
      exact Eventually.of_forall fun k ↦ by ring
    have hSub :
        Tendsto (fun k : ℕ ↦ weightedDir k - (weightedDir k - c k)) atTop (nhds (1 - 0)) := by
      exact hWeightedDir.sub hWeightedDirSubCos
    have hSub' :
        Tendsto (fun k : ℕ ↦ weightedDir k - (weightedDir k - c k)) atTop (nhds 1) := by
      simpa using hSub
    exact Tendsto.congr' hRewrite.symm hSub'
  have hWeightedDirNe :
      ∀ᶠ k : ℕ in atTop, weightedDir k ≠ 0 := by
    filter_upwards [hWeightedDirPos] with k hk
    exact ne_of_gt hk
  have hNormRatio :
      Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖s k‖) atTop (nhds 1) := by
    have hRewrite :
        (fun k : ℕ ↦ ‖u k‖ / ‖s k‖) =ᶠ[atTop]
          fun k : ℕ ↦ ((‖u k‖ / ‖s k‖) * weightedDir k) / weightedDir k := by
      filter_upwards [hWeightedDirNe] with k hk
      field_simp [hk]
    -- Divide the model quotient by the now-stable weighted direction factor.
    have hDiv :
        Tendsto
          (fun k : ℕ ↦ ((‖u k‖ / ‖s k‖) * weightedDir k) / weightedDir k)
          atTop
          (nhds (1 / 1)) := by
      exact hModelAsProduct.div hWeightedDir (by norm_num)
    have hDiv' :
        Tendsto
          (fun k : ℕ ↦ ((‖u k‖ / ‖s k‖) * weightedDir k) / weightedDir k)
          atTop
          (nhds 1) := by
      simpa using hDiv
    exact Tendsto.congr' hRewrite.symm hDiv'
  exact ⟨hNormRatio, hCos.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))⟩

/-- Helper for Chapter05 Theorem 5.4.25: the angle branch together with
`u_k = (x_k - xStar) + o(‖x_k - xStar‖)` yields a coercive lower bound for the model numerator
`|s_kᵀ g_k|`. -/
lemma modelNumerator_abs_ge_mul_error_step_eventually_of_angleSq_and_inverseScale
    (G : MatrixN)
    (x g : ℕ → Point)
    (xStar : Point)
    (s u : ℕ → Point)
    (h_posDef : G.PosDef)
    (h_errorRatio_denominator_ne : ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1))
    (hGradientRecover : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k)
    (hInverseRatio :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * ‖x k - xStar‖ * ‖s k‖ ≤ |dotProduct (s k) (g k)| := by
  let a : ℕ → Point := fun k ↦ (‖s k‖)⁻¹ • s k
  let b : ℕ → Point := fun k ↦ (‖u k‖)⁻¹ • (-u k)
  let weightedDir : ℕ → ℝ := fun k ↦
    dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
      dotProduct (a k) (Matrix.toEuclideanLin G (a k))
  let M : ℝ := max (Matrix.trace G⁻¹) 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hNormURatio :
      Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
    -- The inverse-Hessian direction has the same first-order scale as the current error.
    simpa using
      normInverseDirectionRatio_tendsto_one_of_inverseError
        (x := x)
        (xStar := xStar)
        (u := u)
        h_errorRatio_denominator_ne
        hInverseRatio
  have hWeightedDirSq :
      Tendsto (fun k : ℕ ↦ weightedDir k ^ (2 : ℕ)) atTop (nhds 1) := by
    -- Reuse the weighted-direction normalization already isolated from the angle branch.
    simpa [weightedDir, a, b] using
      weightedDirectionSq_tendsto_one_of_angleSq
        (G := G)
        (s := s)
        (u := u)
        h_posDef
        hs_ne
        hu_ne
        hAngle
  have hWeightedDirAbs :
      ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ |weightedDir k| := by
    have hQuarter :
        ∀ᶠ k : ℕ in atTop, (1 / 4 : ℝ) < weightedDir k ^ (2 : ℕ) := by
      exact hWeightedDirSq.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1))
    filter_upwards [hQuarter] with k hk
    have hk' : (1 / 4 : ℝ) < |weightedDir k| ^ (2 : ℕ) := by
      have hk'' := hk
      rw [← sq_abs (weightedDir k)] at hk''
      exact hk''
    nlinarith [abs_nonneg (weightedDir k)]
  have hUNormLower :
      ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * ‖x k - xStar‖ ≤ ‖u k‖ := by
    filter_upwards
      [hNormURatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        h_errorRatio_denominator_ne] with k hk hkErr
    have hkErrPos : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) hkErr.symm
    exact le_of_lt <| (lt_div_iff₀ hkErrPos).mp hk
  refine ⟨(4 * M)⁻¹, by positivity, ?_⟩
  filter_upwards [hs_ne, hu_ne, hWeightedDirAbs, hUNormLower] with k hs hu hWeightedLower hULower
  have hs_norm_pos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
  have hu_norm_pos : 0 < ‖u k‖ := norm_pos_iff.mpr hu
  have ha_ne : a k ≠ 0 := by
    dsimp [a]
    exact smul_ne_zero (inv_ne_zero hs_norm_pos.ne') hs
  have hDenPos :
      0 < dotProduct (a k) (Matrix.toEuclideanLin G (a k)) :=
    dotProductToEuclideanLin_pos_of_posDef h_posDef ha_ne
  have hStepScale :
      ‖s k‖ • a k = s k := by
    dsimp [a]
    rw [smul_smul, mul_inv_cancel₀ hs_norm_pos.ne', one_smul]
  have hNewtonScale :
      ‖u k‖ • b k = -u k := by
    dsimp [b]
    rw [smul_smul, mul_inv_cancel₀ hu_norm_pos.ne', one_smul]
  have hNum :
      -dotProduct (s k) (g k) =
        ‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k)) := by
    -- Rewrite the numerator through normalized directions and the fixed Hessian action.
    calc
      -dotProduct (s k) (g k)
          = dotProduct (s k) (Matrix.toEuclideanLin G (-u k)) := by
              rw [← hGradientRecover k]
              simp
      _ = dotProduct (‖s k‖ • a k) (Matrix.toEuclideanLin G (‖u k‖ • b k)) := by
            rw [hStepScale, hNewtonScale]
      _ = ‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k)) := by
            simp [mul_left_comm, mul_assoc]
  have hNormA : ‖a k‖ = 1 := by
    dsimp [a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_norm_pos)]
    field_simp [hs_norm_pos.ne']
  have hDet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp h_posDef.isUnit
  have hDenLowerBase :
      ‖a k‖ ^ (2 : ℕ) ≤
        Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    have hInvInv : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv (A := G) hDet
    simpa [hInvInv] using
      normSq_le_trace_mul_inverseQuadratic_of_posDef
        (B := G⁻¹)
        h_posDef.inv
        (a k)
  have hDenLower :
      1 ≤ Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    simpa [hNormA] using hDenLowerBase
  have hOneLe :
      1 ≤ M * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    calc
      1 ≤ Matrix.trace G⁻¹ * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := hDenLower
      _ ≤ M * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
            gcongr
            exact le_max_left _ _
  have hQuadLower :
      M⁻¹ ≤ dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    exact (inv_le_iff_one_le_mul₀ hM_pos).mpr <| by
      simpa [mul_comm] using hOneLe
  have hWeightedMulLower :
      (1 / 2 : ℝ) * M⁻¹ ≤
        |weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    have hLeft :
        (1 / 2 : ℝ) * M⁻¹ ≤ (1 / 2 : ℝ) * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      exact mul_le_mul_of_nonneg_left hQuadLower (by positivity)
    have hRight :
        (1 / 2 : ℝ) * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) ≤
          |weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
      exact mul_le_mul_of_nonneg_right hWeightedLower hDenPos.le
    exact hLeft.trans hRight
  have hNumeratorAbs :
      |dotProduct (s k) (g k)| =
        ‖s k‖ * ‖u k‖ * |weightedDir k| *
          dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
    -- Read the numerator as norm factors times the weighted direction factor.
    calc
      |dotProduct (s k) (g k)|
          = |-dotProduct (s k) (g k)| := by simp
      _ = |‖s k‖ * ‖u k‖ * dotProduct (a k) (Matrix.toEuclideanLin G (b k))| := by
            rw [hNum]
      _ = ‖s k‖ * ‖u k‖ * |dotProduct (a k) (Matrix.toEuclideanLin G (b k))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      _ =
          ‖s k‖ * ‖u k‖ *
            (|weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
              have hWeightedDirAbsEq :
                  |weightedDir k| =
                    |dotProduct (a k) (Matrix.toEuclideanLin G (b k))| /
                      dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                calc
                  |weightedDir k|
                      =
                        |dotProduct (a k) (Matrix.toEuclideanLin G (b k)) /
                            dotProduct (a k) (Matrix.toEuclideanLin G (a k))| := by
                              rfl
                  _ =
                      |dotProduct (a k) (Matrix.toEuclideanLin G (b k))| /
                        dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
                          rw [abs_div, abs_of_pos hDenPos]
              calc
                ‖s k‖ * ‖u k‖ * |dotProduct (a k) (Matrix.toEuclideanLin G (b k))|
                    =
                      ‖s k‖ * ‖u k‖ *
                        ((|dotProduct (a k) (Matrix.toEuclideanLin G (b k))| /
                            dotProduct (a k) (Matrix.toEuclideanLin G (a k))) *
                          dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
                            field_simp [hDenPos.ne']
                _ =
                    ‖s k‖ * ‖u k‖ *
                      (|weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
                        rw [hWeightedDirAbsEq]
      _ =
          ‖s k‖ * ‖u k‖ * |weightedDir k| *
            dotProduct (a k) (Matrix.toEuclideanLin G (a k)) := by
              ring_nf
  have hProductLower :
      ((1 / 2 : ℝ) * ‖x k - xStar‖) * ((1 / 2 : ℝ) * M⁻¹) ≤
        ‖u k‖ * (|weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k))) := by
    -- Combine the lower bound for `‖u_k‖` with the lower bound for the weighted factor.
    exact mul_le_mul hULower hWeightedMulLower (by positivity) (by positivity)
  have hFinal :
      (4 * M)⁻¹ * ‖x k - xStar‖ * ‖s k‖ ≤ |dotProduct (s k) (g k)| := by
    calc
      (4 * M)⁻¹ * ‖x k - xStar‖ * ‖s k‖
          = ‖s k‖ * (((1 / 2 : ℝ) * ‖x k - xStar‖) * ((1 / 2 : ℝ) * M⁻¹)) := by
              field_simp [hM_pos.ne']
              ring_nf
      _ ≤
          ‖s k‖ *
            (‖u k‖ * (|weightedDir k| * dotProduct (a k) (Matrix.toEuclideanLin G (a k)))) := by
            exact
              mul_le_mul_of_nonneg_left
                hProductLower
                (norm_nonneg _)
      _ = |dotProduct (s k) (g k)| := by
            rw [hNumeratorAbs]
            ring
  exact hFinal

/-- Helper for Chapter05 Theorem 5.4.25: the secant denominator can be bounded directly on the
error-sum scale by the frozen Hessian quadratic term plus a mixed step/error term. -/
lemma secantAbs_le_quadraticStep_add_stepError_eventually_of_gradientRatio
    (G : MatrixN)
    (x g : ℕ → Point)
    (xStar : Point)
    (s : ℕ → Point)
    (hStep : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_errorRatio_denominator_ne : ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      |dotProduct (s k) (g (k + 1) - g k)| ≤
        (‖G‖ + ε) * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
  have hSecantRatioBase :
      Tendsto
        (fun k : ℕ ↦
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (x (k + 1) - x k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖))
        atTop
        (nhds 0) :=
    secantLinearizationRatio_tendsto_zero_overErrorSum
      (G := G)
      (x := x)
      (g := g)
      (xStar := xStar)
      hGradientRatio
      h_errorRatio_denominator_ne
  have hSecantRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ /
            (‖x (k + 1) - xStar‖ + ‖x k - xStar‖))
        atTop
        (nhds 0) := by
    refine Tendsto.congr' ?_ hSecantRatioBase
    exact Eventually.of_forall fun k ↦ by simp [hStep k]
  have hSmall :
      ∀ᶠ k : ℕ in atTop,
        ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ /
          (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) < ε := by
    exact hSecantRatio.eventually (Iio_mem_nhds hε)
  filter_upwards [hSmall, h_errorRatio_denominator_ne] with k hkSmall hkErr
  let defect : Point := (g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)
  have hSumPos : 0 < ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ := by
    have hkErrPos : 0 < ‖x k - xStar‖ := lt_of_le_of_ne (norm_nonneg _) hkErr.symm
    positivity
  have hDefectBound :
      ‖defect‖ ≤ ε * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := by
    dsimp [defect]
    exact le_of_lt <| (div_lt_iff₀ hSumPos).mp hkSmall
  have hStepDecomp :
      x (k + 1) - xStar = s k + (x k - xStar) := by
    rw [hStep k]
    abel
  have hSumStepError :
      ‖x (k + 1) - xStar‖ + ‖x k - xStar‖ ≤ ‖s k‖ + 2 * ‖x k - xStar‖ := by
    calc
      ‖x (k + 1) - xStar‖ + ‖x k - xStar‖
          = ‖s k + (x k - xStar)‖ + ‖x k - xStar‖ := by rw [hStepDecomp]
      _ ≤ (‖s k‖ + ‖x k - xStar‖) + ‖x k - xStar‖ := by
            gcongr
            exact norm_add_le _ _
      _ = ‖s k‖ + 2 * ‖x k - xStar‖ := by ring
  have hDefectStepError :
      ‖defect‖ ≤ ε * (‖s k‖ + 2 * ‖x k - xStar‖) := by
    calc
      ‖defect‖ ≤ ε * (‖x (k + 1) - xStar‖ + ‖x k - xStar‖) := hDefectBound
      _ ≤ ε * (‖s k‖ + 2 * ‖x k - xStar‖) := by
            gcongr
  have hModelAbs :
      |dotProduct (s k) (Matrix.toEuclideanLin G (s k))| ≤ ‖G‖ * ‖s k‖ ^ (2 : ℕ) := by
    have hInnerEq :
        inner ℝ (s k) (Matrix.toEuclideanLin G (s k)) =
          dotProduct (s k) (Matrix.toEuclideanLin G (s k)) := by
      simpa [dotProduct, mul_comm] using
        EuclideanSpace.inner_eq_star_dotProduct (s k) (Matrix.toEuclideanLin G (s k))
    have hInnerBound :
        |dotProduct (s k) (Matrix.toEuclideanLin G (s k))| ≤
          ‖s k‖ * ‖Matrix.toEuclideanLin G (s k)‖ := by
      rw [← hInnerEq]
      simpa using abs_real_inner_le_norm (s k) (Matrix.toEuclideanLin G (s k))
    have hApply :
        ‖Matrix.toEuclideanLin G (s k)‖ ≤ ‖G‖ * ‖s k‖ := by
      exact Matrix.l2_opNorm_mulVec G (s k)
    calc
      |dotProduct (s k) (Matrix.toEuclideanLin G (s k))|
          ≤ ‖s k‖ * ‖Matrix.toEuclideanLin G (s k)‖ := hInnerBound
      _ ≤ ‖s k‖ * (‖G‖ * ‖s k‖) := by
            gcongr
      _ = ‖G‖ * ‖s k‖ ^ (2 : ℕ) := by
            ring
  have hDefectAbs :
      |dotProduct (s k) defect| ≤ ε * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
    have hInnerEq :
        inner ℝ (s k) defect = dotProduct (s k) defect := by
      simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct (s k) defect
    have hInnerBound :
        |dotProduct (s k) defect| ≤ ‖s k‖ * ‖defect‖ := by
      rw [← hInnerEq]
      simpa using abs_real_inner_le_norm (s k) defect
    calc
      |dotProduct (s k) defect|
          ≤ ‖s k‖ * ‖defect‖ := hInnerBound
      _ ≤ ‖s k‖ * (ε * (‖s k‖ + 2 * ‖x k - xStar‖)) := by
            gcongr
      _ = ε * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
            ring
  have hPairDecomp :
      dotProduct (s k) (g (k + 1) - g k) =
        dotProduct (s k) (Matrix.toEuclideanLin G (s k)) + dotProduct (s k) defect := by
    dsimp [defect]
    calc
      dotProduct (s k) (g (k + 1) - g k)
          = dotProduct (s k) (Matrix.toEuclideanLin G (s k) + defect) := by
              dsimp [defect]
              abel_nf
      _ =
          dotProduct (s k) (Matrix.toEuclideanLin G (s k)) + dotProduct (s k) defect := by
            rw [dotProduct_add]
  calc
    |dotProduct (s k) (g (k + 1) - g k)|
        ≤
          |dotProduct (s k) (Matrix.toEuclideanLin G (s k))| +
            |dotProduct (s k) defect| := by
              rw [hPairDecomp]
              simpa [Real.norm_eq_abs] using
                (norm_add_le
                  (dotProduct (s k) (Matrix.toEuclideanLin G (s k)))
                  (dotProduct (s k) defect))
    _ ≤ ‖G‖ * ‖s k‖ ^ (2 : ℕ) +
          (ε * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖) := by
            gcongr
    _ = (‖G‖ + ε) * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
          ring

/-- Helper for Chapter05 Theorem 5.4.25: combining the numerator coercivity, the secant
error-sum estimate, and the curvature tail yields the reverse lower step/error bound. -/
lemma stepNorm_ge_mul_error_eventually_of_angleSq_curvature_and_inverseScale
    (G : MatrixN)
    (x g : ℕ → Point)
    (xStar : Point)
    (s u : ℕ → Point)
    (hStep : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_posDef : G.PosDef)
    (h_errorRatio_denominator_ne : ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1))
    (hCurvature :
      Tendsto
        (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k))
        atTop
        (nhds 1))
    (hGradientRecover : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hInverseRatio :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * ‖x k - xStar‖ ≤ ‖s k‖ := by
  obtain ⟨c0, hc0, hNumLower⟩ :=
    modelNumerator_abs_ge_mul_error_step_eventually_of_angleSq_and_inverseScale
      (G := G)
      (x := x)
      (g := g)
      (xStar := xStar)
      (s := s)
      (u := u)
      h_posDef
      h_errorRatio_denominator_ne
      hs_ne
      hu_ne
      hAngle
      hGradientRecover
      hInverseRatio
  let ε : ℝ := c0 / 12
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hSecantUpper :
      ∀ᶠ k : ℕ in atTop,
        |dotProduct (s k) (g (k + 1) - g k)| ≤
          (‖G‖ + ε) * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
    exact
      secantAbs_le_quadraticStep_add_stepError_eventually_of_gradientRatio
        (G := G)
        (x := x)
        (g := g)
        (xStar := xStar)
        (s := s)
        hStep
        h_errorRatio_denominator_ne
        hGradientRatio
        hε
  let c : ℝ := (c0 / 2) / (‖G‖ + ε)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  have hCurvWindow :
      ∀ᶠ k : ℕ in atTop,
        (1 / 2 : ℝ) < (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k) ∧
          (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k) < (3 / 2 : ℝ) := by
    exact
      hCurvature.eventually <|
        Ioo_mem_nhds
          (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 3 / 2)
  filter_upwards [hs_ne, hNumLower, hSecantUpper, hCurvWindow] with k hs hkNum hkSecant hkCurv
  have hsPos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
  have hSecantNe : dotProduct (s k) (g (k + 1) - g k) ≠ 0 := by
    intro hZero
    have hHalfPos : ¬ ((1 / 2 : ℝ) < 0) := by norm_num
    have hImpossible : (1 / 2 : ℝ) < 0 := by
      simpa [hZero] using hkCurv.1
    exact hHalfPos hImpossible
  have hCurvAbsLe :
      |dotProduct (s k) (g k)| ≤
        (3 / 2 : ℝ) * |dotProduct (s k) (g (k + 1) - g k)| := by
    have hEq :
        |dotProduct (s k) (g k)| =
          ((-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k)) *
            |dotProduct (s k) (g (k + 1) - g k)| := by
      calc
        |dotProduct (s k) (g k)|
            = |-dotProduct (s k) (g k)| := by simp
        _ =
            |(((-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k)) *
                dotProduct (s k) (g (k + 1) - g k))| := by
                  congr 1
                  field_simp [hSecantNe]
        _ =
            |((-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k))| *
              |dotProduct (s k) (g (k + 1) - g k)| := by
                rw [abs_mul]
        _ =
            ((-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k)) *
              |dotProduct (s k) (g (k + 1) - g k)| := by
                rw [abs_of_pos (lt_trans (by norm_num) hkCurv.1)]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (le_of_lt hkCurv.2) (abs_nonneg _)
  have hCurvAbsLower :
      (2 / 3 : ℝ) * |dotProduct (s k) (g k)| ≤ |dotProduct (s k) (g (k + 1) - g k)| := by
    nlinarith [hCurvAbsLe]
  have hScaledNum :
      (2 / 3 : ℝ) * (c0 * ‖x k - xStar‖ * ‖s k‖) ≤
        |dotProduct (s k) (g (k + 1) - g k)| := by
    exact le_trans (mul_le_mul_of_nonneg_left hkNum (by norm_num : 0 ≤ (2 / 3 : ℝ))) hCurvAbsLower
  have hMain :
      (2 / 3 : ℝ) * c0 * ‖x k - xStar‖ * ‖s k‖ ≤
        (‖G‖ + ε) * ‖s k‖ ^ (2 : ℕ) + (2 * ε) * ‖s k‖ * ‖x k - xStar‖ := by
    exact le_trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using hScaledNum) hkSecant
  have hAbsorb :
      (c0 / 2) * ‖x k - xStar‖ * ‖s k‖ ≤ (‖G‖ + ε) * ‖s k‖ ^ (2 : ℕ) := by
    -- The choice `ε = c0 / 12` absorbs the mixed term to the left.
    dsimp [ε] at hMain ⊢
    nlinarith [hMain, norm_nonneg (x k - xStar), norm_nonneg (s k)]
  have hCoeffMul :
      ((c0 / 2) * ‖x k - xStar‖) * ‖s k‖ ≤ ((‖G‖ + ε) * ‖s k‖) * ‖s k‖ := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hAbsorb
  have hCoeff :
      (c0 / 2) * ‖x k - xStar‖ ≤ (‖G‖ + ε) * ‖s k‖ := by
    nlinarith [hAbsorb, hsPos]
  have hFinal :
      c * ‖x k - xStar‖ ≤ ‖s k‖ := by
    have hDenomPos : 0 < ‖G‖ + ε := by positivity
    have hCoeff' :
        (c0 / 2) * ‖x k - xStar‖ ≤ ‖s k‖ * (‖G‖ + ε) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hCoeff
    dsimp [c]
    have hDiv :
        ((c0 / 2) * ‖x k - xStar‖) / (‖G‖ + ε) ≤ ‖s k‖ := by
      exact (div_le_iff₀ hDenomPos).2 hCoeff'
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv
  exact hFinal

lemma reverseResidual_tendsto_zero_of_angleSq_and_curvature
    (G : MatrixN)
    (x : ℕ → Point)
    (g : ℕ → Point)
    (xStar : Point)
    (s u : ℕ → Point)
    (hStep : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_posDef : G.PosDef)
    (h_errorRatio_denominator_ne : ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (hs_ne : ∀ᶠ k : ℕ in atTop, s k ≠ 0)
    (hu_ne : ∀ᶠ k : ℕ in atTop, u k ≠ 0)
    (hAngle :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1))
    (hCurvature :
      Tendsto
        (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k))
        atTop
        (nhds 1))
    (hGradientRecover : ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin G (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hInverseRatio :
      Tendsto
        (fun k : ℕ ↦ ‖u k - (x k - xStar)‖ / ‖x k - xStar‖)
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ ‖s k + u k‖ / ‖x k - xStar‖)
      atTop
      (nhds 0) := by
  have hNormURatio :
      Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
    -- The inverse-Hessian direction already has the same first-order norm as the current error.
    simpa using
      normInverseDirectionRatio_tendsto_one_of_inverseError
        (x := x)
        (xStar := xStar)
        (u := u)
        h_errorRatio_denominator_ne
        hInverseRatio
  have hStepNormNe :
      ∀ᶠ k : ℕ in atTop, ‖s k‖ ≠ 0 := by
    filter_upwards [hs_ne] with k hk
    exact norm_ne_zero_iff.mpr hk
  have hUNormNe :
      ∀ᶠ k : ℕ in atTop, ‖u k‖ ≠ 0 := by
    filter_upwards [hu_ne] with k hk
    exact norm_ne_zero_iff.mpr hk
  have hNormRatioAndCosPos :
      Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖s k‖) atTop (nhds 1) ∧
        ∀ᶠ k : ℕ in atTop, 0 < Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
    have hModelQuotient :
        Tendsto
          (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (Matrix.toEuclideanLin G (s k)))
          atTop
          (nhds 1) := by
      have hStepLower :
          ∃ c > 0, ∀ᶠ k : ℕ in atTop, c * ‖x k - xStar‖ ≤ ‖s k‖ := by
        -- Route correction: instead of normalizing the secant denominator first, combine the
        -- angle-side numerator coercivity with the error-sum secant bound and the curvature tail.
        exact
          stepNorm_ge_mul_error_eventually_of_angleSq_curvature_and_inverseScale
            (G := G)
            (x := x)
            (g := g)
            (xStar := xStar)
            (s := s)
            (u := u)
            hStep
            h_posDef
            h_errorRatio_denominator_ne
            hs_ne
            hu_ne
            hAngle
            hCurvature
            hGradientRecover
            hGradientRatio
            hInverseRatio
      have hSecantOverStep :
          Tendsto
            (fun k : ℕ ↦ ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖)
            atTop
            (nhds 0) := by
        -- Once the reverse step dominates the error scale, the existing secant owner applies.
        exact
          secantLinearizationRatio_tendsto_zero_overStep_of_reverseLowerBound
            (G := G)
            (x := x)
            (g := g)
            (xStar := xStar)
            (s := s)
            hStep
            hGradientRatio
            h_errorRatio_denominator_ne
            hs_ne
            hStepLower
      have hModelOverSecant :
          Tendsto
            (fun k : ℕ ↦
              dotProduct (s k) (Matrix.toEuclideanLin G (s k)) /
                dotProduct (s k) (g (k + 1) - g k))
            atTop
            (nhds 1) := by
        have hZeroResidual :
            Tendsto (fun k : ℕ ↦ ‖s k + (-s k)‖ / ‖s k‖) atTop (nhds 0) := by
          have hRewrite :
              (fun k : ℕ ↦ ‖s k + (-s k)‖ / ‖s k‖) =ᶠ[atTop] fun _ : ℕ ↦ (0 : ℝ) := by
            exact Eventually.of_forall fun k ↦ by simp
          exact Tendsto.congr' hRewrite.symm tendsto_const_nhds
        -- Normalize the secant denominator through the existing weighted-curvature owner with
        -- the trivial residual choice `u_k = -s_k`.
        simpa using
          forwardWeightedCurvature_tendsto_one_of_smallResiduals
            (G := G)
            (s := s)
            (u := fun k : ℕ ↦ -s k)
            (y := fun k : ℕ ↦ g (k + 1) - g k)
            (g := fun k : ℕ ↦ -Matrix.toEuclideanLin G (s k))
            h_posDef
            hs_ne
            (by
              intro k
              simp)
            hZeroResidual
            hSecantOverStep
      have hCurvatureDenominatorNe :
          ∀ᶠ k : ℕ in atTop, dotProduct (s k) (g (k + 1) - g k) ≠ 0 := by
        filter_upwards
            [hCurvature.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
              (by norm_num : (1 : ℝ) < 2))] with k hk
        intro hZero
        have hHalfPos : ¬ ((1 / 2 : ℝ) < 0) := by norm_num
        have hImpossible : (1 / 2 : ℝ) < 0 := by
          simpa [hZero] using hk.1
        exact hHalfPos hImpossible
      have hModelDenominatorNe :
          ∀ᶠ k : ℕ in atTop, dotProduct (s k) (Matrix.toEuclideanLin G (s k)) ≠ 0 := by
        filter_upwards [hs_ne] with k hk
        exact (dotProductToEuclideanLin_pos_of_posDef h_posDef hk).ne'
      -- Read the target quotient through the common secant denominator once the model
      -- denominator is normalized.
      exact
        by
          simpa using
            tendsto_div_of_shared_denominator
              (a := fun k : ℕ ↦ -dotProduct (s k) (g k))
              (b := fun k : ℕ ↦ dotProduct (s k) (Matrix.toEuclideanLin G (s k)))
              (c := fun k : ℕ ↦ dotProduct (s k) (g (k + 1) - g k))
              (la := 1)
              (lb := 1)
              (hlb := by norm_num)
              hModelDenominatorNe
              hCurvatureDenominatorNe
              hCurvature
              hModelOverSecant
    -- Once the model quotient is normalized, the remaining Euclidean geometry is stable.
    exact
      normRatioAndCosPos_of_angleSq_and_modelQuotient
        (G := G)
        (s := s)
        (u := u)
        (g := g)
        h_posDef
        hs_ne
        hu_ne
        hAngle
        hGradientRecover
        hModelQuotient
  obtain ⟨hNormRatio, hCosPos⟩ := hNormRatioAndCosPos
  have hAngleDefect :
      Tendsto
        (fun k : ℕ ↦ 1 - (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 0) := by
    -- Repackage the source angle condition as a vanishing squared-cosine defect.
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hAngle
  have hOneMinusCos :
      Tendsto
        (fun k : ℕ ↦ 1 - Real.cos (InnerProductGeometry.angle (s k) (-u k)))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ k : ℕ in atTop,
          0 ≤ 1 - Real.cos (InnerProductGeometry.angle (s k) (-u k)) := by
      filter_upwards with k
      have hCosAbs : |Real.cos (InnerProductGeometry.angle (s k) (-u k))| ≤ 1 :=
        Real.abs_cos_le_one _
      exact sub_nonneg.mpr <| le_trans (le_abs_self _) hCosAbs
    have hBound :
        ∀ᶠ k : ℕ in atTop,
          1 - Real.cos (InnerProductGeometry.angle (s k) (-u k)) ≤
            1 - (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ) := by
      filter_upwards [hCosPos] with k hk
      have hCosAbs : |Real.cos (InnerProductGeometry.angle (s k) (-u k))| ≤ 1 :=
        Real.abs_cos_le_one _
      have hCosLeOne : Real.cos (InnerProductGeometry.angle (s k) (-u k)) ≤ 1 := by
        exact le_trans (le_abs_self _) hCosAbs
      nlinarith [hk, hCosLeOne]
    exact squeeze_zero' hNonneg hBound hAngleDefect
  have hCos :
      Tendsto
        (fun k : ℕ ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k)))
        atTop
        (nhds 1) := by
    -- Once the cosine stays positive, the source `cos² → 1` condition upgrades to `cos → 1`.
    simpa [sub_eq_iff_eq_add] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hOneMinusCos
  have hResidualOverStep :
      Tendsto (fun k : ℕ ↦ ‖s k + u k‖ / ‖s k‖) atTop (nhds 0) := by
    -- Close the raw Euclidean residual once the cosine branch and the norm ratio are known.
    exact
      stepPlusInverseResidual_over_step_tendsto_zero_of_cos_and_normRatio
        (s := s)
        (u := u)
        hs_ne
        hu_ne
        hCos
        hNormRatio
  have hStepSelf :
      Tendsto (fun k : ℕ ↦ ‖s k‖ / ‖s k‖) atTop (nhds 1) := by
    have hRewrite :
        (fun k : ℕ ↦ ‖s k‖ / ‖s k‖) =ᶠ[atTop]
          fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [hStepNormNe] with k hk
      rw [div_self hk]
    exact Tendsto.congr' hRewrite.symm tendsto_const_nhds
  have hStepOverU :
      Tendsto (fun k : ℕ ↦ ‖s k‖ / ‖u k‖) atTop (nhds 1) := by
    -- Invert the proven `‖u_k‖ / ‖s_k‖ → 1` ratio by reading both quotients over `‖s_k‖`.
    simpa using
      tendsto_div_of_shared_denominator
        (a := fun k : ℕ ↦ ‖s k‖)
        (b := fun k : ℕ ↦ ‖u k‖)
        (c := fun k : ℕ ↦ ‖s k‖)
        (la := 1)
        (lb := 1)
        (hlb := by norm_num)
        hUNormNe
        hStepNormNe
        hStepSelf
        hNormRatio
  have hStepOverError :
      Tendsto (fun k : ℕ ↦ ‖s k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
    -- Compare the step scale to the error scale through the common inverse-Hessian direction.
    have hProd :
        Tendsto
          (fun k : ℕ ↦ (‖s k‖ / ‖u k‖) * (‖u k‖ / ‖x k - xStar‖))
          atTop
          (nhds 1) := by
      simpa using hStepOverU.mul hNormURatio
    have hRewrite :
        (fun k : ℕ ↦ (‖s k‖ / ‖u k‖) * (‖u k‖ / ‖x k - xStar‖)) =ᶠ[atTop]
          fun k : ℕ ↦ ‖s k‖ / ‖x k - xStar‖ := by
      filter_upwards [hUNormNe] with k hk
      field_simp [hk]
    exact Tendsto.congr' hRewrite hProd
  have hErrorSelf :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖ / ‖x k - xStar‖) atTop (nhds 1) := by
    have hRewrite :
        (fun k : ℕ ↦ ‖x k - xStar‖ / ‖x k - xStar‖) =ᶠ[atTop]
          fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [h_errorRatio_denominator_ne] with k hk
      rw [div_self hk]
    exact Tendsto.congr' hRewrite.symm tendsto_const_nhds
  have hErrorOverU :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖ / ‖u k‖) atTop (nhds 1) := by
    simpa using
      tendsto_div_of_shared_denominator
        (a := fun k : ℕ ↦ ‖x k - xStar‖)
        (b := fun k : ℕ ↦ ‖u k‖)
        (c := fun k : ℕ ↦ ‖x k - xStar‖)
        (la := 1)
        (lb := 1)
        (hlb := by norm_num)
        hUNormNe
        h_errorRatio_denominator_ne
        hErrorSelf
        hNormURatio
  have hErrorOverStep :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖ / ‖s k‖) atTop (nhds 1) := by
    have hProd :
        Tendsto
          (fun k : ℕ ↦ (‖x k - xStar‖ / ‖u k‖) * (‖u k‖ / ‖s k‖))
          atTop
          (nhds 1) := by
      simpa using hErrorOverU.mul hNormRatio
    have hRewrite :
        (fun k : ℕ ↦ (‖x k - xStar‖ / ‖u k‖) * (‖u k‖ / ‖s k‖)) =ᶠ[atTop]
          fun k : ℕ ↦ ‖x k - xStar‖ / ‖s k‖ := by
      filter_upwards [hUNormNe] with k hk
      field_simp [hk]
    exact Tendsto.congr' hRewrite hProd
  -- Read the final residual through the common error denominator once the step scale is known.
  simpa using
    tendsto_div_of_shared_denominator
      (a := fun k : ℕ ↦ ‖s k + u k‖)
      (b := fun k : ℕ ↦ ‖x k - xStar‖)
      (c := fun k : ℕ ↦ ‖s k‖)
      (la := 0)
      (lb := 1)
      (hlb := by norm_num)
      h_errorRatio_denominator_ne
      hStepNormNe
      hResidualOverStep
      hErrorOverStep

/-- Helper for Chapter05 Theorem 5.4.25: on the forward branch, `Q`-superlinear convergence
forces both the source angle condition `(5.4.135)` and the source curvature ratio `(5.4.136)`. -/
lemma angleAndCurvature_tendsto_one_of_qErrorRatio
    (f : Point → ℝ)
    (x : ℕ → Point)
    (B BInv : ℕ → MatrixN)
    (g : ℕ → Point)
    (α : ℕ → ℝ)
    (xStar : Point)
    (h_inverse : ∀ k : ℕ, BInv k * B k = 1 ∧ B k * BInv k = 1)
    (h_update :
      ∀ k : ℕ,
        x (k + 1) = x k - α k • Matrix.toEuclideanLin (BInv k) (g k))
    (hx_tendsto : Tendsto x atTop (nhds xStar))
    (h_posDef : (quasiNewtonHessianMatrix f xStar).PosDef)
    (h_errorRatio_denominator_ne :
      ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (h_searchDirection_ne :
      ∀ᶠ k in atTop, Matrix.toEuclideanLin (BInv k) (g k) ≠ 0)
    (h_curvatureRatio_denominator_ne :
      ∀ᶠ k in atTop,
        α k * dotProduct (x (k + 1) - x k) (g (k + 1) - g k) ≠ 0)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hInverseRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) - (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hqRatio : Tendsto (qErrorRatio x xStar 1) atTop (nhds 0)) :
    Tendsto
        (fun k : ℕ ↦
          (Real.cos
            (InnerProductGeometry.angle
              (Matrix.toEuclideanLin (BInv k) (g k))
              (-Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k)))) ^
            (2 : ℕ))
        atTop
        (nhds (1 : ℝ)) ∧
      Tendsto (quasiNewtonCurvatureRatio x B g α) atTop (nhds (1 : ℝ)) := by
  let G : MatrixN := quasiNewtonHessianMatrix f xStar
  let e : ℕ → Point := fun k ↦ x k - xStar
  let s : ℕ → Point := fun k ↦ x (k + 1) - x k
  let u : ℕ → Point := fun k ↦ Matrix.toEuclideanLin G⁻¹ (g k)
  -- Work with the source residual `s_k + G⁻¹ g_k` first, then extract the angle term from the
  -- normalized step/Newton directions before returning to the curvature scalar.
  have hqSuper : HasQSuperlinearConvergenceTo x xStar := ⟨hx_tendsto, hqRatio⟩
  have hNoHit : ∀ᶠ k in atTop, x k ≠ xStar := by
    filter_upwards [h_errorRatio_denominator_ne] with k hk
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp hk)
  have hStepRatio :
      Tendsto
        (fun k : ℕ ↦ ‖x (k + 1) - x k‖ / ‖x k - xStar‖)
        atTop
        (nhds 1) :=
    hasQSuperlinearConvergenceTo_stepRatio_tendsto_one
      x xStar hqSuper hNoHit
  have hCurvatureRewrite :
      quasiNewtonCurvatureRatio x B g α =ᶠ[atTop]
        fun k : ℕ ↦
          (-dotProduct (x (k + 1) - x k) (g k)) /
            dotProduct (x (k + 1) - x k) (g (k + 1) - g k) := by
    filter_upwards with k
    simpa using
      quasiNewtonCurvatureRatio_eq_neg_stepGradientDiv_stepSecant
        (x := x) (B := B) (BInv := BInv) (g := g) (α := α) h_inverse h_update k
  have hStepEq :
      ∀ k : ℕ, s k = (-α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
    intro k
    -- Rewrite the realized step through the textbook update formula once.
    dsimp [s]
    calc
      x (k + 1) - x k = (x k - α k • Matrix.toEuclideanLin (BInv k) (g k)) - x k := by
        rw [h_update k]
      _ = -(α k • Matrix.toEuclideanLin (BInv k) (g k)) := by
          abel
      _ = (-α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
          simp
  have hResidualRatio :
      Tendsto (fun k : ℕ ↦ ‖s k + u k‖ / ‖e k‖) atTop (nhds 0) := by
    -- Package the residual estimate once so the lemma can focus on the angle branch.
    simpa [s, e, u] using
      stepPlusInverseDirectionResidual_tendsto_zero_of_qErrorRatio
        (x := x) (xStar := xStar) (u := u) hqRatio hInverseRatio
  have hNormURatio :
      Tendsto (fun k : ℕ ↦ ‖u k‖ / ‖e k‖) atTop (nhds 1) := by
    -- The inverse-Hessian direction already has asymptotically the same norm as the error.
    simpa [e] using
      normInverseDirectionRatio_tendsto_one_of_inverseError
        (x := x) (xStar := xStar) (u := u) h_errorRatio_denominator_ne hInverseRatio
  have hAlphaNe :
      ∀ᶠ k : ℕ in atTop, α k ≠ 0 := by
    filter_upwards [h_curvatureRatio_denominator_ne] with k hk
    exact fun hα ↦ hk (by simp [hα])
  have hAngleEq :
      (fun k : ℕ ↦
        (Real.cos
          (InnerProductGeometry.angle
            (Matrix.toEuclideanLin (BInv k) (g k))
            (-u k))) ^ (2 : ℕ)) =ᶠ[atTop]
        fun k : ℕ ↦
          (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ) :=
    eventually_eq_cosSqAngle_stepDirection
      (BInv := BInv) (g := g) (u := u) (α := α) (s := s) hStepEq hAlphaNe
  have hCosStep :
      Tendsto (fun k : ℕ ↦ Real.cos (InnerProductGeometry.angle (s k) (-u k)))
        atTop
        (nhds 1) := by
    -- The small residual `s_k + u_k` forces the step and Newton directions to align.
    exact
      cosAngle_tendsto_one_of_smallStepPlusNewtonResidual
        (s := s) (u := u) (d := e) h_errorRatio_denominator_ne
        hResidualRatio hStepRatio hNormURatio
  have hAngle :
      Tendsto
        (fun k : ℕ ↦
          (Real.cos
            (InnerProductGeometry.angle
              (Matrix.toEuclideanLin (BInv k) (g k))
              (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1) := by
    have hCosSqStep :
        Tendsto (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
          atTop
          (nhds 1) := by
      simpa using hCosStep.pow 2
    exact Tendsto.congr' hAngleEq.symm hCosSqStep
  have hStepNe :
      ∀ᶠ k : ℕ in atTop, s k ≠ 0 := by
    filter_upwards [hAlphaNe, h_searchDirection_ne] with k hkα hkDir
    rw [hStepEq k]
    exact smul_ne_zero (neg_ne_zero.mpr hkα) hkDir
  have hStepNormNe :
      ∀ᶠ k : ℕ in atTop, ‖s k‖ ≠ 0 := by
    filter_upwards [hStepNe] with k hk
    exact norm_ne_zero_iff.mpr hk
  have hResidualOverStep :
      Tendsto (fun k : ℕ ↦ ‖s k + u k‖ / ‖s k‖) atTop (nhds 0) := by
    -- Replace the common error denominator by the realized step denominator once.
    exact
      stepPlusInverseResidual_over_step_tendsto_zero_of_qErrorRatio
        (s := s) (u := u) (e := e)
        hStepNormNe h_errorRatio_denominator_ne hResidualRatio hStepRatio
  have hSecantOverStep :
      Tendsto
        (fun k : ℕ ↦
          ‖(g (k + 1) - g k) - Matrix.toEuclideanLin G (s k)‖ / ‖s k‖)
        atTop
        (nhds 0) := by
    -- The frozen-Hessian secant defect also lives on the step scale under `Q`-superlinearity.
    simpa [s] using
      secantLinearizationRatio_tendsto_zero_overStep_of_qErrorRatio
        (G := G) (x := x) (g := g) (xStar := xStar)
        hGradientRatio hqRatio hStepRatio h_errorRatio_denominator_ne hStepNormNe
  have hGradientRecover :
      ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k := by
    intro k
    -- Collapse `G ∘ G⁻¹` on the stored inverse-Hessian direction.
    simpa [u, G] using
      toEuclideanLin_inverse_cancel_right G
        (isUnit_iff_ne_zero.mpr (ne_of_gt h_posDef.det_pos))
        (g k)
  have hCurvatureScalar :
      Tendsto
        (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k))
        atTop
        (nhds 1) := by
    -- Package the square-root transport and the two step-scale defects in one scalar limit.
    exact
      forwardWeightedCurvature_tendsto_one_of_smallResiduals
        (G := G)
        (s := s)
        (u := u)
        (y := fun k : ℕ ↦ g (k + 1) - g k)
        (g := g)
        h_posDef
        hStepNe
        hGradientRecover
        hResidualOverStep
        hSecantOverStep
  have hCurvature :
      Tendsto (quasiNewtonCurvatureRatio x B g α) atTop (nhds 1) := by
    -- Return from the source scalar rewrite to the published curvature ratio `(5.4.136)`.
    exact Tendsto.congr' hCurvatureRewrite.symm hCurvatureScalar
  exact ⟨hAngle, hCurvature⟩

/-- Helper for Chapter05 Theorem 5.4.25: on the reverse branch, the source angle and curvature
limits recover the small residual `s_k + G⁻¹ g_k` and hence the superlinear error ratio. -/
lemma qErrorRatio_tendsto_zero_of_angleAndCurvature
    (f : Point → ℝ)
    (x : ℕ → Point)
    (B BInv : ℕ → MatrixN)
    (g : ℕ → Point)
    (α : ℕ → ℝ)
    (xStar : Point)
    (h_inverse : ∀ k : ℕ, BInv k * B k = 1 ∧ B k * BInv k = 1)
    (h_update :
      ∀ k : ℕ,
        x (k + 1) = x k - α k • Matrix.toEuclideanLin (BInv k) (g k))
    (h_posDef : (quasiNewtonHessianMatrix f xStar).PosDef)
    (h_errorRatio_denominator_ne :
      ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (h_searchDirection_ne :
      ∀ᶠ k in atTop, Matrix.toEuclideanLin (BInv k) (g k) ≠ 0)
    (h_hessianDirection_ne :
      ∀ᶠ k in atTop,
        Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) ≠ 0)
    (h_curvatureRatio_denominator_ne :
      ∀ᶠ k in atTop,
        α k * dotProduct (x (k + 1) - x k) (g (k + 1) - g k) ≠ 0)
    (hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hInverseRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) - (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0))
    (hAngle :
      Tendsto
        (fun k : ℕ ↦
          (Real.cos
            (InnerProductGeometry.angle
              (Matrix.toEuclideanLin (BInv k) (g k))
              (-Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k)))) ^
            (2 : ℕ))
        atTop
        (nhds (1 : ℝ)))
    (hCurvature :
      Tendsto (quasiNewtonCurvatureRatio x B g α) atTop (nhds (1 : ℝ))) :
    Tendsto (qErrorRatio x xStar 1) atTop (nhds (0 : ℝ)) := by
  let G : MatrixN := quasiNewtonHessianMatrix f xStar
  let e : ℕ → Point := fun k ↦ x k - xStar
  let s : ℕ → Point := fun k ↦ x (k + 1) - x k
  let u : ℕ → Point := fun k ↦ Matrix.toEuclideanLin G⁻¹ (g k)
  have hCurvatureRewrite :
      quasiNewtonCurvatureRatio x B g α =ᶠ[atTop]
        fun k : ℕ ↦
          (-dotProduct (x (k + 1) - x k) (g k)) /
            dotProduct (x (k + 1) - x k) (g (k + 1) - g k) := by
    filter_upwards with k
    simpa using
      quasiNewtonCurvatureRatio_eq_neg_stepGradientDiv_stepSecant
        (x := x) (B := B) (BInv := BInv) (g := g) (α := α) h_inverse h_update k
  have hStepEq :
      ∀ k : ℕ, s k = (-α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
    intro k
    -- Rewrite the realized step through the textbook update formula once.
    dsimp [s]
    calc
      x (k + 1) - x k = (x k - α k • Matrix.toEuclideanLin (BInv k) (g k)) - x k := by
        rw [h_update k]
      _ = -(α k • Matrix.toEuclideanLin (BInv k) (g k)) := by
          abel
      _ = (-α k) • Matrix.toEuclideanLin (BInv k) (g k) := by
          simp
  have hAlphaNe :
      ∀ᶠ k : ℕ in atTop, α k ≠ 0 := by
    filter_upwards [h_curvatureRatio_denominator_ne] with k hk
    exact fun hα ↦ hk (by simp [hα])
  have hAngleEq :
      (fun k : ℕ ↦
        (Real.cos
          (InnerProductGeometry.angle
            (Matrix.toEuclideanLin (BInv k) (g k))
            (-u k))) ^ (2 : ℕ)) =ᶠ[atTop]
        fun k : ℕ ↦
          (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ) :=
    eventually_eq_cosSqAngle_stepDirection
      (BInv := BInv) (g := g) (u := u) (α := α) (s := s) hStepEq hAlphaNe
  have hAngleStep :
      Tendsto
        (fun k : ℕ ↦ (Real.cos (InnerProductGeometry.angle (s k) (-u k))) ^ (2 : ℕ))
        atTop
        (nhds 1) := by
    exact Tendsto.congr' hAngleEq hAngle
  have hStepNe :
      ∀ᶠ k : ℕ in atTop, s k ≠ 0 := by
    filter_upwards [hAlphaNe, h_searchDirection_ne] with k hkα hkDir
    rw [hStepEq k]
    exact smul_ne_zero (neg_ne_zero.mpr hkα) hkDir
  have hCurvatureScalar :
      Tendsto
        (fun k : ℕ ↦ (-dotProduct (s k) (g k)) / dotProduct (s k) (g (k + 1) - g k))
        atTop
        (nhds 1) := by
    exact Tendsto.congr' hCurvatureRewrite hCurvature
  have hGradientRecover :
      ∀ k : ℕ, Matrix.toEuclideanLin G (u k) = g k := by
    intro k
    -- Collapse `G ∘ G⁻¹` on the stored inverse-Hessian direction.
    simpa [u, G] using
      toEuclideanLin_inverse_cancel_right G
        (isUnit_iff_ne_zero.mpr (ne_of_gt h_posDef.det_pos))
        (g k)
  have hResidual :
      Tendsto (fun k : ℕ ↦ ‖s k + u k‖ / ‖e k‖) atTop (nhds 0) := by
    -- Route correction: isolate the bridge from source angle/curvature limits back to the small
    -- residual `s_k + G⁻¹ g_k`.
    simpa [e] using
      reverseResidual_tendsto_zero_of_angleSq_and_curvature
        (G := G)
        (x := x)
        (g := g)
        (xStar := xStar)
        (s := s)
        (u := u)
        (by intro k; rfl)
        h_posDef
        h_errorRatio_denominator_ne
        hStepNe
        h_hessianDirection_ne
        hAngleStep
        hCurvatureScalar
        hGradientRecover
        hGradientRatio
        hInverseRatio
  -- Once the residual is known on the error scale, the final `Q`-error ratio is immediate.
  exact
    qErrorRatio_tendsto_zero_of_residual_and_inverseError
      (x := x) (xStar := xStar) (u := u) hResidual hInverseRatio

/-- Chapter05 Theorem 5.4.25: let `x`, `B`, `BInv`, `g`, and `α` be sequences on `ℝ^n` such
that `BInv k` is a chosen inverse for `B k`, `x (k + 1) = x k - α k • BInv k g_k`, and `g k`
is the gradient of `f` at `x k`. Assume the iterates converge to `xStar`, assume
`gradient f xStar = 0`, and assume the Hessian of `f` at `xStar` is the canonical matrix
`quasiNewtonHessianMatrix f xStar`, with the corresponding derivative and positive-definiteness
hypotheses. Assume moreover that the denominators in the source ratios `(5.4.134)`, `(5.4.135)`,
and `(5.4.136)` are eventually nonzero. Then the superlinear error ratio in `(5.4.134)` tends
to `0` if and only if the source angle condition `(5.4.135)` and the source curvature ratio
condition `(5.4.136)` both tend to `1`. -/
theorem quasiNewton_superlinearErrorRatio_tendsto_zero_iff
    (f : Point → ℝ)
    (x : ℕ → Point)
    (B BInv : ℕ → MatrixN)
    (g : ℕ → Point)
    (α : ℕ → ℝ)
    (xStar : Point)
    (h_gradient : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (h_inverse : ∀ k : ℕ, BInv k * B k = 1 ∧ B k * BInv k = 1)
    (h_update :
      ∀ k : ℕ,
        x (k + 1) = x k - α k • Matrix.toEuclideanLin (BInv k) (g k))
    (hx_tendsto : Tendsto x atTop (nhds xStar))
    (h_stationary : gradient f xStar = 0)
    (h_hessian :
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f xStar))
        xStar)
    (h_posDef : (quasiNewtonHessianMatrix f xStar).PosDef)
    (h_errorRatio_denominator_ne :
      ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (h_searchDirection_ne :
      ∀ᶠ k in atTop, Matrix.toEuclideanLin (BInv k) (g k) ≠ 0)
    (h_hessianDirection_ne :
      ∀ᶠ k in atTop,
        Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) ≠ 0)
    (h_curvatureRatio_denominator_ne :
      ∀ᶠ k in atTop,
        α k * dotProduct (x (k + 1) - x k) (g (k + 1) - g k) ≠ 0) :
    Tendsto (qErrorRatio x xStar 1) atTop (nhds (0 : ℝ)) ↔
      Tendsto
          (fun k : ℕ ↦
            (Real.cos
              (InnerProductGeometry.angle
                (Matrix.toEuclideanLin (BInv k) (g k))
                (-Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k)))) ^
              (2 : ℕ))
          atTop
          (nhds (1 : ℝ)) ∧
        Tendsto (quasiNewtonCurvatureRatio x B g α) atTop (nhds (1 : ℝ)) := by
  have hGradientRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖g k - Matrix.toEuclideanLin (quasiNewtonHessianMatrix f xStar) (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0) :=
    gradientLinearizationRatio_tendsto_zero
      (f := f) (x := x) (g := g) (xStar := xStar) h_gradient hx_tendsto h_stationary h_hessian
  have hInverseRatio :
      Tendsto
        (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) - (x k - xStar)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0) :=
    inverseGradientErrorRatio_tendsto_zero
      (f := f) (x := x) (g := g) (xStar := xStar)
      h_gradient hx_tendsto h_stationary h_hessian h_posDef
  constructor
  · intro hqRatio
    exact
      angleAndCurvature_tendsto_one_of_qErrorRatio
        (f := f)
        (x := x)
        (B := B)
        (BInv := BInv)
        (g := g)
        (α := α)
        (xStar := xStar)
        h_inverse
        h_update
        hx_tendsto
        h_posDef
        h_errorRatio_denominator_ne
        h_searchDirection_ne
        h_curvatureRatio_denominator_ne
        hGradientRatio
        hInverseRatio
        hqRatio
  · rintro ⟨hAngle, hCurvature⟩
    exact
      qErrorRatio_tendsto_zero_of_angleAndCurvature
        (f := f)
        (x := x)
        (B := B)
        (BInv := BInv)
        (g := g)
        (α := α)
        (xStar := xStar)
        h_inverse
        h_update
        h_posDef
        h_errorRatio_denominator_ne
        h_searchDirection_ne
        h_hessianDirection_ne
        h_curvatureRatio_denominator_ne
        hGradientRatio
        hInverseRatio
        hAngle
        hCurvature

end Chapter05Theorem5425
