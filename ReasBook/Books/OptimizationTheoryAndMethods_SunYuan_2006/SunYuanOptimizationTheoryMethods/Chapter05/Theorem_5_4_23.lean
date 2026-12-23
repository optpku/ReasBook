/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Assumptions
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Suboptimality
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Run
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Convergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open Asymptotics
open scoped Matrix.Norms.L2Operator
open RestrictedBroydenAmbient

section Chapter05Theorem5423

variable {n : ℕ}

-- Semantic recall: `lean_leansearch` surfaced the asymptotic `=o` API. Nearby Chapter 5 files
-- already use the canonical matrix action `Matrix.toEuclideanLin`, so this item keeps the
-- source-faithful restricted-Broyden data on that same surface.

/-- Helper for Chapter05 Theorem 5.4.23: on real Euclidean space, `dotProduct` is the inner
product with reversed arguments. -/
lemma dotProduct_eq_inner_local (u v : Point n) :
    dotProduct u v = inner ℝ v u := by
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Theorem 5.4.23: the angle condition bounds the directional derivative
away from `0` once the gradient norm has a positive lower bound. -/
lemma leNegInnerDivNorm_of_angle_le
    {u v : Point n} {μ ε : ℝ}
    (hε : ε ≤ ‖u‖)
    (hv : v ≠ 0)
    (hμ : 0 < μ)
    (hAngle : InnerProductGeometry.angle v (-u) ≤ Real.pi / 2 - μ) :
    ε * Real.sin μ ≤ -(inner ℝ u v / ‖v‖) := by
  have hAngleNonneg : 0 ≤ InnerProductGeometry.angle v (-u) :=
    InnerProductGeometry.angle_nonneg _ _
  have hμ_le_pi_div_two : μ ≤ Real.pi / 2 := by
    linarith
  have hμ_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hμ_le_pi_div_two]
  have hSinPos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hμ_lt_pi
  have hCosLower :
      Real.sin μ ≤ Real.cos (InnerProductGeometry.angle v (-u)) := by
    have hCos :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        hAngleNonneg
        (by linarith [Real.pi_pos])
        hAngle
    simpa [Real.cos_pi_div_two_sub] using hCos
  have hMulCosLower :
      ‖u‖ * Real.sin μ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) :=
    mul_le_mul_of_nonneg_left hCosLower (norm_nonneg _)
  calc
    ε * Real.sin μ ≤ ‖u‖ * Real.sin μ := by
      exact mul_le_mul_of_nonneg_right hε (le_of_lt hSinPos)
    _ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) := hMulCosLower
    _ = -(inner ℝ u v / ‖v‖) := by
      have hvNormNe : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hRewrite :
          ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) = (-inner ℝ u v) / ‖v‖ := by
        apply (eq_div_iff hvNormNe).2
        calc
          (‖u‖ * Real.cos (InnerProductGeometry.angle v (-u))) * ‖v‖
              = Real.cos (InnerProductGeometry.angle v (-u)) * (‖v‖ * ‖u‖) := by ring
          _ = inner ℝ v (-u) := by
            simpa using (InnerProductGeometry.cos_angle_mul_norm_mul_norm v (-u))
          _ = -inner ℝ u v := by simp [real_inner_comm]
      simpa [neg_div] using hRewrite

/-- Helper for Chapter05 Theorem 5.4.23: the accepted restricted-Broyden step satisfies the
scalar Wolfe-Powell condition on the canonical line-search profile
`LineSearch.profile f (A k) (A.d k)`. -/
theorem restrictedBroyden_wolfePowellCondition_atStep
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    WolfePowellCondition
      (LineSearch.profile f (A k) (A.d k))
      (deriv (LineSearch.profile f (A k) (A.d k)))
      A.rho A.sigma (A.α k) := by
  rcases A.stepSpec k with
    ⟨_, hα, hStep, _, _, _, _, hParams, hArmijo, hCurv⟩
  have hGradZero :
      HasGradientAt f (A.g k) (A k + (0 : ℝ) • A.d k) := by
    -- Recenter the recorded gradient witness at the start of the search ray.
    simpa [zero_smul] using A.hasGradientAt k
  have hGradStep :
      HasGradientAt f (A.g (k + 1)) (A k + A.α k • A.d k) := by
    -- Recenter the next gradient witness at the accepted step on the same search ray.
    simpa [hStep] using A.hasGradientAt (k + 1)
  have hDerivZero :
      deriv (LineSearch.profile f (A k) (A.d k)) 0 =
        dotProduct (A.g k) (A.d k) := by
    simpa [zero_smul, PiLp.inner_apply, dotProduct, mul_comm] using
      (hGradZero.deriv_lineSearchObjective_apply :
        deriv (LineSearch.profile f (A k) (A.d k)) 0 =
          inner ℝ (A.g k) (A.d k))
  have hDerivStep :
      deriv (LineSearch.profile f (A k) (A.d k)) (A.α k) =
        dotProduct (A.g (k + 1)) (A.d k) := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      (hGradStep.deriv_lineSearchObjective_apply :
        deriv (LineSearch.profile f (A k) (A.d k)) (A.α k) =
          inner ℝ (A.g (k + 1)) (A.d k))
  refine wolfePowellCondition_iff.mpr ?_
  refine ⟨hParams, hα, ?_, ?_⟩
  · -- The stored Armijo inequality is exactly the sufficient-decrease clause on the scalar ray.
    simpa [LineSearch.profile_apply, LineSearch.profile_zero, hStep, hDerivZero] using hArmijo
  · -- The stored curvature inequality is exactly the Wolfe curvature clause on the scalar ray.
    simpa [hDerivZero, hDerivStep] using hCurv

/-- Helper for Chapter05 Theorem 5.4.23: on the local ball from the source hypotheses,
the gradient map inherits the needed `C¹` regularity from the `C²` objective. -/
theorem restricted_broyden_gradient_contDiffOn_ball
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ContDiffOn ℝ 1 (gradient f) (Metric.ball h.xStar h.ε) := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hC2On_ball : ContDiffOn ℝ 2 f U := h.contDiffOn.mono h.ball_subset_domain
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    simpa using hC2On_ball.fderiv_of_isOpen hU_open (by norm_num)
  -- Rewrite the gradient as the Riesz representative of the Fréchet derivative.
  change ContDiffOn ℝ 1 (fun x ↦ (InnerProductSpace.toDual ℝ (Point n)).symm (fderiv ℝ f x)) U
  exact (InnerProductSpace.toDual ℝ (Point n)).symm.contDiff.comp_contDiffOn hC1fderiv

/-- Helper for Chapter05 Theorem 5.4.23: the uniform-convex lower bound forces the Hessian
quadratic form at `h.xStar` to be strictly positive on every nonzero direction. -/
theorem restricted_broyden_hessian_quadratic_pos_at_xStar
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ y : Point n, y ≠ 0 → 0 < hessianQuadraticAt f h.xStar y := by
  intro y hy
  have hnorm_sq_pos : 0 < ‖y‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have huniform :
      h.m * ‖y‖ ^ (2 : ℕ) ≤
        dotProduct y (Matrix.toEuclideanLin (h.hessian h.xStar) y) :=
    h.uniform_convex h.xStar h.xStar_mem y
  have hquadratic :
      hessianQuadraticAt f h.xStar y =
        dotProduct y (Matrix.toEuclideanLin (h.hessian h.xStar) y) := by
    -- The bundled Hessian matrix is the Fréchet derivative of `gradient f` at `h.xStar`.
    calc
      hessianQuadraticAt f h.xStar y
          = inner ℝ y (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian h.xStar)) y) := by
              simp [hessianQuadraticAt, hessianAt,
                (h.hessian_hasFDerivAt h.xStar h.xStar_mem).fderiv]
      _ = dotProduct y (Matrix.toEuclideanLin (h.hessian h.xStar) y) := by
          simpa using Matrix.inner_toEuclideanCLM (h.hessian h.xStar) y y
  rw [hquadratic]
  exact lt_of_lt_of_le (mul_pos h.m_pos hnorm_sq_pos) huniform

/-- Helper for Chapter05 Theorem 5.4.23: the local `C¹` control of `gradient f` on the source
ball and the positive Hessian quadratic form at `h.xStar` package `gradient f` as a regular zero
of the Chapter 3 inexact-Newton owner. -/
theorem gradient_regular_zero_of_ball_contDiff_and_hessian_pos
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    IsRegularZero (gradient f) h.xStar := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hxStar_mem : h.xStar ∈ U := by
    simpa [U, Metric.mem_ball] using h.ε_pos
  have hU_open : IsOpen U := by
    simp [U]
  refine ⟨?_, ?_, ?_⟩
  · -- A local minimizer has vanishing gradient, so `h.xStar` is a zero of `gradient f`.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  · -- The `C²` source hypothesis already gave the needed `C¹` germ of `gradient f` on the ball.
    exact
      ⟨U, IsOpen.mem_nhds hU_open hxStar_mem,
        restricted_broyden_gradient_contDiffOn_ball f D h⟩
  · let hessianLin : Point n →ₗ[ℝ] Point n := (hessianAt f h.xStar).toLinearMap
    have hker : LinearMap.ker hessianLin = ⊥ := by
      -- Positive definiteness rules out nonzero vectors in the Hessian kernel.
      refine LinearMap.ker_eq_bot'.2 ?_
      intro y hy
      by_contra hy_ne
      have hpositive :
          0 < hessianQuadraticAt f h.xStar y :=
        restricted_broyden_hessian_quadratic_pos_at_xStar f D h y hy_ne
      have hzero : hessianQuadraticAt f h.xStar y = 0 := by
        simpa [hessianQuadraticAt, hessianLin] using congrArg (fun v ↦ inner ℝ y v) hy
      linarith
    have hsurj : LinearMap.range hessianLin = ⊤ :=
      LinearMap.ker_eq_bot_iff_range_eq_top.1 hker
    -- In finite dimension, injectivity of the Hessian linear map upgrades to invertibility.
    exact ⟨ContinuousLinearEquiv.ofBijective (hessianAt f h.xStar) hker hsurj, rfl⟩

/-- Helper for Chapter05 Theorem 5.4.23: the source Hessian-Lipschitz hypothesis becomes the
exact `fderiv ℝ (gradient f)`-difference estimate needed by the Taylor remainder owner. -/
theorem restricted_broyden_fderiv_gradient_lipschitz_on_ball
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x xBar,
      x ∈ Metric.ball h.xStar h.ε →
      xBar ∈ Metric.ball h.xStar h.ε →
      ‖fderiv ℝ (gradient f) xBar - fderiv ℝ (gradient f) x‖ ≤ h.γ * ‖xBar - x‖ := by
  intro x xBar hx hxBar
  -- Rewrite both derivatives to the concrete Hessian matrix field before using the source bound.
  calc
    ‖fderiv ℝ (gradient f) xBar - fderiv ℝ (gradient f) x‖
        = ‖((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian xBar)) -
            ((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian x))‖ := by
            rw [(h.hessian_hasFDerivAt xBar (h.ball_subset_domain hxBar)).fderiv,
              (h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
    _ = ‖h.hessian xBar - h.hessian x‖ := by
          simpa using (Matrix.cstar_norm_def (h.hessian xBar - h.hessian x)).symm
    _ ≤ h.γ * ‖xBar - x‖ := h.hessian_lipschitz x xBar hx hxBar

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, the Fréchet derivative of
`gradient f` has a uniform operator-norm bound coming from the Hessian field bound at
`h.xStar`. -/
theorem restrictedBroyden_fderivGradient_norm_le_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ M > 0, ∀ x ∈ Metric.ball h.xStar h.ε, ‖fderiv ℝ (gradient f) x‖ ≤ M := by
  let M0 : ℝ := ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε
  let M : ℝ := M0 + 1
  have hM0_nonneg : 0 ≤ M0 := by
    dsimp [M0]
    have hmax_nonneg : 0 ≤ max h.γ 0 := le_max_right h.γ 0
    exact add_nonneg (norm_nonneg _) (mul_nonneg hmax_nonneg h.ε_pos.le)
  refine ⟨M, by
    dsimp [M]
    linarith, ?_⟩
  intro x hx
  have hxStar_ball : h.xStar ∈ Metric.ball h.xStar h.ε := by
    simpa [Metric.mem_ball] using h.ε_pos
  have hdiff_norm :
      ‖h.hessian x - h.hessian h.xStar‖ ≤ max h.γ 0 * h.ε := by
    calc
      ‖h.hessian x - h.hessian h.xStar‖ ≤ h.γ * ‖x - h.xStar‖ :=
        h.hessian_lipschitz h.xStar x hxStar_ball hx
      _ ≤ max h.γ 0 * ‖x - h.xStar‖ := by
        gcongr
        exact le_max_left h.γ 0
      _ ≤ max h.γ 0 * h.ε := by
        have hx_norm_lt : ‖x - h.xStar‖ < h.ε := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
        exact mul_le_mul_of_nonneg_left hx_norm_lt.le (le_max_right h.γ 0)
  have hmatrix_norm :
      ‖h.hessian x‖ ≤ ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by
    have htriangle :
        ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (h.hessian x - h.hessian h.xStar) (h.hessian h.xStar))
    calc
      ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := htriangle
      _ ≤ max h.γ 0 * h.ε + ‖h.hessian h.xStar‖ := by
        gcongr
      _ = ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by ring
  have hmatrix_norm_M : ‖h.hessian x‖ ≤ M := by
    dsimp [M, M0]
    linarith
  -- Rewrite the derivative through the concrete Hessian matrix representative and apply the
  -- uniform matrix-norm bound on the ball.
  calc
    ‖fderiv ℝ (gradient f) x‖
        = ‖((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian x))‖ := by
            rw [(h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
    _ = ‖h.hessian x‖ := by
          simpa using (Matrix.cstar_norm_def (h.hessian x)).symm
    _ ≤ M := hmatrix_norm_M

/-- Helper for Chapter05 Theorem 5.4.23: the source-ball Hessian bound makes `gradient f`
Lipschitz on that same ball with one uniform constant. -/
theorem restrictedBroyden_gradient_lipschitzOn_ball
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ L : NNReal, LipschitzOnWith L (gradient f) (Metric.ball h.xStar h.ε) := by
  obtain ⟨M, hM, hBound⟩ := restrictedBroyden_fderivGradient_norm_le_onBall f D h
  let L : NNReal := ⟨M, hM.le⟩
  have hBallConvex : Convex ℝ (Metric.ball h.xStar h.ε) := by
    simpa using convex_ball h.xStar h.ε
  have hGradDiff :
      ∀ x ∈ Metric.ball h.xStar h.ε, DifferentiableAt ℝ (gradient f) x := by
    intro x hx
    exact
      ((restricted_broyden_gradient_contDiffOn_ball f D h).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  refine ⟨L, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hxy :
      ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ := by
    simpa [norm_sub_rev] using
      hBallConvex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hGradDiff z hz)
        hBound
        hy
        hx
  -- Repackage the norm form as the `dist` form expected by `LipschitzOnWith`.
  change ‖gradient f x - gradient f y‖ ≤ ((⟨M, hM.le⟩ : NNReal) : ℝ) * ‖x - y‖
  simpa [L] using hxy


namespace Chapter03.InexactNewtonCollisionFree

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper for Chapter05 Theorem 5.4.23: a collision-free local copy of the bounded-forcing
predicate needed from the Chapter 3.6 inexact-Newton endgame. -/
def HasInexactNewtonForcingBound (ηSeq : ℕ → ℝ) (η : ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ηSeq k) ∧ ∀ k : ℕ, ηSeq k ≤ η

/-- Unfolding formula for the collision-free bounded-forcing predicate. -/
theorem hasInexactNewtonForcingBound_iff (ηSeq : ℕ → ℝ) (η : ℝ) :
    HasInexactNewtonForcingBound ηSeq η ↔
      (∀ k : ℕ, 0 ≤ ηSeq k) ∧ ∀ k : ℕ, ηSeq k ≤ η :=
  Iff.rfl

namespace HasInexactNewtonForcingBound

/-- A collision-free forcing bound records nonnegativity of each forcing term. -/
theorem nonneg {ηSeq : ℕ → ℝ} {η : ℝ}
    (h : HasInexactNewtonForcingBound ηSeq η) (k : ℕ) :
    0 ≤ ηSeq k :=
  h.1 k

/-- A collision-free forcing bound records the uniform upper bound `ηSeq k ≤ η`. -/
theorem le {ηSeq : ℕ → ℝ} {η : ℝ}
    (h : HasInexactNewtonForcingBound ηSeq η) (k : ℕ) :
    ηSeq k ≤ η :=
  h.2 k

end HasInexactNewtonForcingBound

end

/-- Helper for Chapter05 Theorem 5.4.23: along a sequence converging to a regular zero, the
function-value norm is eventually comparable to the ambient error norm. -/
theorem regularZero_eventuallyFunctionNormBounds
    (F : Point n → Point n) (xStar : Point n)
    (hRegular : IsRegularZero F xStar)
    {x : ℕ → Point n}
    (hx : Tendsto x atTop (nhds xStar)) :
    let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
    let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
    ∀ᶠ k in atTop,
      (1 / α) * ‖x k - xStar‖ ≤ ‖F (x k)‖ ∧
        ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := by
  let β : ℝ := ‖(fderiv ℝ F xStar).inverse‖
  let α : ℝ := max (‖fderiv ℝ F xStar‖ + 1 / (2 * β)) (2 * β)
  rcases
      (show ∃ δ > 0, ∀ ⦃y : Point n⦄, ‖y - xStar‖ < δ →
        (1 / α) * ‖y - xStar‖ ≤ ‖F y‖ ∧ ‖F y‖ ≤ α * ‖y - xStar‖ by
          simpa [β, α] using
            norm_image_bounds_near_root_of_invertible_fderiv F xStar hRegular) with
    ⟨δ, hδ, hδbound⟩
  have hxBall : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar δ := by
    -- Convergence to `xStar` eventually places the iterates inside the comparison ball.
    exact hx.eventually (Metric.ball_mem_nhds xStar hδ)
  filter_upwards [hxBall] with k hk
  have hkNorm : ‖x k - xStar‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hk
  -- Inside the small ball, the near-root comparison theorem gives the two-sided bound directly.
  exact hδbound hkNorm

/-- Helper for Chapter05 Theorem 5.4.23: along a sequence converging to a regular zero, the
function-value norm is eventually bounded by a constant multiple of the source norm induced by
`fderiv ℝ F xStar`. -/
theorem regularZero_functionNorm_isBigO_sourceNorm_of_tendsto
    (F : Point n → Point n) (xStar : Point n)
    (hRegular : IsRegularZero F xStar)
    {x : ℕ → Point n}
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
    simpa [A, α, β] using regularZero_eventuallyFunctionNormBounds F xStar hRegular hx
  refine IsBigO.of_bound (α * μ) ?_
  filter_upwards [hcomparison] with k hk
  have hkAmbient :
      ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
    -- Convert the ambient error to the source norm using the regular-zero comparison.
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar hRegular (x k - xStar)
  have hkBound :
      ‖F (x k)‖ ≤ (α * μ) * ‖A (x k - xStar)‖ := by
    calc
      ‖F (x k)‖ ≤ α * ‖x k - xStar‖ := hk.2
      _ ≤ α * (μ * ‖A (x k - xStar)‖) := by
        gcongr
      _ = (α * μ) * ‖A (x k - xStar)‖ := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using hkBound

/-- Helper for Chapter05 Theorem 5.4.23: residuals that are little-`o` of the source norm force
the next source-norm error to be little-`o` of the current source-norm error. -/
theorem inexactNewton_sourceNorm_step_bound_by_residual
    (F : Point n → Point n) (xStar : Point n) (γ : ℝ)
    (x s r : ℕ → Point n) (ηSeq : ℕ → ℝ) (k : ℕ)
    (hRegular : IsRegularZero F xStar)
    (hγ_nonneg : 0 ≤ γ)
    (hInexact : IsInexactNewtonSequence F x s r ηSeq)
    (hLocal :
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
  let e : Point n := x k - xStar
  let z : Point n := r k + (B - A) e - (F (x k) - F xStar - A e)
  have hμ_nonneg : 0 ≤ μ := by
    -- The comparison constant is a maximum of operator norms.
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hAinv : A.IsInvertible := hRegular.2.2
  have hBinv : B.IsInvertible := hLocal.1
  have h_root : F xStar = 0 := hRegular.1
  have hstep :
      x (k + 1) - xStar = B.inverse z := by
    -- Rewrite the next error through the exact bracket identity from Theorem 3.6.2.
    have hbracket : B (x (k + 1) - xStar) = z := by
      simpa [A, B, e, z] using
        inexact_newton_step_bracket_identity F xStar x s r ηSeq k h_root hInexact
    have hstep' : B.inverse (B (x (k + 1) - xStar)) = B.inverse z := congrArg B.inverse hbracket
    simpa [hBinv.inverse_apply_self] using hstep'
  have hremainder :
      ‖F (x k) - F xStar - A e‖ ≤ γ * ‖e‖ := by
    -- The fourth local estimate is exactly the remainder term needed in the bracket bound.
    simpa [A, e] using hLocal.2.2.2
  have hderivTerm :
      ‖(B - A) e‖ ≤ γ * ‖e‖ := by
    -- The derivative drift is controlled by the operator-norm perturbation estimate.
    calc
      ‖(B - A) e‖ ≤ ‖B - A‖ * ‖e‖ := (B - A).le_opNorm e
      _ ≤ γ * ‖e‖ := by
        gcongr
        exact hLocal.2.1
  have hzTriangle :
      ‖z‖ ≤ ‖r k‖ + ‖(B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
    -- Split the bracket into the residual, derivative drift, and Taylor remainder pieces.
    have hz₁ :
        ‖z‖ ≤ ‖r k + (B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
      simpa [z] using norm_sub_le (r k + (B - A) e) (F (x k) - F xStar - A e)
    have hz₂ :
        ‖r k + (B - A) e‖ ≤ ‖r k‖ + ‖(B - A) e‖ := norm_add_le _ _
    linarith
  have hzRaw :
      ‖z‖ ≤ ‖r k‖ + γ * ‖e‖ + γ * ‖e‖ := by
    -- Insert the derivative and remainder bounds into the triangle estimate.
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
    source_inverse_prefactor_bound A B μ γ hAinv rfl hγ_nonneg hLocal.2.2.1 z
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

/-- Helper for Chapter05 Theorem 5.4.23: residuals that are little-`o` of the source norm force
the next source-norm error to be little-`o` of the current source-norm error. -/
theorem inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO
    (F : Point n → Point n) (xStar : Point n)
    (hRegular : IsRegularZero F xStar)
    {x s r : ℕ → Point n} {ηSeq : ℕ → ℝ}
    (hInexact : IsInexactNewtonSequence F x s r ηSeq)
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
    -- Pick a small positive `γ` so the drift term costs at most half the tolerance `c`.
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
  rcases regular_zero_local_gamma_estimates F xStar γ hRegular hγ_pos with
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
    -- Ask the little-`o` residual bound for the precise tolerance used in the source estimate.
    simpa [A] using hres.def hscale_pos
  filter_upwards [hxBall, hresSmall] with k hkBall hkRes
  have hkAmbient :
      ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
    -- The ambient error is controlled by the source norm at every iterate.
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar hRegular (x k - xStar)
  have hkStep :
      ‖A (x (k + 1) - xStar)‖ ≤
        (1 + μ * γ) * ‖r k‖ +
          ((1 + μ * γ) * (2 * μ * γ)) * ‖A (x k - xStar)‖ := by
    -- Feed the local `γ`-ball estimates into the residual-plus-drift source bound.
    simpa [A, μ] using
      inexactNewton_sourceNorm_step_bound_by_residual F xStar γ x s r ηSeq k hRegular
        hγ_nonneg hInexact (hlocal hkBall) hkAmbient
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
  have hkFinal :
      ‖A (x (k + 1) - xStar)‖ ≤ c * ‖A (x k - xStar)‖ := by
    -- Split the one-step source estimate into residual and drift pieces, each using half of `c`.
    calc
      ‖A (x (k + 1) - xStar)‖ ≤
          (1 + μ * γ) * ‖r k‖ +
            ((1 + μ * γ) * (2 * μ * γ)) * ‖A (x k - xStar)‖ := hkStep
      _ ≤ (c / 2) * ‖A (x k - xStar)‖ + (c / 2) * ‖A (x k - xStar)‖ := by
        gcongr
      _ = c * ‖A (x k - xStar)‖ := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using hkFinal

/-- Helper for Chapter05 Theorem 5.4.23: source-norm superlinearity transports to the ambient
Euclidean norm by the regular-zero norm comparison. -/
theorem regularZero_ambient_isLittleO_of_sourceNorm_isLittleO
    (F : Point n → Point n) (xStar : Point n)
    (hRegular : IsRegularZero F xStar)
    {x : ℕ → Point n}
    (hsource :
      (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) :
    (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hnextBigO :
      (fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop]
        fun k ↦ ‖A (x (k + 1) - xStar)‖ := by
    -- The ambient next-step error is bounded by the corresponding source norm.
    refine IsBigO.of_bound μ <| Filter.Eventually.of_forall ?_
    intro k
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar hRegular
      (x (k + 1) - xStar)
  have hcurrBigO :
      (fun k ↦ ‖A (x k - xStar)‖) =O[atTop] fun k ↦ ‖x k - xStar‖ := by
    -- The source norm is bounded above by a fixed multiple of the ambient error.
    refine IsBigO.of_bound μ <| Filter.Eventually.of_forall ?_
    intro k
    simpa [A, μ] using (source_norm_equiv_of_regular_zero F xStar hRegular (x k - xStar)).2
  exact (hnextBigO.trans_isLittleO hsource).trans_isBigO hcurrBigO

/-- Helper for Chapter05 Theorem 5.4.23: a residual estimate `‖rₖ‖ = o(‖F xₖ‖)` already yields
superlinear convergence of the inexact-Newton iterates, without reopening the unavailable
top-level Chapter 3.6 wrapper. -/
theorem inexactNewton_qSuperlinear_of_residual_isLittleO
    (F : Point n → Point n) (xStar : Point n)
    (hRegular : IsRegularZero F xStar)
    (x s r : ℕ → Point n) (ηSeq : ℕ → ℝ)
    (hInexact : IsInexactNewtonSequence F x s r ηSeq)
    (hx : Tendsto x atTop (nhds xStar))
    (hResidualLittleO : ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖F (x k)‖)) :
    HasSuperlinearConvergenceTo x xStar := by
  have hFBigO :
      ((fun k ↦ ‖F (x k)‖) =O[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖) :=
    regularZero_functionNorm_isBigO_sourceNorm_of_tendsto F xStar hRegular hx
  have hResidualSource :
      (fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ := by
    -- First convert the ambient residual estimate to the source norm at the regular zero.
    exact hResidualLittleO.trans_isBigO hFBigO
  have hSource :
      (fun k ↦ ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖) =o[atTop]
        fun k ↦ ‖fderiv ℝ F xStar (x k - xStar)‖ :=
    inexactNewton_sourceNorm_isLittleO_of_residual_isLittleO F xStar hRegular hInexact hx
      hResidualSource
  have hAmbient :
      (fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖ :=
    regularZero_ambient_isLittleO_of_sourceNorm_isLittleO F xStar hRegular hSource
  -- Package the already proved convergence and ambient little-`o` rate into the canonical owner.
  exact ⟨hx, hAmbient⟩

end Chapter03.InexactNewtonCollisionFree

/- Moved to `Theorem_5_4_23/Assumptions.lean` so later files can import the ball-local
quadratic-form bound without importing this full source-facing theorem file.
/-- Helper for Chapter05 Theorem 5.4.23: the source Hessian-Lipschitz control on
`Metric.ball h.xStar h.ε` yields a concrete quadratic-form upper bound on that same ball. -/
theorem restrictedBroyden_hessianQuadraticUpperBoundOnBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ M > 0, ∀ x ∈ Metric.ball h.xStar h.ε, ∀ u : Point n,
      dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) ≤ M * ‖u‖ ^ (2 : ℕ) := by
  let M0 : ℝ := ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε
  let M : ℝ := M0 + 1
  have hM0_nonneg : 0 ≤ M0 := by
    dsimp [M0]
    have hmax_nonneg : 0 ≤ max h.γ 0 := le_max_right h.γ 0
    exact add_nonneg (norm_nonneg _) (mul_nonneg hmax_nonneg h.ε_pos.le)
  refine ⟨M, by
    dsimp [M]
    linarith, ?_⟩
  intro x hx u
  have hxStar_ball : h.xStar ∈ Metric.ball h.xStar h.ε := by
    simpa [Metric.mem_ball] using h.ε_pos
  have hx_norm_lt : ‖x - h.xStar‖ < h.ε := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have hdiff_norm :
      ‖h.hessian x - h.hessian h.xStar‖ ≤ max h.γ 0 * h.ε := by
    calc
      ‖h.hessian x - h.hessian h.xStar‖ ≤ h.γ * ‖x - h.xStar‖ :=
        h.hessian_lipschitz h.xStar x hxStar_ball hx
      _ ≤ max h.γ 0 * ‖x - h.xStar‖ := by
        gcongr
        exact le_max_left h.γ 0
      _ ≤ max h.γ 0 * h.ε := by
        gcongr
  have hmatrix_norm :
      ‖h.hessian x‖ ≤ ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by
    have htriangle :
        ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (h.hessian x - h.hessian h.xStar) (h.hessian h.xStar))
    calc
      ‖h.hessian x‖ ≤ ‖h.hessian x - h.hessian h.xStar‖ + ‖h.hessian h.xStar‖ := htriangle
      _ ≤ max h.γ 0 * h.ε + ‖h.hessian h.xStar‖ := by
        gcongr
      _ = ‖h.hessian h.xStar‖ + max h.γ 0 * h.ε := by ring
  have hmatrix_norm_M : ‖h.hessian x‖ ≤ M := by
    dsimp [M, M0]
    linarith
  have hinner :
      dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) =
        inner ℝ ((Matrix.toEuclideanLin (h.hessian x)) u) u := by
    have hdot :=
      EuclideanSpace.inner_eq_star_dotProduct
        ((Matrix.toEuclideanLin (h.hessian x)) u) u
    rw [Matrix.ofLp_toEuclideanLin_apply] at hdot
    simpa using hdot.symm
  have hmulVec :
      ‖(Matrix.toEuclideanLin (h.hessian x)) u‖ ≤ ‖h.hessian x‖ * ‖u‖ := by
    simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec (h.hessian x) u
  -- Bound the quadratic form by the Euclidean operator norm of the matrix representative.
  calc
    dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) =
        inner ℝ ((Matrix.toEuclideanLin (h.hessian x)) u) u := hinner
    _ ≤ ‖(Matrix.toEuclideanLin (h.hessian x)) u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖h.hessian x‖ * ‖u‖) * ‖u‖ := by
      exact mul_le_mul_of_nonneg_right hmulVec (norm_nonneg _)
    _ ≤ (M * ‖u‖) * ‖u‖ := by
      gcongr
    _ = M * ‖u‖ ^ (2 : ℕ) := by
      ring
-/

/-- Helper for Chapter05 Theorem 5.4.23: on the local source ball, the uniform-convex Hessian
bound upgrades to a strong-monotonicity estimate for `gradient f`, hence bounds the distance to
`h.xStar` by the gradient norm. -/
theorem restrictedBroydenDistance_le_mulGradient_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∃ c > 0, ∀ x ∈ Metric.ball h.xStar h.ε,
      ‖x - h.xStar‖ ≤ (1 / c) * ‖gradient f x‖ := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_ball h.xStar h.ε
  have hC2 : ContDiffOn ℝ 2 f U := h.contDiffOn.mono h.ball_subset_domain
  have hStrongMono :
      stronglyMonotoneOperatorOn (fun x : U ↦ gradient f x) Set.univ := by
    -- Convert the source Hessian lower bound on the local ball into strong monotonicity of
    -- the gradient on that same ball.
    refine
      (gradientStrongMonotoneOn_iff_iteratedFDeriv_uniformly_pos
        hU_open hU_convex hC2).2 ?_
    refine ⟨h.m, h.m_pos, ?_⟩
    intro x hx u
    have hC2x : ContDiffAt ℝ 2 f x := hC2.contDiffAt (hU_open.mem_nhds hx)
    have hdiag :
        (iteratedFDeriv ℝ 2 f x) ![u, u] =
          dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) := by
      -- Rewrite the iterated derivative through the gradient derivative, then use the packaged
      -- Hessian matrix witness at `x`.
      calc
        (iteratedFDeriv ℝ 2 f x) ![u, u]
            = inner ℝ u ((fderiv ℝ (gradient f) x) u) := by
                exact iteratedFDerivDiag_eq_inner_fderivGradient_local hC2x
        _ = inner ℝ u (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian x)) u) := by
              rw [(h.hessian_hasFDerivAt x (h.ball_subset_domain hx)).fderiv]
        _ = dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) := by
            simpa using Matrix.inner_toEuclideanCLM (h.hessian x) u u
    -- Rewrite the source matrix lower bound to the iterated-derivative diagonal required by the
    -- Chapter 1 strong-monotonicity criterion.
    calc
      h.m * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin (h.hessian x) u) :=
        h.uniform_convex x (h.ball_subset_domain hx) u
      _ = (iteratedFDeriv ℝ 2 f x) ![u, u] := by
          rw [hdiag]
  rcases hStrongMono with ⟨c, hc, hmono⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  let xU : U := ⟨x, hx⟩
  let xStarU : U := ⟨h.xStar, by simpa [U, Metric.mem_ball] using h.ε_pos⟩
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished point is a local minimizer, hence stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hmono_x :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤
        inner ℝ (gradient f x - gradient f h.xStar) (x - h.xStar) := by
    -- Apply strong monotonicity to the current ball point and the stationary center `h.xStar`.
    simpa [xU, xStarU, U] using (@hmono xU xStarU (by simp) (by simp))
  have hquad :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ ‖x - h.xStar‖ * ‖gradient f x‖ := by
    have hinner_le :
        inner ℝ (gradient f x - gradient f h.xStar) (x - h.xStar) ≤
          ‖gradient f x - gradient f h.xStar‖ * ‖x - h.xStar‖ :=
      real_inner_le_norm _ _
    exact le_trans hmono_x <| by
      simpa [hGradStarZero, mul_comm, mul_left_comm, mul_assoc] using hinner_le
  by_cases hdist_zero : ‖x - h.xStar‖ = 0
  · -- If the current point already equals `h.xStar`, the estimate is immediate.
    simpa [hdist_zero] using (show 0 ≤ (1 / c) * ‖gradient f x‖ from by positivity)
  · have hdist_pos : 0 < ‖x - h.xStar‖ := by
      exact lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdist_zero)
    have hlinear : c * ‖x - h.xStar‖ ≤ ‖gradient f x‖ := by
      -- Cancel one positive distance factor from the quadratic strong-monotonicity estimate.
      nlinarith [hquad, hc, norm_nonneg (gradient f x), norm_nonneg (x - h.xStar)]
    have hdiv : ‖x - h.xStar‖ ≤ ‖gradient f x‖ / c := by
      exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hlinear)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- Helper for Chapter05 Theorem 5.4.23: the uniform-convex Hessian lower bound makes the
ambient gradient field strongly monotone along every chord of the convex domain `D`. -/
theorem restrictedBroyden_gradientStrongMonotoneAlongChord_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ {x y : Point n}, x ∈ D → y ∈ D →
      h.m * ‖y - x‖ ^ (2 : ℕ) ≤ dotProduct (gradient f y - gradient f x) (y - x) := by
  intro x y hx hy
  let g : ℝ → ℝ := fun t ↦ inner ℝ ((gradient f) (AffineMap.lineMap x y t)) (y - x)
  have hGateaux :
      ∀ z ∈ D,
        IsGateauxDerivativeWithinAt ℝ D (gradient f) z
          (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian z))) := by
    intro z hz d
    -- The packaged Hessian differentiates the ambient gradient field, so each chord direction
    -- inherits the corresponding line derivative within `D`.
    exact (h.hessian_hasFDerivAt z hz).hasLineDerivAt d |>.hasLineDerivWithinAt D
  have hSegmentDeriv :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          (fun s ↦ (gradient f) (AffineMap.lineMap x y s))
          ((((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian (AffineMap.lineMap x y t))) (y - x)))
          (Set.Icc (0 : ℝ) 1)
          t := by
    -- Pull the gradient derivative back to the scalar segment parameter.
    simpa using
      segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt
        h.convex_domain
        hGateaux
        hx
        hy
  have hDerivWithin :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          g
          (inner ℝ
            (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian (AffineMap.lineMap x y t))) (y - x))
            (y - x))
          (Set.Icc (0 : ℝ) 1)
          t := by
    intro t ht
    -- Compose the segment derivative with the fixed linear functional
    -- `v ↦ dotProduct v (y - x)`.
    have hComp :
        HasDerivWithinAt
          (((InnerProductSpace.toDual ℝ (Point n) (y - x)) : Point n →L[ℝ] ℝ) ∘
            fun s ↦ (gradient f) (AffineMap.lineMap x y s))
          (((InnerProductSpace.toDual ℝ (Point n) (y - x)) :
            Point n →L[ℝ] ℝ)
            (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian (AffineMap.lineMap x y t))) (y - x)))
          (Set.Icc (0 : ℝ) 1)
          t :=
      ((InnerProductSpace.toDual ℝ (Point n) (y - x)).hasFDerivAt.comp_hasDerivWithinAt t
        (hSegmentDeriv t ht))
    convert hComp using 1
    · ext s
      simp [g, InnerProductSpace.toDual_apply_apply]
    · rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_sub_left]
  have hCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- A derivative within the closed interval already gives continuity there.
    exact (hDerivWithin t ht).continuousWithinAt
  have hDiff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    -- Interior interval points upgrade the within-derivative to an ordinary derivative.
    have hAt :
        HasDerivAt g
          (inner ℝ
            (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (h.hessian (AffineMap.lineMap x y t))) (y - x))
            (y - x))
          t :=
      (hDerivWithin t (Set.mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact hAt.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hmvt⟩ := exists_deriv_eq_slope g zero_lt_one hCont hDiff
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc_of_Ioo ht
  have hPointMem : AffineMap.lineMap x y t ∈ D := h.convex_domain.lineMap_mem hx hy ht_mem
  have hDerivEq :
      deriv g t =
        inner ℝ
          (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
            (h.hessian (AffineMap.lineMap x y t))) (y - x))
          (y - x) := by
    -- Read the ordinary derivative off the within-derivative formula.
    simpa using
      ((hDerivWithin t ht_mem).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  have hLower :
      h.m * ‖y - x‖ ^ (2 : ℕ) ≤ deriv g t := by
    -- Apply the source Hessian lower bound at the mean-value point on the chord.
    rw [hDerivEq]
    let H : Point n →L[ℝ] Point n :=
      ((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
        (h.hessian (AffineMap.lineMap x y t)))
    have hLowerInner :
        h.m * ‖y - x‖ ^ (2 : ℕ) ≤ inner ℝ (H (y - x)) (y - x) := by
      calc
        h.m * ‖y - x‖ ^ (2 : ℕ) ≤ dotProduct (y - x) (H (y - x)) := by
          simpa [H] using h.uniform_convex (AffineMap.lineMap x y t) hPointMem (y - x)
        _ = inner ℝ (H (y - x)) (y - x) := by
          rw [dotProduct_eq_inner_local, map_sub, inner_sub_right, inner_sub_left, real_inner_comm]
    exact hLowerInner
  have hSlope :
      deriv g t = dotProduct (gradient f y - gradient f x) (y - x) := by
    -- The mean-value slope is exactly the secant pairing of the endpoint gradients.
    calc
      deriv g t = (g 1 - g 0) / (1 - 0) := hmvt
      _ = g 1 - g 0 := by ring
      _ = inner ℝ (gradient f y - gradient f x) (y - x) := by
            simp [g, inner_sub_left]
      _ = dotProduct (gradient f y - gradient f x) (y - x) := by
            simp [PiLp.inner_apply, dotProduct, mul_comm]
  linarith

/-- Helper for Chapter05 Theorem 5.4.23: the chordwise strong monotonicity on `D` bounds the
global distance to `h.xStar` by the ambient gradient norm. -/
theorem restrictedBroyden_distance_le_invMulGradient_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ D, ‖x - h.xStar‖ ≤ (1 / h.m) * ‖gradient f x‖ := by
  intro x hx
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished point is a local minimizer, hence stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hmono :
      h.m * ‖x - h.xStar‖ ^ (2 : ℕ) ≤
        dotProduct (gradient f x - gradient f h.xStar) (x - h.xStar) :=
    restrictedBroyden_gradientStrongMonotoneAlongChord_onDomain f D h h.xStar_mem hx
  have hquad :
      h.m * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ ‖gradient f x‖ * ‖x - h.xStar‖ := by
    have hinner_le :
        inner ℝ (gradient f x - gradient f h.xStar) (x - h.xStar) ≤
          ‖gradient f x - gradient f h.xStar‖ * ‖x - h.xStar‖ :=
      real_inner_le_norm _ _
    exact le_trans hmono <| by
      simpa [dotProduct_eq_inner_local, hGradStarZero, mul_comm, mul_left_comm, mul_assoc] using
        hinner_le
  by_cases hdist_zero : ‖x - h.xStar‖ = 0
  · -- At the minimizer the estimate is immediate.
    have hm_inv_nonneg : 0 ≤ 1 / h.m := one_div_nonneg.mpr h.m_pos.le
    have hrhs_nonneg : 0 ≤ (1 / h.m) * ‖gradient f x‖ :=
      mul_nonneg hm_inv_nonneg (norm_nonneg _)
    simpa [hdist_zero] using hrhs_nonneg
  · have hdist_pos : 0 < ‖x - h.xStar‖ := by
      exact lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdist_zero)
    have hlinear : h.m * ‖x - h.xStar‖ ≤ ‖gradient f x‖ := by
      -- Cancel one positive distance factor from the quadratic monotonicity estimate.
      nlinarith [hquad, h.m_pos, norm_nonneg (gradient f x), norm_nonneg (x - h.xStar)]
    have hdiv : ‖x - h.xStar‖ ≤ ‖gradient f x‖ / h.m := by
      exact (le_div_iff₀ h.m_pos).2 (by simpa [mul_comm] using hlinear)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- Helper for Chapter05 Theorem 5.4.23: vanishing recorded gradient norms force the restricted-
Broyden iterates to converge to `h.xStar` once the domain-level distance estimate is available. -/
theorem restrictedBroyden_tendsto_of_gradientNorm_tendsto_zero_onDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hGradZero : Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    Tendsto A atTop (nhds h.xStar) := by
  have hdistBound :
      ∀ᶠ k in atTop, ‖A k - h.xStar‖ ≤ (1 / h.m) * ‖A.g k‖ := by
    filter_upwards [] with k
    have hgk : gradient f (A k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    simpa [hgk] using
      restrictedBroyden_distance_le_invMulGradient_onDomain f D h (A k) (A.iterates_mem k)
  have hmajor :
      Tendsto (fun k ↦ (1 / h.m) * ‖A.g k‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the limit `0`.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / h.m) atTop (nhds (1 / h.m))).mul
        hGradZero)
  have hdistZero :
      Tendsto (fun k ↦ ‖A k - h.xStar‖) atTop (nhds 0) := by
    -- Squeeze the iterate distance between `0` and the vanishing gradient majorant.
    exact squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hdistBound hmajor
  -- Vanishing distance to `h.xStar` is exactly convergence of the iterate sequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hdistZero

/-- Helper for Chapter05 Theorem 5.4.23: if the recorded gradient norms vanish along any
subsequence, the corresponding restricted-Broyden subsequence already converges to `h.xStar`
through the domain-level distance estimate. -/
theorem restrictedBroyden_subsequence_tendstoXStar_of_gradientNorm_tendsto_zero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hGradZero : Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0)) :
    Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar) := by
  have hdistBound :
      ∀ᶠ i in atTop, ‖A (s i) - h.xStar‖ ≤ (1 / h.m) * ‖A.g (s i)‖ := by
    filter_upwards [] with i
    have hgsi : gradient f (A (s i)) = A.g (s i) := by
      simpa using (A.hasGradientAt (s i)).gradient
    -- Rewrite the domain-level distance estimate through the stored gradients on the subsequence.
    simpa [hgsi] using
      restrictedBroyden_distance_le_invMulGradient_onDomain
        f D h (A (s i)) (A.iterates_mem (s i))
  have hmajor :
      Tendsto (fun i ↦ (1 / h.m) * ‖A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the subsequence gradient limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / h.m) atTop (nhds (1 / h.m))).mul
        hGradZero)
  have hdistZero :
      Tendsto (fun i ↦ ‖A (s i) - h.xStar‖) atTop (nhds 0) := by
    -- Squeeze the subsequence distances between `0` and the vanishing gradient majorant.
    exact squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) hdistBound hmajor
  -- Vanishing distance to `h.xStar` is exactly convergence of the subsequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hdistZero

/-- Helper for Chapter05 Theorem 5.4.23: the actual restricted-Broyden forcing sequence should
first converge to the local minimizer before the Chapter 3 tail argument is invoked. -/
theorem restrictedBroyden_gradient_tendsto_zero_of_tendsto
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    Tendsto A.g atTop (nhds 0) := by
  have hGradAt : ContinuousAt (gradient f) h.xStar := by
    -- The packaged Hessian derivative makes `gradient f` continuous at the distinguished root.
    exact (h.hessian_hasFDerivAt h.xStar h.xStar_mem).continuousAt
  have hGradTendsto :
      Tendsto A.g atTop (nhds (gradient f h.xStar)) := by
    -- Transport convergence of the iterates through continuity of the ambient gradient field.
    convert hGradAt.tendsto.comp hA using 1
    funext k
    simpa using (A.hasGradientAt k).gradient.symm
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The local minimizer `h.xStar` is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  simpa [hGradStarZero] using hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: convergence of the iterates forces the recorded
gradient norms `‖A.g k‖` to vanish. -/
theorem restrictedBroyden_gradientNorm_tendsto_zero_of_tendsto
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0) := by
  -- Apply norm continuity to the vector convergence from the previous helper.
  simpa using (restrictedBroyden_gradient_tendsto_zero_of_tendsto f D h A hA).norm

/-- Helper for Chapter05 Theorem 5.4.23: a restricted-Broyden iterate can never equal `h.xStar`
because `h.xStar` is stationary while the method records a nonzero gradient at every step. -/
theorem restrictedBroyden_ne_xStar
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    A k ≠ h.xStar := by
  intro hk
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hgk : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hgk_zero : A.g k = 0 := by
    -- Rewriting the current iterate to `h.xStar` collapses the stored gradient to zero.
    rw [← hgk, hk, hGradStarZero]
  exact A.gradient_ne k hgk_zero

/-- Helper for Chapter05 Theorem 5.4.23: if the recorded gradient norms do not tend to `0`,
some strictly increasing subsequence stays uniformly away from `0`. -/
theorem restrictedBroyden_gradientNormLowerBoundSubsequence_of_not_tendsto_zero
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hNot : ¬ Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    ∃ εg > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, εg ≤ ‖A.g (t i)‖ := by
  obtain ⟨εg, hεg, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero (fun k ↦ ‖A.g k‖) hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨εg, hεg, t, htMono, ?_⟩
  intro i
  simpa using htLarge i

/-- Helper for Chapter05 Theorem 5.4.23: positive-definite restricted-Broyden stages make the
search direction form an acute angle with the negative recorded gradient. -/
theorem restrictedBroyden_directionCos_pos
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) :
    ∀ k : ℕ, 0 < Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
  intro k
  have hg_norm : 0 < ‖A.g k‖ := by
    exact norm_pos_iff.mpr (A.gradient_ne k)
  have hDescent :
      inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    -- Positive definiteness of `B k` makes the realized Newton direction a descent direction.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt k).gradient] using
      A.direction_isDescentDirectionAt (hB_posDef k)
  have hd_ne : A.d k ≠ 0 := by
    intro hd
    simpa [hd] using hDescent
  have hd_norm : 0 < ‖A.d k‖ := norm_pos_iff.mpr hd_ne
  have hcos_id :
      ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) =
        -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    -- Rewrite the source cosine factor through the normalized directional derivative.
    simpa [(A.hasGradientAt k).gradient] using
      gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
        f (A k) (A.d k)
  have hrhs_pos : 0 < -(inner ℝ (A.g k) (A.d k) / ‖A.d k‖) := by
    have hdiv_neg : inner ℝ (A.g k) (A.d k) / ‖A.d k‖ < 0 := by
      simpa [(A.hasGradientAt k).gradient] using div_neg_of_neg_of_pos hDescent hd_norm
    linarith
  have hprod_pos :
      0 < ‖A.g k‖ * Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) := by
    rw [hcos_id]
    exact hrhs_pos
  -- The cosine factor is positive because the gradient norm is already positive.
  nlinarith

/-- Helper for Chapter05 Theorem 5.4.23: if the restricted-Broyden cosine factor does not tend
to `0`, a monotone subsequence stays uniformly away from `0`. -/
theorem restrictedBroyden_directionCosLowerBoundSubsequence
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (hNot :
      ¬ Tendsto
        (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
        atTop
        (nhds 0)) :
    ∃ cCos > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i))) := by
  obtain ⟨cCos, hcCos, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero
      (fun k ↦ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)))
      hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨cCos, hcCos, t, htMono, ?_⟩
  intro i
  have hAbs :
      cCos ≤ |Real.cos (InnerProductGeometry.angle (A.d (t i)) (-A.g (t i)))| := by
    simpa using htLarge i
  -- Positivity from the restricted-Broyden descent direction removes the absolute value.
  simpa [abs_of_pos (restrictedBroyden_directionCos_pos A hB_posDef (t i))] using hAbs

/-- Helper for Chapter05 Theorem 5.4.23: if the cosine observable along a large-gradient
subsequence does not tend to `0`, a strictly increasing subsubsequence stays uniformly away from
`0`. -/
theorem RestrictedBroydenMethod.exists_directionCosLowerBoundSubseq_of_gradNormLowerBound
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ}
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hNot :
      ¬ Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0)) :
    ∃ cCos > 0, ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) := by
  obtain ⟨cCos, hcCos, hFreq⟩ :=
    frequentlyNormGe_of_not_tendsto_zero
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨cCos, hcCos, t, htMono, ?_⟩
  intro i
  have hAbs :
      cCos ≤ |Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i))))| := by
    simpa using htLarge i
  have hg_ne : A.g (s (t i)) ≠ 0 := by
    exact norm_pos_iff.mp (lt_of_lt_of_le hεg (hsLarge (t i)))
  have hCosPos :
      0 < Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) := by
    -- Positivity of the cosine observable on the large-gradient subsequence removes the absolute
    -- value on the extracted subsubsequence.
    exact restrictedBroyden_directionCos_pos A hB_posDef (s (t i))
  simpa [abs_of_pos hCosPos] using hAbs

/-- Helper for Chapter05 Theorem 5.4.23: the Wolfe-Powell restricted-Broyden objective trace is
antitone because every Armijo decrease term is nonpositive along the descent direction. -/
theorem restrictedBroyden_objective_antitone_of_wolfePowell
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef) :
    Antitone (fun k ↦ f (A k)) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  refine antitone_nat_of_succ_le ?_
  intro k
  have hDescent : IsDescentDirectionAt f (A k) (A.d k) :=
    A.direction_isDescentDirectionAt (hB_posDef k)
  have hgk : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  rcases A.stepSpec k with ⟨_, hα, _, _, _, _, _, hParams, hArmijo, _⟩
  rcases wolfePowellParameters_iff.mp hParams with ⟨hρ, _, _⟩
  have hDirNeg : dotProduct (A.g k) (A.d k) < 0 := by
    simpa [isDescentDirectionAt_iff, hgk, dotProduct, PiLp.inner_apply, mul_comm] using hDescent
  have hArmijoTerm_nonpos :
      A.rho * A.α k * dotProduct (A.g k) (A.d k) ≤ 0 := by
    have hscale_pos : 0 < A.rho * A.α k := by positivity
    nlinarith
  -- Combine Armijo decrease with negativity of the directional derivative.
  calc
    f (A (k + 1))
        ≤ f (A k) + A.rho * A.α k * dotProduct (A.g k) (A.d k) := by
            simpa [dotProduct, PiLp.inner_apply, mul_comm] using hArmijo
    _ ≤ f (A k) := by linarith

/-- Helper for Chapter05 Theorem 5.4.23: once the Wolfe-Powell objective trace is antitone,
every restricted-Broyden iterate stays in the anchored lower level set at `A 0`. -/
theorem restrictedBroyden_iterates_mem_lowerLevelSetOn_start
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hObjAntitone : Antitone (fun k ↦ f (A k))) :
    ∀ k : ℕ, A k ∈ lowerLevelSetOn D f (A 0) := by
  intro k
  -- Combine iterate domain membership with the antitone objective trace.
  rw [mem_lowerLevelSetOn]
  exact ⟨A.iterates_mem k, hObjAntitone (Nat.zero_le k)⟩

/-- Helper for Chapter05 Theorem 5.4.23: if the anchored start value lies strictly below the
quadratic suboptimality barrier at radius `R`, then the whole anchored lower level set is trapped
in the closed ball of radius `R` around `h.xStar`. -/
theorem HasRestrictedBroydenLocalSuperlinearAssumptions.lowerLevelSetOn_subset_closedBall_of_gap
    {f : Point n → ℝ} {D : Set (Point n)}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    {x0 : Point n} {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hx0_gap : f x0 - f h.xStar < c * R ^ (2 : ℕ)) :
    ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f x0 → x ∈ Metric.closedBall h.xStar R := by
  intro x hx
  rcases hx with ⟨hxD, hxLevel⟩
  rw [Metric.mem_closedBall]
  have hUpperGap : f x - f h.xStar ≤ f x0 - f h.xStar := by
    -- The anchored lower-level-set condition compares the current objective value to the start.
    linarith
  have hBarrier :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) < c * R ^ (2 : ℕ) := by
    -- The domain suboptimality barrier and the anchored objective upper bound squeeze the
    -- admissible radius.
    exact lt_of_le_of_lt (hSubopt x hxD) (lt_of_le_of_lt hUpperGap hx0_gap)
  have hSq :
      ‖x - h.xStar‖ ^ (2 : ℕ) < R ^ (2 : ℕ) := by
    -- Cancel the positive barrier constant to expose the distance square.
    nlinarith [hBarrier, hc_pos]
  have hSqLe :
      ‖x - h.xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) :=
    le_of_lt hSq
  have hNormLe : ‖x - h.xStar‖ ≤ R := by
    -- Nonnegativity of both radii upgrades the squared estimate to the metric estimate.
    exact (sq_le_sq₀ (norm_nonneg _) hR_nonneg).1 <| by
      simpa [pow_two] using hSqLe
  simpa [dist_eq_norm] using hNormLe

/-- Helper for Chapter05 Theorem 5.4.23: the same anchored lower-level-set localization remains
valid when the start gap is only bounded above by the quadratic barrier at radius `R`. -/
theorem HasRestrictedBroydenLocalSuperlinearAssumptions.lowerLevelSetOn_subset_closedBall_of_gap_le
    {f : Point n → ℝ} {D : Set (Point n)}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    {x0 : Point n} {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hx0_gap : f x0 - f h.xStar ≤ c * R ^ (2 : ℕ)) :
    ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f x0 → x ∈ Metric.closedBall h.xStar R := by
  intro x hx
  rcases hx with ⟨hxD, hxLevel⟩
  rw [Metric.mem_closedBall]
  have hUpperGap : f x - f h.xStar ≤ f x0 - f h.xStar := by
    -- The anchored lower-level-set condition still compares the current objective value with the
    -- start, even without a strict start-gap witness.
    linarith
  have hBarrier :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ c * R ^ (2 : ℕ) := by
    -- Combine the domain quadratic barrier with the non-strict start-gap bound at radius `R`.
    exact le_trans (hSubopt x hxD) <| le_trans hUpperGap hx0_gap
  have hSqLe :
      ‖x - h.xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
    -- Cancel the positive barrier constant to expose the squared distance bound.
    nlinarith [hBarrier, hc_pos]
  have hNormLe : ‖x - h.xStar‖ ≤ R := by
    -- Nonnegativity of both radii upgrades the squared estimate to the metric estimate.
    exact (sq_le_sq₀ (norm_nonneg _) hR_nonneg).1 <| by
      simpa [pow_two] using hSqLe
  simpa [dist_eq_norm] using hNormLe

/-- Helper for Chapter05 Theorem 5.4.23: a strict start-gap witness upgrades the anchored
lower-level-set localization from a closed ball to the corresponding open ball. -/
theorem HasRestrictedBroydenLocalSuperlinearAssumptions.lowerLevelSetOn_subset_ball_of_gap
    {f : Point n → ℝ} {D : Set (Point n)}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    {x0 : Point n} {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_pos : 0 < R)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hx0_gap : f x0 - f h.xStar < c * R ^ (2 : ℕ)) :
    ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f x0 → x ∈ Metric.ball h.xStar R := by
  intro x hx
  rcases hx with ⟨hxD, hxLevel⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hUpperGap : f x - f h.xStar ≤ f x0 - f h.xStar := by
    -- The anchored lower-level-set condition still compares every iterate objective with the
    -- anchored start value.
    linarith
  have hBarrier :
      c * ‖x - h.xStar‖ ^ (2 : ℕ) < c * R ^ (2 : ℕ) := by
    -- Combine the strict start-gap witness with the global lower quadratic barrier.
    exact lt_of_le_of_lt (hSubopt x hxD) (lt_of_le_of_lt hUpperGap hx0_gap)
  -- A failure of the strict radius estimate would contradict the strict squared-radius bound.
  by_contra hNotBall
  have hRLe : R ≤ ‖x - h.xStar‖ := le_of_not_gt hNotBall
  have hPowLt : ‖x - h.xStar‖ ^ (2 : ℕ) < R ^ (2 : ℕ) := by
    nlinarith [hBarrier, hc_pos]
  have hPowGe : R ^ (2 : ℕ) ≤ ‖x - h.xStar‖ ^ (2 : ℕ) := by
    nlinarith [hRLe, hR_pos, norm_nonneg (x - h.xStar)]
  exact (not_le.mpr hPowLt) hPowGe

/-- Helper for Chapter05 Theorem 5.4.23: if the anchored start already lies in the local source
ball, then the Wolfe-Powell restricted-Broyden objective trace keeps every iterate inside that
same ball. -/
theorem restrictedBroyden_iterates_mem_ball_of_localWolfe
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε) :
    ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  intro k
  -- Once the anchored start lower level set is known to stay inside the source ball, the
  -- objective monotonicity of the Wolfe-Powell run keeps every iterate in that same ball.
  exact
    hStartLevel_local <|
      restrictedBroyden_iterates_mem_lowerLevelSetOn_start f A hObjAntitone k

/-- Helper for Chapter05 Theorem 5.4.23: the Wolfe-Powell restricted-Broyden iterates stay in
some closed ball around `h.xStar`, obtained from the anchored start sublevel set and the
domain-level quadratic suboptimality bound. -/
theorem restrictedBroyden_iterates_bounded_of_wolfePowell
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef) :
    ∃ R > 0, ∀ k : ℕ, A k ∈ Metric.closedBall h.xStar R := by
  obtain ⟨c, hc, hGap⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  have hStartLevel : ∀ k : ℕ, A k ∈ lowerLevelSetOn D f (A 0) :=
    restrictedBroyden_iterates_mem_lowerLevelSetOn_start f A hObjAntitone
  let gap0 : ℝ := f (A 0) - f h.xStar
  let R : ℝ := Real.sqrt (gap0 / c) + 1
  have hgap0_nonneg : 0 ≤ gap0 := by
    have hGap0 := hGap (A 0) (A.iterates_mem 0)
    dsimp [gap0] at *
    nlinarith [hGap0, hc, norm_nonneg (A 0 - h.xStar)]
  refine ⟨R, by
    dsimp [R]
    positivity, ?_⟩
  intro k
  rw [Metric.mem_closedBall]
  have hkGap :
      c * ‖A k - h.xStar‖ ^ (2 : ℕ) ≤ gap0 := by
    have hkLower := hGap (A k) (A.iterates_mem k)
    have hkLevel : f (A k) ≤ f (A 0) := (hStartLevel k).2
    dsimp [gap0]
    linarith
  have hkSq :
      ‖A k - h.xStar‖ ^ (2 : ℕ) ≤ gap0 / c := by
    exact (le_div_iff₀ hc).2 <| by simpa [mul_comm] using hkGap
  have hRadiusSq :
      gap0 / c ≤ R ^ (2 : ℕ) := by
    have hquot_nonneg : 0 ≤ gap0 / c := div_nonneg hgap0_nonneg hc.le
    dsimp [R]
    have hsqrt_sq : Real.sqrt (gap0 / c) * Real.sqrt (gap0 / c) = gap0 / c := by
      simpa [pow_two] using Real.sq_sqrt hquot_nonneg
    have hsqrt_nonneg : 0 ≤ Real.sqrt (gap0 / c) := Real.sqrt_nonneg _
    nlinarith
  have hkDistSq : ‖A k - h.xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) :=
    le_trans hkSq hRadiusSq
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hkNormLe : ‖A k - h.xStar‖ ≤ R := by
    nlinarith [hkDistSq, hR_nonneg, norm_nonneg (A k - h.xStar)]
  simpa [dist_eq_norm] using hkNormLe

/-- Helper for Chapter05 Theorem 5.4.23: a bounded large-gradient subsequence of a
restricted-Broyden run admits a further iterate cluster together with convergent normalized
search-direction and normalized-gradient traces. -/
theorem restrictedBroyden_largeGradientSubsequence_hasAmbientClusterLimits
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {xStar : Point n}
    (hBounded : ∃ R > 0, ∀ k : ℕ, A k ∈ Metric.closedBall xStar R)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    {εg : ℝ} (hεg : 0 < εg)
    {t : ℕ → ℕ} (htMono : StrictMono t)
    (htLarge : ∀ i : ℕ, εg ≤ ‖A.g (t i)‖) :
    ∃ xBar uBar vBar : Point n, ∃ s : ℕ → ℕ,
      StrictMono s ∧
      Tendsto (fun i ↦ A (s i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (s i)‖)⁻¹ • A.d (s i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (s i)‖)⁻¹ • A.g (s i)) atTop (nhds vBar) ∧
      ∀ i : ℕ, εg ≤ ‖A.g (s i)‖ := by
  rcases hBounded with ⟨R, hR_pos, hRangeBall⟩
  obtain ⟨xBar, _hxBar, φ, hφMono, hφTendsto⟩ :
      ∃ xBar ∈ Metric.closedBall xStar R, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ A (t (φ i))) atTop (nhds xBar) := by
    have hMem : ∀ i : ℕ, A (t i) ∈ Metric.closedBall xStar R := by
      intro i
      exact hRangeBall (t i)
    -- Extract a convergent iterate subsubsequence inside the compact enclosing closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall _ _) hMem
  have hd_ne : ∀ i : ℕ, A.d (t (φ i)) ≠ 0 := by
    intro i hd_zero
    have hDescent :
        inner ℝ (gradient f (A (t (φ i)))) (A.d (t (φ i))) < 0 := by
      -- Positive definiteness makes each realized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (t (φ i))).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (t (φ i)))
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hd_zero] using hDescent
  obtain ⟨uBar, _huBar, ψ, hψMono, hψTendsto⟩ :
      ∃ uBar ∈ Metric.closedBall (0 : Point n) 1, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto
          (fun i ↦ (‖A.d (t (φ (ψ i)))‖)⁻¹ • A.d (t (φ (ψ i))))
          atTop
          (nhds uBar) := by
    have hUnitBall :
        ∀ i : ℕ,
          (‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i)) ∈ Metric.closedBall (0 : Point n) 1 := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd_norm_pos : 0 < ‖A.d (t (φ i))‖ := norm_pos_iff.mpr (hd_ne i)
      have hnorm :
          ‖(‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i))‖ = 1 := by
        calc
          ‖(‖A.d (t (φ i))‖)⁻¹ • A.d (t (φ i))‖
              = ‖(‖A.d (t (φ i))‖)⁻¹‖ * ‖A.d (t (φ i))‖ := norm_smul _ _
          _ = 1 := by
                rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_norm_pos)]
                rw [inv_mul_cancel₀ hd_norm_pos.ne']
      simpa [hnorm]
    -- Normalize the search directions onto the compact unit closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall (0 : Point n) 1) hUnitBall
  have hg_ne : ∀ i : ℕ, A.g (t (φ (ψ i))) ≠ 0 := by
    intro i
    exact norm_pos_iff.mp (lt_of_lt_of_le hεg (htLarge (φ (ψ i))))
  obtain ⟨vBar, _hvBar, χ, hχMono, hχTendsto⟩ :
      ∃ vBar ∈ Metric.closedBall (0 : Point n) 1, ∃ χ : ℕ → ℕ, StrictMono χ ∧
        Tendsto
          (fun i ↦ (‖A.g (t (φ (ψ (χ i))))‖)⁻¹ • A.g (t (φ (ψ (χ i)))))
          atTop
          (nhds vBar) := by
    have hUnitBall :
        ∀ i : ℕ,
          (‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i))) ∈ Metric.closedBall (0 : Point n) 1 := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      have hg_norm_pos : 0 < ‖A.g (t (φ (ψ i)))‖ := norm_pos_iff.mpr (hg_ne i)
      have hnorm :
          ‖(‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i)))‖ = 1 := by
        calc
          ‖(‖A.g (t (φ (ψ i)))‖)⁻¹ • A.g (t (φ (ψ i)))‖
              = ‖(‖A.g (t (φ (ψ i)))‖)⁻¹‖ * ‖A.g (t (φ (ψ i)))‖ := norm_smul _ _
          _ = 1 := by
                rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_norm_pos)]
                rw [inv_mul_cancel₀ hg_norm_pos.ne']
      simpa [hnorm]
    -- Normalize the gradient subsequence onto the same compact unit closed ball.
    exact IsCompact.tendsto_subseq (isCompact_closedBall (0 : Point n) 1) hUnitBall
  refine ⟨xBar, uBar, vBar, fun i ↦ t (φ (ψ (χ i))), htMono.comp (hφMono.comp (hψMono.comp hχMono)),
    ?_, ?_, ?_, ?_⟩
  · -- Reindex the iterate cluster along the final monotone extraction.
    exact hφTendsto.comp (hψMono.comp hχMono).tendsto_atTop
  · -- The normalized-direction limit survives the last extraction unchanged.
    exact hψTendsto.comp hχMono.tendsto_atTop
  · -- The normalized-gradient limit is exactly the final compactness extraction.
    simpa using hχTendsto
  · intro i
    -- Every final index still inherits the original uniform gradient lower bound.
    exact htLarge (φ (ψ (χ i)))

/-- Helper for Chapter05 Theorem 5.4.23: once a restricted-Broyden iterate subsequence converges
to a domain-valued cluster point, the recorded gradients converge to the ambient gradient at that
cluster point. -/
theorem restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) := by
  have hGradTendsto :
      Tendsto (fun i ↦ gradient f (A (s i))) atTop (nhds (gradient f xBar)) := by
    -- Continuity of `gradient f` at the domain-owned cluster transports the iterate limit.
    exact (h.hessian_hasFDerivAt xBar xBar.property).continuousAt.tendsto.comp hsTendsto
  have hGradEq :
      (fun i ↦ A.g (s i)) = fun i ↦ gradient f (A (s i)) := by
    funext i
    -- Rewrite each stored gradient through the ambient `HasGradientAt` witness.
    symm
    simpa using (A.hasGradientAt (s i)).gradient
  rw [hGradEq]
  exact hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: every ambient cluster point of a Wolfe-Powell
restricted-Broyden subsequence already lies in the closure of the anchored lower level set at
`A 0`. -/
theorem restrictedBroyden_clusterInClosureStartLowerLevel_of_wolfePowell
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    xBar ∈ closure (lowerLevelSetOn D f (A 0)) := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  have hClosed : IsClosed (closure (lowerLevelSetOn D f (A 0))) :=
    isClosed_closure
  -- Every subsequence term stays in the anchored lower level set, so the ambient limit stays in
  -- its closure.
  refine hClosed.mem_of_tendsto hsTendsto ?_
  exact Filter.Eventually.of_forall fun i ↦
    subset_closure <|
      restrictedBroyden_iterates_mem_lowerLevelSetOn_start f A hObjAntitone (s i)

/-- Helper for Chapter05 Theorem 5.4.23: the exact objective gap at a local start inside the
source ball traps the whole anchored lower level set in a strictly smaller closed ball around
`h.xStar`. -/
theorem restrictedBroyden_startLowerLevelSet_subset_closedBall_of_localWolfe
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hR_lt : R < h.ε)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hStartGap : f (A 0) - f h.xStar < c * R ^ (2 : ℕ)) :
    ∃ R, 0 ≤ R ∧ R < h.ε ∧
      lowerLevelSetOn D f (A 0) ⊆ Metric.closedBall h.xStar R := by
  -- Route correction: the closed-ball localization needs a genuine start-gap witness, not mere
  -- membership of `A 0` in the open source ball.
  refine ⟨R, hR_nonneg, hR_lt, ?_⟩
  intro x hx
  exact h.lowerLevelSetOn_subset_closedBall_of_gap hc_pos hR_nonneg hSubopt hStartGap hx

/-- Helper for Chapter05 Theorem 5.4.23: once the start iterate lies in the local source ball,
the entire anchored lower level set already lies in that same ball. -/
theorem restrictedBroyden_startLowerLevelSet_subset_ball_of_localWolfe
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_pos : 0 < R)
    (hR_lt : R < h.ε)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hStartGap : f (A 0) - f h.xStar < c * R ^ (2 : ℕ)) :
    lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε := by
  have hStartLocal :
      ∀ ⦃x : Point n⦄, x ∈ lowerLevelSetOn D f (A 0) → x ∈ Metric.ball h.xStar R :=
    h.lowerLevelSetOn_subset_ball_of_gap hc_pos hR_pos hSubopt hStartGap
  intro x hx
  have hxR : x ∈ Metric.ball h.xStar R := hStartLocal hx
  have hxLt : dist x h.xStar < R := by
    simpa [Metric.mem_ball] using hxR
  -- The explicit radius-`R` gap localization upgrades immediately to the ambient source ball.
  exact lt_trans hxLt hR_lt

/-- Helper for Chapter05 Theorem 5.4.23: every ambient cluster point of a Wolfe-Powell
restricted-Broyden subsequence already lies in the local source ball once the start iterate does.
-/
theorem restrictedBroyden_ambientCluster_memBall_of_localWolfePowell
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hR_lt : R < h.ε)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hStartGap : f (A 0) - f h.xStar < c * R ^ (2 : ℕ))
    {xBar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    xBar ∈ Metric.ball h.xStar h.ε := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  have hClosed : IsClosed (Metric.closedBall h.xStar R) :=
    Metric.isClosed_closedBall
  have hEventuallyClosedBall :
      ∀ᶠ i in atTop, A (s i) ∈ Metric.closedBall h.xStar R := by
    filter_upwards [] with i
    -- Route correction: the ambient-cluster bridge now uses the genuine start-gap witness
    -- directly, instead of the false start-membership shortcut.
    exact
      h.lowerLevelSetOn_subset_closedBall_of_gap hc_pos hR_nonneg hSubopt hStartGap <|
        restrictedBroyden_iterates_mem_lowerLevelSetOn_start f A hObjAntitone (s i)
  have hxBarClosed : xBar ∈ Metric.closedBall h.xStar R :=
    hClosed.mem_of_tendsto hsTendsto hEventuallyClosedBall
  have hxBarLe : dist xBar h.xStar ≤ R := by
    simpa [Metric.mem_closedBall] using hxBarClosed
  exact lt_of_le_of_lt hxBarLe hR_lt

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient cluster point is already known to lie in
`D`, Wolfe-Powell monotonicity transports the anchored lower-level inequality `f xBar ≤ f (A 0)`
to that cluster point. -/
theorem restrictedBroyden_clusterInStartLowerLevel_of_wolfePowell
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarD : xBar ∈ D)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    xBar ∈ lowerLevelSetOn D f (A 0) := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  rw [mem_lowerLevelSetOn]
  refine ⟨hxBarD, ?_⟩
  have hsTendstoWithin :
      Tendsto (fun i ↦ A (s i)) atTop (nhdsWithin xBar D) := by
    -- The subsequence already lives in `D`, so the ambient limit also converges within `D`.
    refine tendsto_nhdsWithin_iff.mpr ⟨hsTendsto, ?_⟩
    exact Eventually.of_forall fun i ↦ A.iterates_mem (s i)
  have hValueTendsto :
      Tendsto (fun i ↦ f (A (s i))) atTop (nhds (f xBar)) := by
    -- Transport the iterate limit through continuity of `f` at the domain-owned cluster point.
    exact (h.contDiffOn.continuousOn xBar hxBarD).tendsto.comp hsTendstoWithin
  -- Pass the anchored objective upper bound to the ambient cluster point by taking limits.
  exact
    le_of_tendsto_of_tendsto'
      hValueTendsto
      tendsto_const_nhds
      (fun i ↦
        (restrictedBroyden_iterates_mem_lowerLevelSetOn_start
          f A hObjAntitone (s i)).2)

/-- Helper for Chapter05 Theorem 5.4.23: a valid ambient-cluster-to-ball bridge comes from a
strict start-gap witness, not merely from pointwise start membership in the open ball. -/
theorem restrictedBroyden_clusterInBall_of_startGap_of_localWolfePowell
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {c R : ℝ}
    (hc_pos : 0 < c)
    (hR_nonneg : 0 ≤ R)
    (hR_lt : R < h.ε)
    (hSubopt : ∀ x ∈ D, c * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ f x - f h.xStar)
    (hStartGap : f (A 0) - f h.xStar < c * R ^ (2 : ℕ))
    {xBar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    xBar ∈ Metric.ball h.xStar h.ε := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  have hClosed : IsClosed (Metric.closedBall h.xStar R) :=
    Metric.isClosed_closedBall
  have hEventuallyClosedBall :
      ∀ᶠ i in atTop, A (s i) ∈ Metric.closedBall h.xStar R := by
    filter_upwards [] with i
    -- Every subsequence term lies in the anchored lower level set, so the gap-localization
    -- lemma puts it inside the same closed ball.
    exact
      h.lowerLevelSetOn_subset_closedBall_of_gap hc_pos hR_nonneg hSubopt hStartGap <|
        restrictedBroyden_iterates_mem_lowerLevelSetOn_start f A hObjAntitone (s i)
  have hxBarClosed : xBar ∈ Metric.closedBall h.xStar R :=
    hClosed.mem_of_tendsto hsTendsto hEventuallyClosedBall
  have hxBarLe : dist xBar h.xStar ≤ R := by
    simpa [Metric.mem_closedBall] using hxBarClosed
  -- Upgrade the closed-ball radius bound to the requested open-ball membership using `R < ε`.
  exact lt_of_le_of_lt hxBarLe hR_lt

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient iterate cluster is already known to lie
in the anchored lower level set at `A 0`, the same subsequence can be repackaged on the owned
lower-level-set carrier without changing any of the convergence data. -/
theorem restrictedBroyden_startLowerLevelCluster_of_ambientCluster
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBar : xBar ∈ lowerLevelSetOn D f (A 0))
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar)) :
    ∃ xBarOwned : lowerLevelSetOn D f (A 0),
      Tendsto (fun i ↦ A (s i)) atTop (nhds (xBarOwned : Point n)) := by
  let xBarOwned : lowerLevelSetOn D f (A 0) := ⟨xBar, hxBar⟩
  -- Repackage the ambient cluster as a point of the anchored owner and keep the same limit.
  refine ⟨xBarOwned, ?_⟩
  simpa [xBarOwned] using hsTendsto

/-- Helper for Chapter05 Theorem 5.4.23: the anchored lower-level-set owner is only a subtype
bridge over `D`, so the existing gradient-continuity transport theorem applies without changing
the limiting gradient. -/
theorem restrictedBroyden_gradientSubsequence_tendstoGradientAtLevelCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : lowerLevelSetOn D f (A 0)} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) := by
  let xBarD : D := ⟨xBar, xBar.property.1⟩
  -- View the anchored cluster as a point of `D`, apply the domain-valued transport theorem,
  -- then simplify the coercions back to the anchored owner.
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBarD)) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster f D h A hsTendsto
  simpa using hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: if an anchored-lower-level-set cluster point carries a
strictly positive lower bound along a gradient subsequence, then the limiting gradient cannot
vanish. -/
theorem restrictedBroyden_clusterGradient_ne_zero_of_levelGradientLowerBound
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : lowerLevelSetOn D f (A 0)} {s : ℕ → ℕ} {εg : ℝ}
    (hεg : 0 < εg)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    gradient f xBar ≠ 0 := by
  intro hGradZero
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendstoGradientAtLevelCluster
      f D h A hsTendsto
  have hNormZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    -- Once the anchored cluster gradient vanishes, norm continuity gives the scalar contradiction.
    simpa [hGradZero] using hGradTendsto.norm
  have hEventuallySmall :
      ∀ᶠ i in atTop, ‖A.g (s i)‖ < εg :=
    hNormZero.eventually (Iio_mem_nhds hεg)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  exact (not_lt_of_ge (hsLarge N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: once both the current and shifted subsequences converge
to the same anchored lower-level-set cluster point, the corresponding same-index gradient
differences converge to `0`. -/
theorem RestrictedBroydenMethod.gradientDiff_tendsto_zero_of_levelCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : lowerLevelSetOn D f (A 0)} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsShiftTendsto : Tendsto (fun i ↦ A (s i + 1)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendstoGradientAtLevelCluster
      f D h A hsTendsto
  have hShiftGradTendsto :
      Tendsto (fun i ↦ A.g (s i + 1)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendstoGradientAtLevelCluster
      f D h A hsShiftTendsto
  -- Equal current and shifted gradient limits force their same-index difference to vanish.
  simpa using hShiftGradTendsto.sub hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: once an anchored lower-level-set cluster is stationary,
the domain-level distance estimate forces that cluster to be exactly `h.xStar`. -/
theorem restrictedBroyden_tendstoXStar_of_startLowerLevelStationaryCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : lowerLevelSetOn D f (A 0)} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hStat : gradient f xBar = 0) :
    Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar) := by
  have hDistLe :
      ‖(xBar : Point n) - h.xStar‖ ≤ (1 / h.m) * ‖gradient f xBar‖ :=
    restrictedBroyden_distance_le_invMulGradient_onDomain
      f D h xBar xBar.property.1
  have hEq : (xBar : Point n) = h.xStar := by
    have hDistZero : ‖(xBar : Point n) - h.xStar‖ = 0 := by
      have hDistLeZero : ‖(xBar : Point n) - h.xStar‖ ≤ 0 := by
        simpa [hStat] using hDistLe
      exact le_antisymm hDistLeZero (norm_nonneg _)
    exact sub_eq_zero.mp <| by simpa [norm_eq_zero] using hDistZero
  -- After collapsing the anchored stationary cluster to `h.xStar`, the subsequence limit is the
  -- required localized limit.
  simpa [hEq] using hsTendsto

/-- Helper for Chapter05 Theorem 5.4.23: if both the current and one-step-shifted subsequences
converge to the same domain point, then the corresponding same-index gradient differences
converge to `0`. -/
theorem RestrictedBroydenMethod.ambientGradientDiff_tendsto_zero_atCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsShiftTendsto : Tendsto (fun i ↦ A (s i + 1)) atTop (nhds (xBar : Point n))) :
    Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster f D h A hsTendsto
  have hShiftGradTendsto :
      Tendsto (fun i ↦ A.g (s i + 1)) atTop (nhds (gradient f xBar)) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster f D h A hsShiftTendsto
  -- Equal current and shifted gradient limits force the same-index difference to vanish.
  simpa using hShiftGradTendsto.sub hGradTendsto

/-- Helper for Chapter05 Theorem 5.4.23: once the Wolfe-Powell restricted-Broyden objective trace
is bounded below, its successive drops tend to `0`. -/
theorem restrictedBroyden_objectiveDrop_tendstoZero_of_wolfePowell_of_lowerBound
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {c : ℝ}
    (hLower : ∀ k : ℕ, c ≤ f (A k)) :
    Tendsto (fun k ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) := by
  have hObjAntitone : Antitone (fun k ↦ f (A k)) :=
    restrictedBroyden_objective_antitone_of_wolfePowell f A hB0_posDef
  rcases tendsto_atTop_of_antitone hObjAntitone with hObjAtBot | ⟨l, hl⟩
  · exfalso
    have hEventuallyBelow : ∀ᶠ k in atTop, f (A k) < c :=
      hObjAtBot.eventually (Iio_mem_atBot c)
    rcases Filter.eventually_atTop.1 hEventuallyBelow with ⟨N, hN⟩
    -- The assumed lower bound rules out the `-∞` branch for the antitone objective trace.
    exact (not_lt.mpr (hLower N) (hN N le_rfl)).elim
  · have hlShift : Tendsto (fun k ↦ f (A (k + 1))) atTop (nhds l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtract the shifted limit from the original limit to isolate the one-step drop.
    simpa using hl.sub hlShift

/-- Helper for Chapter05 Theorem 5.4.23: reindexing the Wolfe-Powell objective-drop sequence
along a strictly increasing subsequence preserves the limit `0`. -/
theorem restrictedBroyden_objectiveDrop_tendstoZero_subseq
    (f : Point n → ℝ) {D : Set (Point n)}
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {c : ℝ}
    (hLower : ∀ k : ℕ, c ≤ f (A k))
    {s : ℕ → ℕ}
    (hsMono : StrictMono s) :
    Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0) := by
  have hDropZero :
      Tendsto (fun k ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) :=
    restrictedBroyden_objectiveDrop_tendstoZero_of_wolfePowell_of_lowerBound
      f A hB0_posDef hLower
  -- Reindex the one-step objective-drop limit once so later subsequence arguments can reuse it
  -- without reopening filter algebra.
  convert hDropZero.comp hsMono.tendsto_atTop using 1
  funext i
  simp

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, a uniform positive lower bound on
the search-direction cosine turns the Chapter 2 Wolfe decrease lemma into a same-index lower
bound for the actual restricted-Broyden objective drop. -/
theorem restrictedBroyden_objectiveDropLowerBound_onBall_of_gradientCosLower
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f) (k : ℕ)
    (hBk_posDef : (A.B k).PosDef)
    (hxk : A k ∈ Metric.ball h.xStar h.ε)
    (hxk1 : A (k + 1) ∈ Metric.ball h.xStar h.ε)
    {cCos : ℝ}
    (hcCos : 0 < cCos)
    (hCos : cCos ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) :
    ∃ M > 0,
      ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) * cCos ^ (2 : ℕ) ≤
        f (A k) - f (A (k + 1)) := by
  rcases A.stepSpec k with ⟨_, hα, hStep, _, _, _, _, hParams, hArmijo, hCurv⟩
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradient_lipschitzOn_ball f D h
  let M : ℝ := max (L : ℝ) 1
  have hM : 0 < M := by
    -- Enlarge the Lipschitz constant by `1` so the Chapter 2 decrease owner sees a positive
    -- scalar.
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [M] using le_max_right (L : ℝ) 1)
  have hHasGradient :
      ∀ y ∈ Metric.ball h.xStar h.ε, HasGradientAt f (gradient f y) y := by
    intro y hy
    have hC1 : ContDiffOn ℝ 1 f (Metric.ball h.xStar h.ε) :=
      (h.contDiffOn.mono h.ball_subset_domain).of_le (by norm_num)
    have hC1y : ContDiffAt ℝ 1 f y := hC1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    -- The local `C²` package gives the genuine gradient witness on the whole source ball.
    exact hC1y.differentiableAt_one.hasGradientAt
  have hLipM :
      LipschitzOnWith ⟨M, hM.le⟩ (gradient f) (Metric.ball h.xStar h.ε) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hxy : ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
    change ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖
    exact le_trans hxy <|
      mul_le_mul_of_nonneg_right (by simpa [M] using le_max_left (L : ℝ) 1) (norm_nonneg _)
  have hDescent : inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    -- Positive definiteness makes the stored search direction a genuine descent direction.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt k).gradient] using
      A.direction_isDescentDirectionAt hBk_posDef
  have hWolfe :
      WolfePowellCondition
        (LineSearch.profile f (A k) (A.d k))
        (fun α ↦ inner ℝ (gradient f (A k + α • A.d k)) (A.d k))
        A.rho A.sigma (A.α k) := by
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨hParams, hα, ?_, ?_⟩
    · -- Rewrite the stored Armijo clause on the Chapter 2 line-search profile.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, zero_smul, hStep,
        dotProduct_eq_inner_local, real_inner_comm, (A.hasGradientAt k).gradient] using hArmijo
    · -- Rewrite the stored curvature clause at the accepted trial point `A (k + 1)`.
      have hGradStep :
          HasGradientAt f (A.g (k + 1)) (A.x k + A.α k • A.d k) := by
        simpa [hStep] using A.hasGradientAt (k + 1)
      have hGradStepEq :
          gradient f (A.x k + A.α k • A.d k) = A.g (k + 1) := by
        simpa using hGradStep.gradient
      calc
        A.sigma * inner ℝ (gradient f (A.x k + (0 : ℝ) • A.d k)) (A.d k)
            = A.sigma * inner ℝ (A.g k) (A.d k) := by
                simp [zero_smul, (A.hasGradientAt k).gradient]
        _ ≤ inner ℝ (A.g (k + 1)) (A.d k) := by
              simpa [dotProduct_eq_inner_local, real_inner_comm] using hCurv
        _ = inner ℝ (gradient f (A.x k + A.α k • A.d k)) (A.d k) := by
              rw [hGradStepEq]
  have hDropCore :
      ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) ≤
        f (A k) - f (A (k + 1)) := by
    -- Specialize the Chapter 2 Wolfe decrease theorem to the actual source ball.
    simpa [hStep, (A.hasGradientAt k).gradient] using
      wolfePowellDecrease_ge_gradientNormSq_mul_cosSq
        (Metric.ball h.xStar h.ε) f
        (A k) (A.d k) (A.α k) A.rho A.sigma M
        hxk
        (by simpa [hStep] using hxk1)
        hM
        hHasGradient
        hLipM
        hDescent
        hWolfe
  have hCoeffNonneg : 0 ≤ ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) := by
    have hRhoPos : 0 < A.rho := (wolfePowellParameters_iff.mp hParams).1
    have hSigmaLtOne : A.sigma < 1 := (wolfePowellParameters_iff.mp hParams).2.2
    have hOneSigmaPos : 0 < 1 - A.sigma := by linarith
    positivity
  have hCosSq :
      cCos ^ (2 : ℕ) ≤
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- The uniform cosine lower bound strengthens to the same bound after squaring.
    nlinarith [hcCos, hCos]
  refine ⟨M, hM, ?_⟩
  have hLowered :
      ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) * cCos ^ (2 : ℕ) ≤
        ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    nlinarith
  exact le_trans hLowered hDropCore

/-- Helper for Chapter05 Theorem 5.4.23: on the source ball, uniform positive lower bounds on
the current gradient norm and the search-direction cosine force a fixed positive lower bound on
every corresponding restricted-Broyden objective drop. -/
theorem restrictedBroyden_objectiveDropLowerBoundConstant_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos) :
    ∃ C > 0,
      ∀ {k : ℕ},
        (A.B k).PosDef →
        A k ∈ Metric.ball h.xStar h.ε →
        A (k + 1) ∈ Metric.ball h.xStar h.ε →
        εg ≤ ‖A.g k‖ →
        cCos ≤ Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k)) →
        C ≤ f (A k) - f (A (k + 1)) := by
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradient_lipschitzOn_ball f D h
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := by
    -- Enlarge the source-ball Lipschitz constant by `1` so the denominator stays positive.
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [M] using le_max_right (L : ℝ) 1)
  have hParams : WolfePowellParameters A.rho A.sigma := inferInstance
  have hRhoPos : 0 < A.rho := (wolfePowellParameters_iff.mp hParams).1
  have hSigmaLtOne : A.sigma < 1 := (wolfePowellParameters_iff.mp hParams).2.2
  let C : ℝ := ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) * cCos ^ (2 : ℕ)
  have hCoeff_nonneg : 0 ≤ (A.rho * (1 - A.sigma)) / M := by
    have hOneSigmaPos : 0 < 1 - A.sigma := by linarith
    positivity
  have hC_pos : 0 < C := by
    -- Every factor in the explicit drop constant is positive.
    dsimp [C]
    have hOneSigmaPos : 0 < 1 - A.sigma := by linarith
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro k hBk_pos hxk hxk1 hGrad hCos
  rcases A.stepSpec k with ⟨_, hα, hStep, _, _, _, _, hParamsStep, hArmijo, hCurv⟩
  have hHasGradient :
      ∀ y ∈ Metric.ball h.xStar h.ε, HasGradientAt f (gradient f y) y := by
    intro y hy
    have hC1 : ContDiffOn ℝ 1 f (Metric.ball h.xStar h.ε) :=
      (h.contDiffOn.mono h.ball_subset_domain).of_le (by norm_num)
    have hC1y : ContDiffAt ℝ 1 f y := hC1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
    -- The local `C²` package gives the genuine gradient witness on the whole source ball.
    exact hC1y.differentiableAt_one.hasGradientAt
  have hLipM :
      LipschitzOnWith ⟨M, hM_pos.le⟩ (gradient f) (Metric.ball h.xStar h.ε) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hxy : ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy
    change ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖
    exact le_trans hxy <|
      mul_le_mul_of_nonneg_right
        (by simpa [M] using le_max_left (L : ℝ) 1)
        (norm_nonneg _)
  have hDescent : inner ℝ (gradient f (A k)) (A.d k) < 0 := by
    -- Positive definiteness makes the stored search direction a genuine descent direction.
    simpa [isDescentDirectionAt_iff, (A.hasGradientAt k).gradient] using
      A.direction_isDescentDirectionAt hBk_pos
  have hWolfe :
      WolfePowellCondition
        (LineSearch.profile f (A k) (A.d k))
        (fun α ↦ inner ℝ (gradient f (A k + α • A.d k)) (A.d k))
        A.rho A.sigma (A.α k) := by
    refine (wolfePowellCondition_iff).2 ?_
    refine ⟨hParamsStep, hα, ?_, ?_⟩
    · -- Rewrite the stored Armijo clause on the Chapter 2 line-search profile.
      simpa [LineSearch.profile_apply, LineSearch.profile_zero, zero_smul, hStep,
        dotProduct_eq_inner_local, real_inner_comm, (A.hasGradientAt k).gradient] using hArmijo
    · -- Rewrite the stored curvature clause at the accepted trial point `A (k + 1)`.
      have hGradStep :
          HasGradientAt f (A.g (k + 1)) (A.x k + A.α k • A.d k) := by
        simpa [hStep] using A.hasGradientAt (k + 1)
      have hGradStepEq :
          gradient f (A.x k + A.α k • A.d k) = A.g (k + 1) := by
        simpa using hGradStep.gradient
      calc
        A.sigma * inner ℝ (gradient f (A.x k + (0 : ℝ) • A.d k)) (A.d k)
            = A.sigma * inner ℝ (A.g k) (A.d k) := by
                simp [zero_smul, (A.hasGradientAt k).gradient]
        _ ≤ inner ℝ (A.g (k + 1)) (A.d k) := by
              simpa [dotProduct_eq_inner_local, real_inner_comm] using hCurv
        _ = inner ℝ (gradient f (A.x k + A.α k • A.d k)) (A.d k) := by
              rw [hGradStepEq]
  have hDropCore :
      ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) ≤
        f (A k) - f (A (k + 1)) := by
    -- Specialize the Chapter 2 Wolfe decrease theorem with one fixed local Lipschitz constant.
    simpa [hStep, (A.hasGradientAt k).gradient] using
      wolfePowellDecrease_ge_gradientNormSq_mul_cosSq
        (Metric.ball h.xStar h.ε) f
        (A k) (A.d k) (A.α k) A.rho A.sigma M
        hxk
        (by simpa [A.update k] using hxk1)
        hM_pos
        hHasGradient
        hLipM
        hDescent
        hWolfe
  have hGradSq : εg ^ (2 : ℕ) ≤ ‖A.g k‖ ^ (2 : ℕ) := by
    -- The uniform gradient lower bound strengthens after squaring.
    nlinarith
  have hCosSq :
      cCos ^ (2 : ℕ) ≤
        (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    -- The positive cosine lower bound behaves the same way after squaring.
    nlinarith [hcCos, hCos]
  have hLowered :
      C ≤
        ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
    dsimp [C]
    have hGradScaled :
        ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) ≤
          ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hGradSq hCoeff_nonneg
    have hGradCoeff_nonneg :
        0 ≤ ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) := by
      positivity
    calc
      ((A.rho * (1 - A.sigma)) / M) * εg ^ (2 : ℕ) * cCos ^ (2 : ℕ)
          ≤ (((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ)) * cCos ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_right hGradScaled (by positivity)
      _ ≤ (((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ)) *
            (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_left hCosSq hGradCoeff_nonneg
      _ = ((A.rho * (1 - A.sigma)) / M) * ‖A.g k‖ ^ (2 : ℕ) *
            (Real.cos (InnerProductGeometry.angle (A.d k) (-A.g k))) ^ (2 : ℕ) := by
              ring
  exact le_trans hLowered hDropCore

/-- Helper for Chapter05 Theorem 5.4.23: once a subsequence keeps the gradient norms uniformly
away from `0`, the source-ball objective-drop barrier forces the corresponding cosine observable
to tend to `0`. -/
theorem RestrictedBroydenMethod.directionCos_tendsto_zero_of_gradNormLowerSubseq
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg : ℝ} (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe f D h A hB0_posDef hStartLevel_local
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    exact sub_nonneg.mp <|
      restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  by_contra hCosZero
  obtain ⟨cCos, hcCos, t, htMono, htCos⟩ :=
    RestrictedBroydenMethod.exists_directionCosLowerBoundSubseq_of_gradNormLowerBound
      A hB_posDef hεg hsLarge hCosZero
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s (t i))) - f (A (s (t i) + 1))) atTop (nhds 0) := by
    -- Reindex the one-step objective-drop limit to the contradiction subsubsequence.
    simpa using
      restrictedBroyden_objectiveDrop_tendstoZero_subseq
        f A hB0_posDef hLower (hsMono.comp htMono)
  obtain ⟨C, hC_pos, hCbound⟩ :=
    restrictedBroyden_objectiveDropLowerBoundConstant_onBall
      f D h A hεg hcCos
  have hEventuallyGe :
      ∀ᶠ i in atTop, C ≤ f (A (s (t i))) - f (A (s (t i) + 1)) := by
    filter_upwards [] with i
    -- Global ball localization turns the ball-local drop estimate into a pointwise lower bound on
    -- the contradiction subsubsequence.
    exact
      hCbound
        (hB_posDef (s (t i)))
        (hBall (s (t i)))
        (hBall (s (t i) + 1))
        (hsLarge (t i))
        (htCos i)
  have hEventuallyLt :
      ∀ᶠ i in atTop, f (A (s (t i))) - f (A (s (t i) + 1)) < C :=
    hDropZeroSub.eventually (Iio_mem_nhds hC_pos)
  rcases Filter.eventually_atTop.1 hEventuallyGe with ⟨Nge, hNge⟩
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨Nlt, hNlt⟩
  let N : ℕ := max Nge Nlt
  have hGe : C ≤ f (A (s (t N))) - f (A (s (t N) + 1)) :=
    hNge N (le_max_left _ _)
  have hLt : f (A (s (t N))) - f (A (s (t N) + 1)) < C :=
    hNlt N (le_max_right _ _)
  exact (not_lt_of_ge hGe) hLt

/-- Helper for Chapter05 Theorem 5.4.23: once a strict-mono restricted-Broyden subsequence keeps
the source cosine observable uniformly away from `0`, the corresponding gradient norms must
vanish and the subsequence converges to `h.xStar`. -/
theorem restrictedBroyden_tendstoXStar_of_directionCosLowerSubsequence
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {cCos : ℝ}
    (hcCos : 0 < cCos)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar) := by
  have hGradZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    by_contra hNotGradZero
    have hNotGradient :
        ¬ Tendsto (fun i ↦ A.g (s i)) atTop (nhds (0 : Point n)) := by
      intro hGradientZero
      exact hNotGradZero <| by simpa using hGradientZero.norm
    obtain ⟨εg, hεg, hFreq⟩ :=
      frequentlyNormGe_of_not_tendsto_zero (fun i ↦ A.g (s i)) hNotGradient
    obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
    have hCosZero :
      Tendsto
          (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))))
          atTop
          (nhds 0) :=
      RestrictedBroydenMethod.directionCos_tendsto_zero_of_gradNormLowerSubseq
        f D h A hB0_posDef hStartLevel_local (hsMono.comp htMono) hεg htLarge
    have hEventuallyLt :
        ∀ᶠ i in atTop,
          Real.cos (InnerProductGeometry.angle (A.d (s (t i))) (-A.g (s (t i)))) < cCos :=
      hCosZero.eventually (Iio_mem_nhds hcCos)
    rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
    exact (not_lt_of_ge (hsCos (t N))) (hN N le_rfl)
  -- Once the subsequence gradient norms vanish, the domain-level distance estimate closes the
  -- localized convergence to `h.xStar`.
  exact restrictedBroyden_subsequence_tendstoXStar_of_gradientNorm_tendsto_zero
    f D h A hGradZero

/-- Helper for Chapter05 Theorem 5.4.23: once a restricted-Broyden subsequence already
converges to `h.xStar`, reindexed objective-drop convergence upgrades the one-step shifted
subsequence to the same limit by the global suboptimality-gap barrier on `D`. -/
theorem restrictedBroyden_shiftedSubsequence_tendsto_xStar_of_objectiveDrop_zero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    (hDropZero :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0)) :
    Tendsto (fun i ↦ A (s i + 1)) atTop (nhds h.xStar) := by
  obtain ⟨c, hc, hGap⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  have hxStarNhds : D ∈ nhds h.xStar := by
    -- The packaged source ball witnesses that `D` is a neighborhood of `h.xStar`.
    exact Filter.mem_of_superset (Metric.ball_mem_nhds h.xStar h.ε_pos) h.ball_subset_domain
  have hValueTendsto :
      Tendsto (fun i ↦ f (A (s i))) atTop (nhds (f h.xStar)) := by
    have hContAt : ContinuousAt f h.xStar := by
      -- The `C²` source regularity on a neighborhood of `h.xStar` makes `f` continuous there.
      have hC1At : ContDiffAt ℝ 1 f h.xStar := by
        exact (h.contDiffOn.contDiffAt hxStarNhds).of_le (by norm_num)
      exact hC1At.continuousAt
    exact hContAt.tendsto.comp hsTendsto
  have hShiftValueTendsto :
      Tendsto (fun i ↦ f (A (s i + 1))) atTop (nhds (f h.xStar)) := by
    -- Solve for the shifted objective values from
    -- `f (A (s i + 1)) = f (A (s i)) - (f (A (s i)) - f (A (s i + 1)))`.
    have hAux :
        Tendsto
          (fun i ↦ f (A (s i)) - (f (A (s i)) - f (A (s i + 1))))
          atTop
          (nhds (f h.xStar - 0)) :=
      hValueTendsto.sub hDropZero
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hAux
  have hGapZero :
      Tendsto (fun i ↦ f (A (s i + 1)) - f h.xStar) atTop (nhds 0) := by
    -- Recenter the shifted objective values at the distinguished minimizer value.
    simpa using
      hShiftValueTendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ f h.xStar) atTop (nhds (f h.xStar)))
  have hGapMajor :
      Tendsto (fun i ↦ (1 / c) * (f (A (s i + 1)) - f h.xStar)) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the vanishing objective-gap limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / c) atTop (nhds (1 / c))).mul hGapZero)
  have hDistBound :
      ∀ᶠ i in atTop,
        ‖A (s i + 1) - h.xStar‖ ≤
          Real.sqrt ((1 / c) * (f (A (s i + 1)) - f h.xStar)) := by
    filter_upwards [] with i
    have hGapShift :
        c * ‖A (s i + 1) - h.xStar‖ ^ (2 : ℕ) ≤
          f (A (s i + 1)) - f h.xStar :=
      hGap (A (s i + 1)) (A.iterates_mem (s i + 1))
    have hDiv :
        ‖A (s i + 1) - h.xStar‖ ^ (2 : ℕ) ≤
          (1 / c) * (f (A (s i + 1)) - f h.xStar) := by
      have hDiv' :
          ‖A (s i + 1) - h.xStar‖ ^ (2 : ℕ) ≤
            (f (A (s i + 1)) - f h.xStar) / c :=
        (le_div_iff₀ hc).2 (by simpa [mul_comm] using hGapShift)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv'
    -- Compare the distance with the square root of the vanishing quadratic majorant.
    have hSqrt :
        Real.sqrt (‖A (s i + 1) - h.xStar‖ ^ (2 : ℕ)) ≤
          Real.sqrt ((1 / c) * (f (A (s i + 1)) - f h.xStar)) :=
      Real.sqrt_le_sqrt hDiv
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hSqrt
  have hSqrtMajor :
      Tendsto
        (fun i ↦ Real.sqrt ((1 / c) * (f (A (s i + 1)) - f h.xStar)))
        atTop
        (nhds 0) := by
    -- The square-root majorant also tends to `0`.
    have hSqrtAt : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    convert hSqrtAt.tendsto.comp hGapMajor using 1
    · funext i
      simp [Function.comp]
    · simp
  have hDistZero :
      Tendsto (fun i ↦ ‖A (s i + 1) - h.xStar‖) atTop (nhds 0) := by
    -- Squeeze the shifted distance between `0` and the vanishing square-root majorant.
    exact squeeze_zero' (Eventually.of_forall fun i ↦ norm_nonneg _) hDistBound hSqrtMajor
  -- Vanishing distance to `h.xStar` is exactly convergence of the shifted subsequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hDistZero

/-- Helper for Chapter05 Theorem 5.4.23: once a subsequence converges to `h.xStar` and its
reindexed objective drops tend to `0`, both the current and one-step-shifted subsequences are
eventually inside the source ball. -/
theorem RestrictedBroydenMethod.eventually_memBallPair_of_subseqTendsto_drop_zero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    (hDropZero :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0)) :
    ∀ᶠ i in atTop,
      A (s i) ∈ Metric.ball h.xStar h.ε ∧
        A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
  have hsShiftTendsto :
      Tendsto (fun i ↦ A (s i + 1)) atTop (nhds h.xStar) :=
    restrictedBroyden_shiftedSubsequence_tendsto_xStar_of_objectiveDrop_zero
      f D h A hsTendsto hDropZero
  have hBall :
      ∀ᶠ i in atTop, A (s i) ∈ Metric.ball h.xStar h.ε := by
    -- The convergent source subsequence eventually enters the local source ball.
    exact hsTendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  have hBallShift :
      ∀ᶠ i in atTop, A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
    -- The shifted subsequence does the same after the drop-to-zero transport.
    exact hsShiftTendsto.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  -- Combine the two eventual memberships into the same-index ball pair needed by the drop lower
  -- bound.
  filter_upwards [hBall, hBallShift] with i hi hiShift
  exact ⟨hi, hiShift⟩

/-- Helper for Chapter05 Theorem 5.4.23: eventual source-ball control plus vanishing same-index
step displacements turns the corresponding same-index gradient differences to `0` by the local
Lipschitz gradient bound on that ball. -/
theorem restrictedBroyden_currentNextGradientDifference_tendstoZero_of_ballPair
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {s : ℕ → ℕ}
    (hBall :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hStepZero : Tendsto (fun i ↦ A (s i + 1) - A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradient_lipschitzOn_ball f D h
  have hMajor :
      ∀ᶠ i in atTop,
        ‖A.g (s i + 1) - A.g (s i)‖ ≤ (L : ℝ) * ‖A (s i + 1) - A (s i)‖ := by
    filter_upwards [hBall] with i hi
    rcases hi with ⟨hiCur, hiNext⟩
    have hGradCur : gradient f (A (s i)) = A.g (s i) := by
      simpa using (A.hasGradientAt (s i)).gradient
    have hGradNext : gradient f (A (s i + 1)) = A.g (s i + 1) := by
      simpa using (A.hasGradientAt (s i + 1)).gradient
    -- Apply the source-ball Lipschitz estimate at the two same-index endpoints.
    simpa [dist_eq_norm, hGradCur, hGradNext] using
      hLip.dist_le_mul (A (s i + 1)) hiNext (A (s i)) hiCur
  have hStepNormZero :
      Tendsto (fun i ↦ ‖A (s i + 1) - A (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the vanishing vector difference into a scalar majorant.
    simpa using hStepZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (L : ℝ) * ‖A (s i + 1) - A (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index step-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (L : ℝ)) atTop (nhds (L : ℝ))).mul
        hStepNormZero)
  have hGradNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Squeeze the gradient-difference norm below the vanishing Lipschitz majorant.
    exact
      squeeze_zero'
        (Eventually.of_forall fun i ↦ norm_nonneg _)
        hMajor
        hMajorZero
  -- Vanishing norm is exactly convergence of the gradient difference to the zero vector.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hGradNormZero

/-- Helper for Chapter05 Theorem 5.4.23: once a strict-mono restricted-Broyden subsequence
already converges to `h.xStar`, the Wolfe curvature inequality and local gradient continuity make
the normalized directional derivative tend to `0` along that subsequence. -/
theorem RestrictedBroydenMethod.directionalRatio_tendsto_zero_of_subseqTendsto
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar)) :
    Tendsto (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) atTop (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    exact
      sub_nonneg.mp <|
        restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0) :=
    restrictedBroyden_objectiveDrop_tendstoZero_subseq
      f A hB0_posDef hLower hsMono
  have hShiftTendsto :
      Tendsto (fun i ↦ A (s i + 1)) atTop (nhds h.xStar) :=
    restrictedBroyden_shiftedSubsequence_tendsto_xStar_of_objectiveDrop_zero
      f D h A hsTendsto hDropZeroSub
  have hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε :=
    RestrictedBroydenMethod.eventually_memBallPair_of_subseqTendsto_drop_zero
      f D h A hsTendsto hDropZeroSub
  have hStepZero :
      Tendsto (fun i ↦ A (s i + 1) - A (s i)) atTop (nhds 0) := by
    -- Subtract the current and shifted tails of the localized subsequence.
    simpa using hShiftTendsto.sub hsTendsto
  have hDiffZero :
      Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) :=
    restrictedBroyden_currentNextGradientDifference_tendstoZero_of_ballPair
      f D h A hBallPair hStepZero
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨_, _, hSigma_lt_one⟩
  have hOneSubSigmaPos : 0 < 1 - A.sigma := by
    linarith
  have hMajor :
      ∀ᶠ i in atTop,
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖ := by
    filter_upwards [] with i
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the localized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hdPos : 0 < ‖A.d (s i)‖ := by
      exact norm_pos_iff.mpr <| by
        intro hdZero
        simpa [hdZero] using hDescent
    have hCurv :
        A.sigma * inner ℝ (gradient f (A (s i))) (A.d (s i)) ≤
          inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) := by
      simpa [dotProduct_eq_inner_local, real_inner_comm,
        (A.hasGradientAt (s i)).gradient, (A.hasGradientAt (s i + 1)).gradient] using
        A.curvature (s i)
    have hDiffLower :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) := by
      have hDiffEq :
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) =
            inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) -
              inner ℝ (gradient f (A (s i))) (A.d (s i)) := by
        rw [inner_sub_left, (A.hasGradientAt (s i + 1)).gradient, (A.hasGradientAt (s i)).gradient]
      rw [hDiffEq]
      linarith
    have hDiffNorm :
        inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      real_inner_le_norm _ _
    have hBoundRaw :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      le_trans hDiffLower hDiffNorm
    have hDiv :
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ / (1 - A.sigma) := by
      have hMul :
          (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) ≤
            ‖A.g (s i + 1) - A.g (s i)‖ := by
        have hScaled :
            ((1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i))))) /
                ‖A.d (s i)‖ ≤
              ‖A.g (s i + 1) - A.g (s i)‖ := by
          exact (div_le_iff₀ hdPos).2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hBoundRaw
        simpa [neg_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
      exact (le_div_iff₀ hOneSubSigmaPos).2 <| by simpa [mul_comm] using hMul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hDiffNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the gradient-difference limit into a scalar majorant.
    simpa using hDiffZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index gradient-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (1 / (1 - A.sigma))) atTop (nhds (1 / (1 - A.sigma)))).mul
        hDiffNormZero)
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) := by
      filter_upwards [] with i
      have hDescent :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
        -- Positive definiteness keeps the localized search direction a strict descent direction.
        simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
          A.direction_isDescentDirectionAt (hB_posDef (s i))
      have hdPos : 0 < ‖A.d (s i)‖ := by
        exact norm_pos_iff.mpr <| by
          intro hdZero
          simpa [hdZero] using hDescent
      have hDivNeg :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖ < 0 :=
        div_neg_of_neg_of_pos hDescent hdPos
      linarith
    -- Squeeze the normalized directional derivative between `0` and the vanishing curvature
    -- majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  -- Negating the ratio recovers the textbook normalized directional derivative itself.
  simpa using hRatioNegZero.neg

/-- Helper for Chapter05 Theorem 5.4.23: on any `xStar`-localized large-gradient subsequence,
the restricted-Broyden cosine observable already tends to `0`. -/
theorem RestrictedBroydenMethod.directionCos_tendsto_zero_of_subseqTendsto
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    {εg : ℝ}
    (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hRatioZero :
      Tendsto (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) atTop (nhds 0) :=
    RestrictedBroydenMethod.directionalRatio_tendsto_zero_of_subseqTendsto
      f D h A hB0_posDef hsMono hsTendsto
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    simpa using hRatioZero.neg
  have hMajor :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) := by
    filter_upwards [] with i
    have hCosPos :
        0 < Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
      restrictedBroyden_directionCos_pos A hB_posDef (s i)
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine factor through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hScaled :
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      calc
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))
            ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                  exact mul_le_mul_of_nonneg_right (hsLarge i) (le_of_lt hCosPos)
        _ = -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := hCosId
    have hDiv :=
      (le_div_iff₀ hεg).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
    simpa [(A.hasGradientAt (s i)).gradient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hDiv
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the localized ratio limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / εg) atTop (nhds (1 / εg))).mul
        hRatioNegZero)
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
      filter_upwards [] with i
      exact (restrictedBroyden_directionCos_pos A hB_posDef (s i)).le
    -- Squeeze the cosine observable between `0` and the vanishing ratio majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  simpa using hCosZero

/-- Helper for Chapter05 Theorem 5.4.23: a large-gradient Wolfe-Powell subsequence cannot
already converge to `h.xStar`, because gradient continuity there would force the same recorded
gradient norms to vanish. -/
theorem restrictedBroyden_false_of_largeGradientSubsequence_tendstoXStar
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    False := by
  let xStarD : D := ⟨h.xStar, h.xStar_mem⟩
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary for the ambient gradient field.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xStarD)) :=
    -- Transport the subsequence through gradient continuity at the domain-owned minimizer.
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster
      f D h A hsTendsto
  have hNormZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    -- Route correction: once the subsequence limit is `h.xStar`, the contradiction target is
    -- the scalar gradient norm, not an additional cosine observable.
    simpa [xStarD, hGradStarZero] using hGradTendsto.norm
  have hEventuallySmall :
      ∀ᶠ i in atTop, ‖A.g (s i)‖ < εg :=
    hNormZero.eventually (Iio_mem_nhds hεg)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  exact (not_lt_of_ge (hsLarge N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: if a strict-mono restricted-Broyden subsequence already
converges to `h.xStar`, then uniform positive lower bounds on both the current gradient norm and
the search-direction cosine contradict the vanishing Wolfe-Powell objective drops. -/
theorem restrictedBroydenFalse_of_tendstoXStar_and_gradientCosLowerSubsequence
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds h.xStar))
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    False := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    exact
      sub_nonneg.mp <|
        restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0) :=
    restrictedBroyden_objectiveDrop_tendstoZero_subseq
      f A hB0_posDef hLower hsMono
  have hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε :=
    RestrictedBroydenMethod.eventually_memBallPair_of_subseqTendsto_drop_zero
      f D h A hsTendsto hDropZeroSub
  obtain ⟨C, hC_pos, hCbound⟩ :=
    restrictedBroyden_objectiveDropLowerBoundConstant_onBall
      f D h A hεg hcCos
  have hEventuallyGe :
      ∀ᶠ i in atTop, C ≤ f (A (s i)) - f (A (s i + 1)) := by
    filter_upwards [hBallPair] with i hi
    exact hCbound (hB_posDef (s i)) hi.1 hi.2 (hsLarge i) (hsCos i)
  have hEventuallyLt :
      ∀ᶠ i in atTop, f (A (s i)) - f (A (s i + 1)) < C :=
    hDropZeroSub.eventually (Iio_mem_nhds hC_pos)
  rcases Filter.eventually_atTop.1 hEventuallyGe with ⟨Nge, hNge⟩
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨Nlt, hNlt⟩
  let N : ℕ := max Nge Nlt
  have hGe : C ≤ f (A (s N)) - f (A (s N + 1)) :=
    hNge N (le_max_left _ _)
  have hLt : f (A (s N)) - f (A (s N + 1)) < C :=
    hNlt N (le_max_right _ _)
  exact (not_lt_of_ge hGe) hLt

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates are eventually
inside the source ball and the gradient norms tend to `0`, the local strong-monotonicity
comparison already proved on that ball forces `A ⟶ h.xStar`. -/
theorem RestrictedBroydenMethod.tendsto_xStar_of_eventuallyMemBall_of_gradientNorm_zero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hBall : ∀ᶠ k in atTop, A k ∈ Metric.ball h.xStar h.ε)
    (hGradZero : Tendsto (fun k ↦ ‖A.g k‖) atTop (nhds 0)) :
    Tendsto A atTop (nhds h.xStar) := by
  rcases restrictedBroydenDistance_le_mulGradient_onBall f D h with ⟨c, hc, hdist⟩
  have hdistBound :
      ∀ᶠ k in atTop, ‖A k - h.xStar‖ ≤ (1 / c) * ‖A.g k‖ := by
    filter_upwards [hBall] with k hk
    -- Inside the source ball, the distance-to-root estimate rewrites directly to the stored
    -- gradient sequence.
    have hgk : A.g k = gradient f (A k) := by
      simpa using (A.hasGradientAt k).gradient.symm
    simpa [hgk] using hdist (A k) hk
  have hmajor :
      Tendsto (fun k ↦ (1 / c) * ‖A.g k‖) atTop (nhds 0) := by
    -- The majorant tends to zero because it is a fixed scalar multiple of `‖A.g k‖`.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / c) atTop (nhds (1 / c))).mul hGradZero)
  have hdistZero :
      Tendsto (fun k ↦ ‖A k - h.xStar‖) atTop (nhds 0) := by
    -- Squeeze the iterate distance between `0` and the vanishing gradient majorant.
    exact squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hdistBound hmajor
  -- Vanishing distance to `h.xStar` is exactly convergence of the iterate sequence.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hdistZero

/-- Helper for Chapter05 Theorem 5.4.23: on the local source ball, the objective gap above the
distinguished minimizer is controlled by the current gradient norm squared. -/
theorem restrictedBroyden_suboptimality_le_invMulGradientSq_onBall
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ Metric.ball h.xStar h.ε,
      f x - f h.xStar ≤ (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
  let U : Set (Point n) := Metric.ball h.xStar h.ε
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_ball h.xStar h.ε
  have hStrong : StrongConvexOn U h.m f :=
    restrictedBroyden_strongConvexOn_ball f D h
  have hDiff : DifferentiableOn ℝ f U :=
    (h.contDiffOn.mono h.ball_subset_domain).differentiableOn (by norm_num)
  obtain ⟨c, hc, hSupport⟩ :=
    (exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
      hU_open hU_convex hDiff).1 ⟨h.m, h.m_pos, hStrong⟩
  intro x hx
  have hSupportAt :
      f x + inner ℝ (gradient f x) (h.xStar - x) + (c / 2) * ‖h.xStar - x‖ ^ (2 : ℕ) ≤
        f h.xStar := by
    -- Specialize the strong-convexity support inequality at the current ball point.
    simpa [U, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hSupport x hx h.xStar (by simpa [U, Metric.mem_ball] using h.ε_pos)
  have hGapInner :
      f x - f h.xStar ≤ inner ℝ (gradient f x) (x - h.xStar) := by
    have hQuadNonneg : 0 ≤ (c / 2) * ‖h.xStar - x‖ ^ (2 : ℕ) := by
      positivity
    have hGapInner' :
        f x - f h.xStar ≤ -inner ℝ (gradient f x) (h.xStar - x) := by
      linarith [hSupportAt, hQuadNonneg]
    simpa [sub_eq_add_neg, inner_add_right, inner_neg_right] using hGapInner'
  have hInnerBound :
      inner ℝ (gradient f x) (x - h.xStar) ≤
        (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
    have hDist :
        ‖x - h.xStar‖ ≤ (1 / h.m) * ‖gradient f x‖ :=
      restrictedBroyden_distance_le_invMulGradient_onDomain f D h x (h.ball_subset_domain hx)
    calc
      inner ℝ (gradient f x) (x - h.xStar)
          ≤ ‖gradient f x‖ * ‖x - h.xStar‖ := real_inner_le_norm _ _
      _ ≤ ‖gradient f x‖ * ((1 / h.m) * ‖gradient f x‖) := by
            exact mul_le_mul_of_nonneg_left hDist (norm_nonneg _)
      _ = (1 / h.m) * ‖gradient f x‖ ^ (2 : ℕ) := by
            ring
  exact hGapInner.trans hInnerBound

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates converge to
`h.xStar`, both the current and next iterates are eventually inside the local source ball. -/
theorem restrictedBroyden_eventually_mem_ball_pair_of_tendsto
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar)) :
    ∀ᶠ k in atTop,
      A k ∈ Metric.ball h.xStar h.ε ∧ A (k + 1) ∈ Metric.ball h.xStar h.ε := by
  have hBall :
      ∀ᶠ k in atTop, A k ∈ Metric.ball h.xStar h.ε := by
    -- Convergence puts the current iterate in the local source ball eventually.
    exact hA.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
  have hBallShift :
      ∀ᶠ k in atTop, A (k + 1) ∈ Metric.ball h.xStar h.ε := by
    -- The same is true for the one-step shift of the iterate sequence.
    exact (hA.comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (Metric.ball_mem_nhds h.xStar h.ε_pos)
  filter_upwards [hBall, hBallShift] with k hk hk1
  exact ⟨hk, hk1⟩

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden run is eventually
linearly convergent, the quadratic Taylor term `‖sₖ‖²` is little-`o` of the ambient gradient
norm. -/
theorem restrictedBroyden_stepSq_isLittleO_gradient_of_eventualContraction
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hLinear : HasEventuallyLinearConvergenceTo A h.xStar) :
    ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
      fun k ↦ ‖gradient f (A k)‖) := by
  rcases hLinear.eventualContraction with ⟨q, hq, hContract⟩
  rcases restrictedBroydenDistance_le_mulGradient_onBall f D h with ⟨c, hc, hdist⟩
  have hStepZero :
      Tendsto (RestrictedBroydenMethod.step A) atTop (nhds 0) :=
    restricted_broyden_step_tendsto_zero_of_tendsto hLinear.tendsto
  have hStepSqLittleO_step :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖RestrictedBroydenMethod.step A k‖) := by
    -- Once the realized steps tend to zero, one power of `‖sₖ‖` can be absorbed into an
    -- arbitrarily small scalar.
    refine IsLittleO.of_bound ?_
    intro ε hε
    have hTail :
        ∀ᶠ k in atTop, ‖RestrictedBroydenMethod.step A k‖ < ε := by
      have hε' : ‖(0 : Point n)‖ < ε := by
        simpa using hε
      simpa using hStepZero.norm.eventually (Iio_mem_nhds hε')
    filter_upwards [hTail] with k hk
    have hstep_nonneg : 0 ≤ ‖RestrictedBroydenMethod.step A k‖ := norm_nonneg _
    have hbound :
        ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          ε * ‖RestrictedBroydenMethod.step A k‖ := by
      nlinarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hstep_nonneg,
      abs_of_nonneg (sq_nonneg ‖RestrictedBroydenMethod.step A k‖)] using hbound
  have hStepBigOGradient :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖) =O[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
    -- Route correction: package the step bound through eventual contraction of the ambient
    -- errors and the on-ball distance-to-gradient comparison, instead of duplicating local
    -- step-vs-gradient algebra inside the residual proof.
    refine IsBigO.of_bound ((q + 1) / c) ?_
    have hBallPair :
        ∀ᶠ k in atTop,
          A k ∈ Metric.ball h.xStar h.ε ∧ A (k + 1) ∈ Metric.ball h.xStar h.ε :=
      restrictedBroyden_eventually_mem_ball_pair_of_tendsto f D h A hLinear.tendsto
    filter_upwards [hContract, hBallPair] with k hkContract hkBall
    have hdistk :
        ‖A k - h.xStar‖ ≤ (1 / c) * ‖gradient f (A k)‖ :=
      hdist (A k) hkBall.1
    have hstep_le_error :
        ‖RestrictedBroydenMethod.step A k‖ ≤
          (q + 1) * ‖A k - h.xStar‖ := by
      -- Split `sₖ = (xₖ₊₁ - x*) - (xₖ - x*)` and use the eventual contraction on the next error.
      calc
        ‖RestrictedBroydenMethod.step A k‖
            = ‖(A (k + 1) - h.xStar) - (A k - h.xStar)‖ := by
                simp [RestrictedBroydenMethod.step, sub_eq_add_neg]
        _ ≤ ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := by
              exact norm_sub_le _ _
        _ ≤ q * ‖A k - h.xStar‖ + ‖A k - h.xStar‖ := by
              gcongr
        _ = (q + 1) * ‖A k - h.xStar‖ := by ring
    have hbound :
        ‖RestrictedBroydenMethod.step A k‖ ≤
          ((q + 1) / c) * ‖gradient f (A k)‖ := by
      have hq1_nonneg : 0 ≤ q + 1 := by
        linarith [hq.1]
      calc
        ‖RestrictedBroydenMethod.step A k‖ ≤ (q + 1) * ‖A k - h.xStar‖ := hstep_le_error
        _ ≤ (q + 1) * ((1 / c) * ‖gradient f (A k)‖) := by
              exact mul_le_mul_of_nonneg_left hdistk hq1_nonneg
        _ = ((q + 1) / c) * ‖gradient f (A k)‖ := by
              field_simp [hc.ne']
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hbound
  -- Compose the vanishing extra step factor with the big-`O` step-vs-gradient comparison.
  exact hStepSqLittleO_step.trans_isBigO hStepBigOGradient

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates converge to
`h.xStar` and the next gradient norm is little-`o` of the current gradient norm, the quadratic
Taylor term `‖sₖ‖²` is little-`o` of the ambient gradient norm without using eventual linear
contraction. -/
theorem restrictedBroyden_stepSq_isLittleO_gradient_of_tendsto_and_nextGradient
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hNext :
      ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖)) :
    ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
      fun k ↦ ‖gradient f (A k)‖) := by
  have hStepZero :
      Tendsto (RestrictedBroydenMethod.step A) atTop (nhds 0) :=
    restricted_broyden_step_tendsto_zero_of_tendsto hA
  have hStepSqLittleOStep :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖RestrictedBroydenMethod.step A k‖) := by
    -- Once the realized steps tend to zero, one power of `‖sₖ‖` can be absorbed into an
    -- arbitrarily small scalar.
    refine IsLittleO.of_bound ?_
    intro ε hε
    have hTail :
        ∀ᶠ k in atTop, ‖RestrictedBroydenMethod.step A k‖ < ε := by
      have hε' : ‖(0 : Point n)‖ < ε := by
        simpa using hε
      simpa using hStepZero.norm.eventually (Iio_mem_nhds hε')
    filter_upwards [hTail] with k hk
    have hstep_nonneg : 0 ≤ ‖RestrictedBroydenMethod.step A k‖ := norm_nonneg _
    have hbound :
        ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          ε * ‖RestrictedBroydenMethod.step A k‖ := by
      nlinarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hstep_nonneg,
      abs_of_nonneg (sq_nonneg ‖RestrictedBroydenMethod.step A k‖)] using hbound
  have hStepBigOGradient :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖) =O[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
    refine IsBigO.of_bound (2 / h.m) ?_
    have hNextTail :
        ∀ᶠ k in atTop, ‖‖A.g (k + 1)‖‖ ≤ (1 : ℝ) * ‖‖gradient f (A k)‖‖ :=
      hNext.def (by norm_num : 0 < (1 : ℝ))
    filter_upwards [hNextTail] with k hkNext
    have hgk : gradient f (A k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    have hgk1 : gradient f (A (k + 1)) = A.g (k + 1) := by
      simpa using (A.hasGradientAt (k + 1)).gradient
    have hdistk :
        ‖A k - h.xStar‖ ≤ (1 / h.m) * ‖gradient f (A k)‖ :=
      restrictedBroyden_distance_le_invMulGradient_onDomain f D h (A k) (A.iterates_mem k)
    have hdistk1 :
        ‖A (k + 1) - h.xStar‖ ≤ (1 / h.m) * ‖gradient f (A (k + 1))‖ :=
      restrictedBroyden_distance_le_invMulGradient_onDomain f D h (A (k + 1))
        (A.iterates_mem (k + 1))
    have hkNext' :
        ‖gradient f (A (k + 1))‖ ≤ ‖gradient f (A k)‖ := by
      have hkNext'' :
          ‖A.g (k + 1)‖ ≤ ‖gradient f (A k)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          using hkNext
      simpa [hgk1] using hkNext''
    have hstep_le_error :
        ‖RestrictedBroydenMethod.step A k‖ ≤
          ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := by
      -- Split `sₖ = (xₖ₊₁ - x*) - (xₖ - x*)` and use the triangle inequality.
      calc
        ‖RestrictedBroydenMethod.step A k‖
            = ‖(A (k + 1) - h.xStar) - (A k - h.xStar)‖ := by
                simp [RestrictedBroydenMethod.step, sub_eq_add_neg]
        _ ≤ ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := by
              exact norm_sub_le _ _
    have hbound :
        ‖RestrictedBroydenMethod.step A k‖ ≤
          (2 / h.m) * ‖gradient f (A k)‖ := by
      have hm_inv_nonneg : 0 ≤ 1 / h.m := by
        exact one_div_nonneg.mpr h.m_pos.le
      calc
        ‖RestrictedBroydenMethod.step A k‖ ≤
            ‖A (k + 1) - h.xStar‖ + ‖A k - h.xStar‖ := hstep_le_error
        _ ≤ (1 / h.m) * ‖gradient f (A (k + 1))‖ +
              (1 / h.m) * ‖gradient f (A k)‖ := by
              gcongr
        _ ≤ (1 / h.m) * ‖gradient f (A k)‖ +
              (1 / h.m) * ‖gradient f (A k)‖ := by
              exact add_le_add (mul_le_mul_of_nonneg_left hkNext' hm_inv_nonneg) le_rfl
        _ = (2 / h.m) * ‖gradient f (A k)‖ := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hbound
  -- Compose the vanishing extra step factor with the big-`O` step-vs-gradient comparison.
  exact hStepSqLittleOStep.trans_isBigO hStepBigOGradient

/-- Helper for Chapter05 Theorem 5.4.23: once the iterates converge to `h.xStar` and the next
gradient norm is little-`o` of the current gradient norm, the explicit forcing ratio tends to
`0`. -/
theorem restrictedBroyden_forcing_tendsto_zero_of_tendsto_and_nextGradient
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hNext :
      ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖)) :
    Tendsto (RestrictedBroydenMethod.forcing A) atTop (nhds 0) := by
  rw [← isLittleO_one_iff ℝ]
  have hStepSqLittleO :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) :=
    restrictedBroyden_stepSq_isLittleO_gradient_of_tendsto_and_nextGradient f D h A hA hNext
  have hScaledStepSqLittleO :
      ((fun k ↦ ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
    simpa using hStepSqLittleO.const_mul_left ((max h.γ 0) / 2)
  have hBallPair :
      ∀ᶠ k in atTop,
        A k ∈ Metric.ball h.xStar h.ε ∧
          A (k + 1) ∈ Metric.ball h.xStar h.ε := by
    have hBall :
        ∀ᶠ k in atTop, A k ∈ Metric.ball h.xStar h.ε := by
      -- Convergence eventually puts the current iterate inside the local source ball.
      exact hA.eventually (Metric.ball_mem_nhds h.xStar h.ε_pos)
    have hBallShift :
        ∀ᶠ k in atTop, A (k + 1) ∈ Metric.ball h.xStar h.ε := by
      -- The same holds for the one-step shift of the iterate sequence.
      exact (hA.comp (Filter.tendsto_add_atTop_nat 1)).eventually
        (Metric.ball_mem_nhds h.xStar h.ε_pos)
    filter_upwards [hBall, hBallShift] with k hk hk1
    exact ⟨hk, hk1⟩
  refine IsLittleO.of_bound ?_
  intro ε hε
  have hεhalf : 0 < ε / 2 := by
    positivity
  have hNextTail :
      ∀ᶠ k in atTop,
        ‖A.g (k + 1)‖ ≤ (ε / 2) * ‖gradient f (A k)‖ := by
    have hTail :
        ∀ᶠ k in atTop,
          ‖‖A.g (k + 1)‖‖ ≤ (ε / 2) * ‖‖gradient f (A k)‖‖ :=
      hNext.def hεhalf
    filter_upwards [hTail] with k hk
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hk
  have hStepTail :
      ∀ᶠ k in atTop,
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          (ε / 2) * ‖gradient f (A k)‖ := by
    have hTail :
        ∀ᶠ k in atTop,
          ‖((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)‖ ≤
            (ε / 2) * ‖‖gradient f (A k)‖‖ :=
      hScaledStepSqLittleO.def hεhalf
    filter_upwards [hTail] with k hk
    have hcoef_nonneg : 0 ≤ (max h.γ 0) / 2 := by
      positivity
    have hmax_nonneg : 0 ≤ max h.γ 0 := le_max_right h.γ 0
    have hkStepAbs :
        |(max h.γ 0 / 2)| * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          (ε / 2) * ‖gradient f (A k)‖ := by
      have hkStepAbs' :
          |max h.γ 0| / 2 * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
            (ε / 2) * ‖gradient f (A k)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hk
      have hcoef_abs : |(max h.γ 0 / 2)| = |max h.γ 0| / 2 := by
        rw [abs_of_nonneg (show 0 ≤ max h.γ 0 / 2 by positivity), abs_of_nonneg hmax_nonneg]
      exact hcoef_abs.symm ▸ hkStepAbs'
    exact (abs_of_nonneg hcoef_nonneg) ▸ hkStepAbs
  filter_upwards [hBallPair, hNextTail, hStepTail] with k hkBall hkNext hkStep
  have hgk : gradient f (A k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hgnorm_pos : 0 < ‖A.g k‖ := by
    exact norm_pos_iff.mpr (A.gradient_ne k)
  have hforcing_bound :
      RestrictedBroydenMethod.forcing A k ≤
        ‖A.g (k + 1)‖ / ‖A.g k‖ +
          (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ :=
    restrictedBroyden_forcing_le_nextGradientQuotient_add_stepSq_onBall
      f D h A k hkBall.1 hkBall.2
  have hkNext' : ‖A.g (k + 1)‖ / ‖A.g k‖ ≤ ε / 2 := by
    have hkNext'' : ‖A.g (k + 1)‖ ≤ (ε / 2) * ‖A.g k‖ := by
      simpa [hgk] using hkNext
    exact (div_le_iff₀ hgnorm_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hkNext'')
  have hkStep' :
      (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) / ‖A.g k‖ ≤ ε / 2 := by
    have hkStep'' :
        ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          (ε / 2) * ‖A.g k‖ := by
      simpa [hgk] using hkStep
    exact (div_le_iff₀ hgnorm_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hkStep'')
  have hforcing_le : RestrictedBroydenMethod.forcing A k ≤ ε := by
    -- Allocate half of the tolerance to the next-gradient quotient and half to the quadratic
    -- Taylor remainder quotient.
    calc
      RestrictedBroydenMethod.forcing A k
          ≤ ‖A.g (k + 1)‖ / ‖A.g k‖ +
              (((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) /
                ‖A.g k‖ :=
            hforcing_bound
      _ ≤ ε / 2 + ε / 2 := by
            gcongr
      _ = ε := by
            ring
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (RestrictedBroydenMethod.forcing_nonneg A k)] using hforcing_le

/-- Helper for Chapter05 Theorem 5.4.23: once the iterates converge to `h.xStar` and the next
gradient norm is little-`o` of the current gradient norm, the local residual decomposition
already upgrades to `‖rₖ‖ = o(‖∇f(xₖ)‖)`. -/
theorem restrictedBroyden_residual_isLittleO_of_tendsto_and_nextGradient
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hNext :
      ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖)) :
    ((fun k ↦ ‖RestrictedBroydenMethod.residual A k‖) =o[atTop]
      fun k ↦ ‖gradient f (A k)‖) := by
  have hStepSqLittleO :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) :=
    restrictedBroyden_stepSq_isLittleO_gradient_of_tendsto_and_nextGradient f D h A hA hNext
  have hScaledStepSqLittleO :
      ((fun k ↦ ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
    simpa using hStepSqLittleO.const_mul_left ((max h.γ 0) / 2)
  have hBallPair :
      ∀ᶠ k in atTop,
        A k ∈ Metric.ball h.xStar h.ε ∧ A (k + 1) ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_eventually_mem_ball_pair_of_tendsto f D h A hA
  refine IsLittleO.of_bound ?_
  intro ε hε
  have hεhalf : 0 < ε / 2 := by
    positivity
  have hNextTail :
      ∀ᶠ k in atTop,
        ‖‖A.g (k + 1)‖‖ ≤ (ε / 2) * ‖‖gradient f (A k)‖‖ :=
    hNext.def hεhalf
  have hStepTail :
      ∀ᶠ k in atTop,
        ‖((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)‖ ≤
          (ε / 2) * ‖‖gradient f (A k)‖‖ :=
    hScaledStepSqLittleO.def hεhalf
  filter_upwards [hBallPair, hNextTail, hStepTail] with k hkBall hkNext hkStep
  have hResidualBound :
      ‖RestrictedBroydenMethod.residual A k‖ ≤
        ‖A.g (k + 1)‖ + ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroydenResidualNorm_le_nextGradient_add_stepSq_onBall f D h A k hkBall.1 hkBall.2
  have hkNext' :
      ‖A.g (k + 1)‖ ≤ (ε / 2) * ‖gradient f (A k)‖ := by
    -- The next-gradient little-`o` estimate consumes half of the target tolerance.
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hkNext
  have hkStep' :
      ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
        (ε / 2) * ‖gradient f (A k)‖ := by
    have hcoef_nonneg : 0 ≤ (max h.γ 0) / 2 := by
      positivity
    have hmax_nonneg : 0 ≤ max h.γ 0 := le_max_right h.γ 0
    have hkStepAbs :
        |(max h.γ 0 / 2)| * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          (ε / 2) * ‖gradient f (A k)‖ := by
      have hkStepAbs' :
          |max h.γ 0| / 2 * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
            (ε / 2) * ‖gradient f (A k)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hkStep
      have hcoef_abs : |(max h.γ 0 / 2)| = |max h.γ 0| / 2 := by
        rw [abs_of_nonneg (show 0 ≤ max h.γ 0 / 2 by positivity), abs_of_nonneg hmax_nonneg]
      exact hcoef_abs.symm ▸ hkStepAbs'
    -- Collapse the absolute value on the nonnegative quadratic Taylor coefficient.
    exact (abs_of_nonneg hcoef_nonneg) ▸ hkStepAbs
  have hkFinal :
      ‖RestrictedBroydenMethod.residual A k‖ ≤ ε * ‖gradient f (A k)‖ := by
    -- The local residual bound splits into a next-gradient piece and a quadratic remainder.
    calc
      ‖RestrictedBroydenMethod.residual A k‖
          ≤ ‖A.g (k + 1)‖ +
              ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
            hResidualBound
      _ ≤ (ε / 2) * ‖gradient f (A k)‖ + (ε / 2) * ‖gradient f (A k)‖ := by
            gcongr
      _ = ε * ‖gradient f (A k)‖ := by
            ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
    hkFinal


/-- Helper for Chapter05 Theorem 5.4.23: superlinear convergence on a tail
`k ↦ x (N + k)` already implies superlinear convergence of the original sequence. -/
theorem hasSuperlinearConvergenceTo_of_natShift
    {x : ℕ → Point n} {xStar : Point n} (N : ℕ)
    (hShift : HasSuperlinearConvergenceTo (fun k ↦ x (N + k)) xStar) :
    HasSuperlinearConvergenceTo x xStar := by
  refine ⟨?_, ?_⟩
  · -- A finite prefix does not affect the convergence limit.
    have hShiftTendsto :
        Tendsto (fun n : ℕ ↦ x (n + N)) atTop (nhds xStar) := by
      simpa [Nat.add_comm] using hShift.tendsto
    exact (Filter.tendsto_add_atTop_iff_nat N).1 hShiftTendsto
  · -- The little-`o` ratio on the shifted tail can be pulled back to the whole sequence.
    refine IsLittleO.of_bound ?_
    intro c hc
    have hTail :
        ∀ᶠ k in atTop,
          ‖‖x ((N + k) + 1) - xStar‖‖ ≤ c * ‖‖x (N + k) - xStar‖‖ := by
      simpa [Nat.add_assoc] using hShift.isLittleO.def hc
    rcases Filter.eventually_atTop.1 hTail with ⟨M, hM⟩
    refine Filter.eventually_atTop.2 ⟨N + M, ?_⟩
    intro k hk
    have hNk : N ≤ k := le_trans (Nat.le_add_right N M) hk
    let j := k - N
    have hk_eq : k = N + j := by
      dsimp [j]
      exact (Nat.add_sub_of_le hNk).symm
    have hjM : M ≤ j := by
      have hShifted : N + M ≤ N + j := by
        calc
          N + M ≤ k := hk
          _ = N + j := hk_eq
      exact Nat.le_of_add_le_add_left hShifted
    have hkj :
        ‖‖x (k + 1) - xStar‖‖ ≤ c * ‖‖x k - xStar‖‖ := by
      simpa [hk_eq, Nat.add_assoc] using hM j hjM
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hkj

/-- Helper for Chapter05 Theorem 5.4.23: a superlinear little-`o` rate immediately yields an
eventual linear contraction by choosing the fixed tolerance `1 / 2` on a tail. -/
theorem hasEventuallyLinearConvergenceTo_of_hasSuperlinearConvergenceTo
    {x : ℕ → Point n} {xStar : Point n}
    (hSuper : HasSuperlinearConvergenceTo x xStar) :
    HasEventuallyLinearConvergenceTo x xStar := by
  refine ⟨hSuper.tendsto, ?_⟩
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  have hTail :
      ∀ᶠ k in atTop,
        ‖‖x (k + 1) - xStar‖‖ ≤ (1 / 2 : ℝ) * ‖‖x k - xStar‖‖ :=
    hSuper.isLittleO.def (by norm_num : 0 < (1 / 2 : ℝ))
  -- The little-`o` rate allows any prescribed contraction factor in `(0, 1)` on a tail.
  filter_upwards [hTail] with k hk
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
    hk

/-- Helper for Chapter05 Theorem 5.4.23: once `A ⟶ h.xStar` and the concrete forcing sequence
`forcing A` tends to `0`, the Chapter 3 superlinear theorem applies on a sufficiently late tail
and the result transports back to the original restricted-Broyden run. -/
theorem restrictedBroyden_qSuperlinear_of_shiftedTail
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hη0 : Tendsto (RestrictedBroydenMethod.forcing A) atTop (nhds 0)) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have hInexact :
      IsInexactNewtonSequence
        (gradient f)
        A
        (RestrictedBroydenMethod.step A)
        (RestrictedBroydenMethod.residual A)
        (RestrictedBroydenMethod.forcing A) := by
    simpa using RestrictedBroydenMethod.is_inexact_newton f h A
  have hRegular : IsRegularZero (gradient f) h.xStar :=
    gradient_regular_zero_of_ball_contDiff_and_hessian_pos f D h
  rcases
      inexactNewton_tendsto_root_and_superlinear_of_forcing_tendsto_zero
        (gradient f)
        h.xStar
        (1 / 2 : ℝ)
        hRegular
        (by positivity : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1) with
    ⟨ε0, hε0_pos, hTailSuper⟩
  have hStartSmall :
      ∀ᶠ k in atTop, ‖A k - h.xStar‖ < ε0 := by
    -- Convergence eventually moves the iterates inside the Chapter 3 witness ball.
    simpa [Metric.mem_ball, dist_eq_norm] using hA.eventually (Metric.ball_mem_nhds h.xStar hε0_pos)
  have hForcingSmall :
      ∀ᶠ k in atTop, RestrictedBroydenMethod.forcing A k < 1 / 2 := by
    -- Since the forcing sequence tends to `0`, it is eventually smaller than `1/2`.
    exact hη0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Filter.eventually_atTop.1 hStartSmall with ⟨N0, hN0⟩
  rcases Filter.eventually_atTop.1 hForcingSmall with ⟨N1, hN1⟩
  let N := max N0 N1
  have hStartN : ‖A N - h.xStar‖ < ε0 := by
    exact hN0 N (Nat.le_max_left _ _)
  have hShiftInexact :
      IsInexactNewtonSequence
        (gradient f)
        (fun k ↦ A (N + k))
        (fun k ↦ RestrictedBroydenMethod.step A (N + k))
        (fun k ↦ RestrictedBroydenMethod.residual A (N + k))
        (fun k ↦ RestrictedBroydenMethod.forcing A (N + k)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      simpa using hInexact.hasFDerivAt (N + k)
    · intro k
      simpa using hInexact.linearSystem (N + k)
    · intro k
      simpa using hInexact.residualBound (N + k)
    · intro k
      simpa [Nat.add_assoc] using hInexact.update (N + k)
  have hShiftBound :
      HasInexactNewtonForcingBound
        (fun k ↦ RestrictedBroydenMethod.forcing A (N + k))
        (1 / 2 : ℝ) := by
    refine ⟨?_, ?_⟩
    · intro k
      exact RestrictedBroydenMethod.forcing_nonneg A (N + k)
    · intro k
      exact le_of_lt <|
        hN1 (N + k) <|
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)
  have hShiftTendstoZero :
      Tendsto (fun k ↦ RestrictedBroydenMethod.forcing A (N + k)) atTop (nhds 0) := by
    -- Tending to zero is stable under finite shifts of the index.
    have hShiftTendstoZero' :
        Tendsto (fun k ↦ RestrictedBroydenMethod.forcing A (k + N)) atTop (nhds 0) := by
      convert hη0.comp (Filter.tendsto_add_atTop_nat N) using 1
      ext k
      rfl
    simpa [Nat.add_comm] using hShiftTendstoZero'
  have hTail :
      HasSuperlinearConvergenceTo (fun k ↦ A (N + k)) h.xStar :=
    hTailSuper
      (fun k ↦ A (N + k))
      (fun k ↦ RestrictedBroydenMethod.step A (N + k))
      (fun k ↦ RestrictedBroydenMethod.residual A (N + k))
      (fun k ↦ RestrictedBroydenMethod.forcing A (N + k))
      hStartN
      hShiftInexact
      hShiftBound
      hShiftTendstoZero
  exact hasSuperlinearConvergenceTo_of_natShift N hTail

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates are already
`Q`-superlinear, the next gradient norm is little-`o` of the current gradient norm by combining
the regular-zero gradient/error comparison with the ambient superlinear rate. -/
theorem restrictedBroyden_nextGradient_isLittleO_gradient_of_qSuperlinear
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hSuper : HasSuperlinearConvergenceTo A h.xStar) :
    ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖) := by
  have hRegular : IsRegularZero (gradient f) h.xStar :=
    gradient_regular_zero_of_ball_contDiff_and_hessian_pos f D h
  have hBallPair :
      ∀ᶠ k in atTop,
        A k ∈ Metric.ball h.xStar h.ε ∧ A (k + 1) ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_eventually_mem_ball_pair_of_tendsto f D h A hSuper.tendsto
  rcases restrictedBroydenDistance_le_mulGradient_onBall f D h with ⟨c, hc, hdist⟩
  let β : ℝ := ‖(fderiv ℝ (gradient f) h.xStar).inverse‖
  let α : ℝ := max (‖fderiv ℝ (gradient f) h.xStar‖ + 1 / (2 * β)) (2 * β)
  have hShiftTendsto : Tendsto (fun k : ℕ ↦ A (k + 1)) atTop (nhds h.xStar) := by
    exact hSuper.tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hComparisonShift :
      ∀ᶠ k in atTop,
        (1 / α) * ‖A (k + 1) - h.xStar‖ ≤ ‖gradient f (A (k + 1))‖ ∧
          ‖gradient f (A (k + 1))‖ ≤ α * ‖A (k + 1) - h.xStar‖ := by
    simpa [β, α] using
      (regularZero_eventuallyFunctionNormBounds
        (gradient f) h.xStar hRegular hShiftTendsto)
  have hNextGradientBigO :
      ((fun k ↦ ‖A.g (k + 1)‖) =O[atTop] fun k ↦ ‖A (k + 1) - h.xStar‖) := by
    refine IsBigO.of_bound α ?_
    filter_upwards [hComparisonShift] with k hk
    have hgk1 : gradient f (A (k + 1)) = A.g (k + 1) := by
      simpa using (A.hasGradientAt (k + 1)).gradient
    -- The regular-zero comparison turns the next gradient norm into a fixed multiple of the next
    -- iterate error.
    simpa [hgk1, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      using hk.2
  have hCurrentErrorBigO :
      ((fun k ↦ ‖A k - h.xStar‖) =O[atTop] fun k ↦ ‖gradient f (A k)‖) := by
    refine IsBigO.of_bound (1 / c) ?_
    filter_upwards [hBallPair] with k hk
    -- On the local ball, the strong-monotonicity distance estimate compares the current iterate
    -- error to the current gradient norm.
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hdist (A k) hk.1
  -- Combine the next-gradient/error comparison with the ambient superlinear rate and the
  -- current error/gradient comparison.
  exact
    (hNextGradientBigO.trans_isLittleO hSuper.isLittleO).trans_isBigO hCurrentErrorBigO

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden run is already
`Q`-superlinear, the eventual-linear owner and the residual little-`o` estimate both follow from
the local residual decomposition already proved in this file. -/
theorem RestrictedBroydenMethod.eventuallyLinear_residualLittleO_of_qSuperlinear
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hSuper : HasSuperlinearConvergenceTo A h.xStar) :
    HasEventuallyLinearConvergenceTo A h.xStar ∧
      ((fun k ↦ ‖RestrictedBroydenMethod.residual A k‖) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
  have hLinear : HasEventuallyLinearConvergenceTo A h.xStar :=
    hasEventuallyLinearConvergenceTo_of_hasSuperlinearConvergenceTo hSuper
  have hNextGradientLittleO :
      ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖) :=
    restrictedBroyden_nextGradient_isLittleO_gradient_of_qSuperlinear f D h A hSuper
  have hStepSqLittleO :
      ((fun k ↦ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) :=
    restrictedBroyden_stepSq_isLittleO_gradient_of_eventualContraction f D h A hLinear
  have hScaledStepSqLittleO :
      ((fun k ↦ ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖) := by
    simpa using hStepSqLittleO.const_mul_left ((max h.γ 0) / 2)
  have hBallPair :
      ∀ᶠ k in atTop,
        A k ∈ Metric.ball h.xStar h.ε ∧ A (k + 1) ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_eventually_mem_ball_pair_of_tendsto f D h A hSuper.tendsto
  refine ⟨hLinear, ?_⟩
  refine IsLittleO.of_bound ?_
  intro ε hε
  have hεhalf : 0 < ε / 2 := by positivity
  have hNextTail :
      ∀ᶠ k in atTop,
        ‖‖A.g (k + 1)‖‖ ≤ (ε / 2) * ‖‖gradient f (A k)‖‖ :=
    hNextGradientLittleO.def hεhalf
  have hStepTail :
      ∀ᶠ k in atTop,
        ‖((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ)‖ ≤
          (ε / 2) * ‖‖gradient f (A k)‖‖ :=
    hScaledStepSqLittleO.def hεhalf
  filter_upwards [hBallPair, hNextTail, hStepTail] with k hkBall hkNext hkStep
  have hResidualBound :
      ‖RestrictedBroydenMethod.residual A k‖ ≤
        ‖A.g (k + 1)‖ + ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
    restrictedBroydenResidualNorm_le_nextGradient_add_stepSq_onBall f D h A k hkBall.1 hkBall.2
  have hkNext' :
      ‖A.g (k + 1)‖ ≤ (ε / 2) * ‖gradient f (A k)‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hkNext
  have hkStep' :
      ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
        (ε / 2) * ‖gradient f (A k)‖ := by
    have hcoef_nonneg : 0 ≤ (max h.γ 0) / 2 := by positivity
    have hmax_nonneg : 0 ≤ max h.γ 0 := le_max_right h.γ 0
    have hstepSq_nonneg :
        0 ≤ ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
      positivity
    have hstep_nonneg :
        0 ≤ ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) := by
      positivity
    have hkStepAbs :
        |(max h.γ 0 / 2)| * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
          (ε / 2) * ‖gradient f (A k)‖ := by
      have hkStepAbs' :
          |max h.γ 0| / 2 * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) ≤
            (ε / 2) * ‖gradient f (A k)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hkStep
      have hcoef_abs : |(max h.γ 0 / 2)| = |max h.γ 0| / 2 := by
        rw [abs_of_nonneg (show 0 ≤ max h.γ 0 / 2 by positivity), abs_of_nonneg hmax_nonneg]
      exact hcoef_abs.symm ▸ hkStepAbs'
    -- Collapse the absolute value on the nonnegative scalar coefficient.
    exact (abs_of_nonneg hcoef_nonneg) ▸ hkStepAbs
  have hkFinal :
      ‖RestrictedBroydenMethod.residual A k‖ ≤ ε * ‖gradient f (A k)‖ := by
    -- Split the local residual estimate into the next-gradient branch and the quadratic Taylor
    -- branch, then feed each branch half of the tolerance.
    calc
      ‖RestrictedBroydenMethod.residual A k‖
          ≤ ‖A.g (k + 1)‖ +
              ((max h.γ 0) / 2) * ‖RestrictedBroydenMethod.step A k‖ ^ (2 : ℕ) :=
            hResidualBound
      _ ≤ (ε / 2) * ‖gradient f (A k)‖ + (ε / 2) * ‖gradient f (A k)‖ := by
            gcongr
      _ = ε * ‖gradient f (A k)‖ := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
    hkFinal

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden iterates already converge to
`h.xStar` and the residuals are little-`o` of the ambient gradient norms, the collision-free
Chapter 3 residual bridge upgrades the run to `Q`-superlinear convergence. -/
theorem restrictedBroyden_qSuperlinear_of_tendsto_and_residual_isLittleO
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hResidual :
      ((fun k ↦ ‖RestrictedBroydenMethod.residual A k‖) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖)) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have hInexact :
      IsInexactNewtonSequence
        (gradient f)
        A
        (RestrictedBroydenMethod.step A)
        (RestrictedBroydenMethod.residual A)
        (RestrictedBroydenMethod.forcing A) := by
    simpa using RestrictedBroydenMethod.is_inexact_newton f h A
  have hRegular : IsRegularZero (gradient f) h.xStar :=
    gradient_regular_zero_of_ball_contDiff_and_hessian_pos f D h
  -- Feed the ambient residual little-`o` estimate into the Chapter 3 collision-free endgame.
  exact
    Chapter03.InexactNewtonCollisionFree.inexactNewton_qSuperlinear_of_residual_isLittleO
      (gradient f)
      h.xStar
      hRegular
      A
      (RestrictedBroydenMethod.step A)
      (RestrictedBroydenMethod.residual A)
      (RestrictedBroydenMethod.forcing A)
      hInexact
      hA
      hResidual

/-- Helper for Chapter05 Theorem 5.4.23: once the restricted-Broyden run already has the local
convergence-plus-residual package, the next-gradient little-`o` estimate follows through the
compiled `Q`-superlinear bridge. -/
theorem RestrictedBroydenMethod.tendsto_nextGradientLittleO_of_residual
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hA : Tendsto A atTop (nhds h.xStar))
    (hResidual :
      ((fun k ↦ ‖RestrictedBroydenMethod.residual A k‖) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖)) :
    Tendsto A atTop (nhds h.xStar) ∧
      ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖) := by
  have hSuper :
      HasSuperlinearConvergenceTo A h.xStar :=
    restrictedBroyden_qSuperlinear_of_tendsto_and_residual_isLittleO f D h A hA hResidual
  constructor
  · exact hSuper.tendsto
  · -- Once the run is `Q`-superlinear, the next-gradient estimate is already packaged above.
    exact restrictedBroyden_nextGradient_isLittleO_gradient_of_qSuperlinear f D h A hSuper

/-- Helper for Chapter05 Theorem 5.4.23: once the residuals are little-`o` of the ambient
gradient norms, the explicit forcing ratio tends to `0` without reopening the earlier quotient
proof surface. -/
theorem restrictedBroyden_forcing_tendsto_zero_of_residual_isLittleO
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hResidualLittleO :
      ((fun k ↦ ‖RestrictedBroydenMethod.residual A k‖) =o[atTop]
        fun k ↦ ‖gradient f (A k)‖)) :
    Tendsto (RestrictedBroydenMethod.forcing A) atTop (nhds 0) := by
  rw [← isLittleO_one_iff ℝ]
  refine IsLittleO.of_bound ?_
  intro c hc
  have hTail := hResidualLittleO.def hc
  filter_upwards [hTail] with k hk
  have hforcing_nonneg : 0 ≤ RestrictedBroydenMethod.forcing A k :=
    RestrictedBroydenMethod.forcing_nonneg A k
  by_cases hgk : A.g k = 0
  · have hforcing_le : RestrictedBroydenMethod.forcing A k ≤ c := by
      simp [RestrictedBroydenMethod.forcing, hgk, hc.le]
    simpa [Real.norm_eq_abs, abs_of_nonneg hforcing_nonneg] using hforcing_le
  · have hg : gradient f (A k) = A.g k := by
      simpa using (A.hasGradientAt k).gradient
    have hgnorm_pos : 0 < ‖A.g k‖ := norm_pos_iff.mpr hgk
    have hforcing_le : RestrictedBroydenMethod.forcing A k ≤ c := by
      rw [RestrictedBroydenMethod.forcing, if_neg hgk]
      exact (div_le_iff₀ hgnorm_pos).2 <| by
        simpa [hg, mul_comm, mul_left_comm, mul_assoc] using hk
    simpa [Real.norm_eq_abs, abs_of_nonneg hforcing_nonneg] using hforcing_le

/-- Helper for Chapter05 Theorem 5.4.23: if the anchored start lower level set already lies in
the local source ball, then the initial iterate itself supplies the local-start witness used by
the repaired Wolfe-Powell core. -/
lemma restrictedBroyden_hA0Local_of_startLevelLocal
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε) :
    A 0 ∈ Metric.ball h.xStar h.ε := by
  -- The initial iterate belongs to its own anchored lower level set, so the subset hypothesis
  -- immediately recovers the local-start ball membership.
  exact hStartLevel_local <| self_mem_lowerLevelSetOn D f (A.iterates_mem 0)

/-- Helper for Chapter05 Theorem 5.4.23: Chapter 3 bounded-forcing convergence already applies
to the concrete restricted-Broyden inexact-Newton package once the initial error is small
enough. -/
theorem restrictedBroyden_tendsto_of_smallStart_and_forcingBound
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (η : ℝ) (hη_nonneg : 0 ≤ η) (hη_lt_one : η < 1) :
    ∃ ε0 > 0, ∀ A : RestrictedBroydenMethod D f,
      ‖A 0 - h.xStar‖ < ε0 →
      Chapter03.InexactNewtonCollisionFree.HasInexactNewtonForcingBound
        (RestrictedBroydenMethod.forcing A) η →
      Tendsto A atTop (nhds h.xStar) := by
  have hRegular : IsRegularZero (gradient f) h.xStar :=
    gradient_regular_zero_of_ball_contDiff_and_hessian_pos f D h
  rcases
      tendstoOfForcingBounded
        (gradient f) h.xStar η hRegular hη_nonneg hη_lt_one with
    ⟨ε0, hε0_pos, hConv⟩
  refine ⟨ε0, hε0_pos, ?_⟩
  intro A hStart hForcingBound
  have hInexact :
      IsInexactNewtonSequence
        (gradient f)
        A
        (RestrictedBroydenMethod.step A)
        (RestrictedBroydenMethod.residual A)
        (RestrictedBroydenMethod.forcing A) := by
    -- Reuse the local inexact-Newton owner for the concrete restricted-Broyden data.
    simpa using RestrictedBroydenMethod.is_inexact_newton f h A
  -- The generic bounded-forcing convergence theorem now specializes directly to the run `A`.
  exact
    hConv
      A
      (RestrictedBroydenMethod.step A)
      (RestrictedBroydenMethod.residual A)
      (RestrictedBroydenMethod.forcing A)
      hStart
      hInexact
      hForcingBound

/-- Helper for Chapter05 Theorem 5.4.23: the Wolfe-Powell restricted-Broyden objective drops
already tend to `0` because the objective trace is antitone and bounded below by
`f h.xStar`. -/
lemma restrictedBroyden_objectiveDrop_tendstoZero_of_localWolfe
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef) :
    Tendsto (fun k ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) := by
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    -- Global domain suboptimality already puts `f h.xStar` below every realized objective value.
    exact sub_nonneg.mp <|
      restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  -- Feed the global lower bound into the antitone Wolfe objective-drop theorem.
  exact
    restrictedBroyden_objectiveDrop_tendstoZero_of_wolfePowell_of_lowerBound
      f A hB0_posDef hLower

/-- Helper for Chapter05 Theorem 5.4.23: along any strict-mono restricted-Broyden subsequence
whose gradient norms and search-direction cosines stay uniformly away from `0`, the realized
steps tend to `0` because Armijo turns each step into a positive fraction of the vanishing
one-step objective drop. -/
theorem restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hLower : ∀ k : ℕ, f h.xStar ≤ f (A k) := by
    intro k
    -- Global domain suboptimality already puts `f h.xStar` below every realized objective value.
    exact sub_nonneg.mp <|
      restrictedBroyden_suboptimality_nonneg_onDomain f D h (A k) (A.iterates_mem k)
  have hDropZeroSub :
      Tendsto (fun i ↦ f (A (s i)) - f (A (s i + 1))) atTop (nhds 0) :=
    restrictedBroyden_objectiveDrop_tendstoZero_subseq
      f A hB0_posDef hLower hsMono
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨hRhoPos, _, _⟩
  let C : ℝ := A.rho * εg * cCos
  have hC_pos : 0 < C := by
    -- The Armijo coefficient, gradient lower bound, and cosine lower bound are all positive.
    dsimp [C]
    positivity
  have hStepBound :
      ∀ i : ℕ,
        C * ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          f (A (s i)) - f (A (s i + 1)) := by
    intro i
    rcases A.stepSpec (s i) with
      ⟨_, hα, hStep, _, _, _, _, hParams, hArmijo, _⟩
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the realized restricted-Broyden direction strictly
      -- descending on the extracted stage.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hd_ne : A.d (s i) ≠ 0 := by
      intro hd_zero
      simpa [hd_zero] using hDescent
    have hd_norm_pos : 0 < ‖A.d (s i)‖ := norm_pos_iff.mpr hd_ne
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine observable through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hDirLower :
        εg * cCos * ‖A.d (s i)‖ ≤ -(inner ℝ (A.g (s i)) (A.d (s i))) := by
      have hCosLower :
          εg * cCos ≤
            ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
        have hCosNonneg :
            0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
          le_trans hcCos.le (hsCos i)
        calc
          εg * cCos ≤ ‖A.g (s i)‖ * cCos := by
            exact mul_le_mul_of_nonneg_right (hsLarge i) hcCos.le
          _ ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                exact mul_le_mul_of_nonneg_left (hsCos i) (norm_nonneg _)
      have hScaled :=
        mul_le_mul_of_nonneg_right
          (show
            εg * cCos ≤ -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) by
              simpa [hCosId] using hCosLower)
          (norm_nonneg (A.d (s i)))
      have hDivCancel :
          (-(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖)) * ‖A.d (s i)‖ =
            -(inner ℝ (A.g (s i)) (A.d (s i))) := by
        field_simp [hd_norm_pos.ne']
      simpa [mul_assoc, hDivCancel] using hScaled
    have hDropLower :
        C * ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          f (A (s i)) - f (A (s i + 1)) := by
      have hArmijoRearranged :
          A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) ≤
            f (A (s i)) - f (A (s i + 1)) := by
        -- Rearrange the stored Armijo decrease to isolate the positive objective drop.
        have hArmijo' :
            -(A.rho * A.α (s i) * dotProduct (A.g (s i)) (A.d (s i))) ≤
              f (A (s i)) - f (A (s i + 1)) := by
          simpa [dotProduct_eq_inner_local, real_inner_comm, mul_comm] using hArmijo
        simpa [dotProduct_eq_inner_local, real_inner_comm, mul_comm, mul_left_comm, mul_assoc] using
          hArmijo'
      have hScaleNonneg : 0 ≤ A.rho * A.α (s i) := by
        have hRhoPos' : 0 < A.rho := (wolfePowellParameters_iff.mp hParams).1
        positivity
      have hStepNorm :
          ‖RestrictedBroydenMethod.step A (s i)‖ = A.α (s i) * ‖A.d (s i)‖ := by
        calc
          ‖RestrictedBroydenMethod.step A (s i)‖ = ‖A.α (s i) • A.d (s i)‖ := by
            rw [RestrictedBroydenMethod.step_eq_smul_direction]
          _ = A.α (s i) * ‖A.d (s i)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      have hScaledLower :
          A.rho * A.α (s i) * (εg * cCos * ‖A.d (s i)‖) ≤
            A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) := by
        exact mul_le_mul_of_nonneg_left hDirLower hScaleNonneg
      calc
        C * ‖RestrictedBroydenMethod.step A (s i)‖
            = A.rho * A.α (s i) * (εg * cCos * ‖A.d (s i)‖) := by
                dsimp [C]
                rw [hStepNorm]
                ring
        _ ≤ A.rho * A.α (s i) * (-(inner ℝ (A.g (s i)) (A.d (s i)))) := hScaledLower
        _ ≤ f (A (s i)) - f (A (s i + 1)) := hArmijoRearranged
    exact hDropLower
  have hStepNormBound :
      ∀ᶠ i in atTop,
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (1 / C) * (f (A (s i)) - f (A (s i + 1))) := by
    filter_upwards [] with i
    have hStepBound' :
        ‖RestrictedBroydenMethod.step A (s i)‖ * C ≤
          f (A (s i)) - f (A (s i + 1)) := by
      calc
        ‖RestrictedBroydenMethod.step A (s i)‖ * C
            = C * ‖RestrictedBroydenMethod.step A (s i)‖ := by ring
        _ ≤ f (A (s i)) - f (A (s i + 1)) := hStepBound i
    have hDiv :
        ‖RestrictedBroydenMethod.step A (s i)‖ ≤
          (f (A (s i)) - f (A (s i + 1))) / C :=
      (le_div_iff₀ hC_pos).2 hStepBound'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hScaledDropZero :
      Tendsto (fun i ↦ (1 / C) * (f (A (s i)) - f (A (s i + 1)))) atTop (nhds 0) := by
    -- Fixed positive rescaling preserves the reindexed objective-drop limit.
    simpa [C, mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / C) atTop (nhds (1 / C))).mul
        hDropZeroSub)
  have hStepNormZero :
      Tendsto (fun i ↦ ‖RestrictedBroydenMethod.step A (s i)‖) atTop (nhds 0) := by
    -- Squeeze the step norms below the rescaled vanishing objective drops.
    exact
      squeeze_zero'
        (Eventually.of_forall fun i ↦ norm_nonneg _)
        hStepNormBound
        hScaledDropZero
  -- Vanishing norms are exactly convergence of the step vectors to the zero vector.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hStepNormZero

/-- Helper for Chapter05 Theorem 5.4.23: if a restricted-Broyden subsequence converges and the
corresponding realized steps tend to `0`, then the one-step-shifted subsequence converges to the
same ambient limit. -/
theorem RestrictedBroydenMethod.shiftedSubsequence_tendsto_of_step_tendsto_zero
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    {xBar : Point n} {s : ℕ → ℕ}
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ A (s i + 1)) atTop (nhds xBar) := by
  have hShifted :
      Tendsto
        (fun i ↦ RestrictedBroydenMethod.step A (s i) + A (s i))
        atTop
        (nhds (0 + xBar)) :=
    -- Add the vanishing step displacement to the convergent current subsequence.
    hStepZero.add hsTendsto
  -- Rewrite the shifted iterate as the current iterate plus its realized step.
  convert hShifted using 1
  · ext i
    simp [RestrictedBroydenMethod.step]
  · simp

/-- Helper for Chapter05 Theorem 5.4.23: once a same-index restricted-Broyden subsequence and its
one-step shift stay in the source ball, vanishing realized steps and a uniform positive gradient
lower bound force the corresponding cosine observable to tend to `0`. -/
theorem RestrictedBroydenMethod.directionCos_tendsto_zero_of_ballPair_stepZero
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {s : ℕ → ℕ}
    (hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε)
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0))
    {εg : ℝ}
    (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hRatioZero :
      Tendsto
        (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionalRatio_tendsto_zero_of_ballPair_stepZero
      f D h A hB0_posDef hBallPair hStepZero
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    -- Negating the normalized directional derivative keeps the same vanishing limit.
    simpa using hRatioZero.neg
  have hMajor :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) := by
    filter_upwards [] with i
    have hCosPos :
        0 < Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
      restrictedBroyden_directionCos_pos A hB_posDef (s i)
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine factor through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hScaled :
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      calc
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))
            ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                  exact mul_le_mul_of_nonneg_right (hsLarge i) (le_of_lt hCosPos)
        _ = -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := hCosId
    have hDiv :=
      (le_div_iff₀ hεg).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
    simpa [(A.hasGradientAt (s i)).gradient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hDiv
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the localized ratio limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / εg) atTop (nhds (1 / εg))).mul
        hRatioNegZero)
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
      filter_upwards [] with i
      exact (restrictedBroyden_directionCos_pos A hB_posDef (s i)).le
    -- Squeeze the cosine observable between `0` and the vanishing ratio majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  simpa using hCosZero

/-- Helper for Chapter05 Theorem 5.4.23: once the whole restricted-Broyden run stays in the
source ball, a same-index subsequence cannot keep both the gradient norms and the cosine
observable uniformly away from `0`. -/
theorem restrictedBroyden_false_of_gradientCosLower_onBallSubsequence
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε)
    {s : ℕ → ℕ}
    (hsMono : StrictMono s)
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    False := by
  have hStepZero :
      Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) :=
    restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence
      f D h A hB0_posDef hsMono hεg hcCos hsLarge hsCos
  have hBallPair :
      ∀ᶠ i in atTop,
        A (s i) ∈ Metric.ball h.xStar h.ε ∧
          A (s i + 1) ∈ Metric.ball h.xStar h.ε := by
    filter_upwards [] with i
    exact ⟨hBall (s i), hBall (s i + 1)⟩
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionCos_tendsto_zero_of_ballPair_stepZero
      f D h A hB0_posDef hBallPair hStepZero hεg hsLarge
  have hEventuallyLt :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) < cCos :=
    hCosZero.eventually (Iio_mem_nhds hcCos)
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
  -- The fixed positive cosine lower bound contradicts the ball-local cosine decay.
  exact (not_lt_of_ge (hsCos N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient iterate cluster already lies in the
local source ball and the corresponding realized steps tend to `0`, the Wolfe curvature
inequality plus ambient gradient continuity force the normalized directional derivative to tend
to `0` along that subsequence. -/
theorem RestrictedBroydenMethod.directionalRatio_tendsto_zero_atAmbientCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0)) :
    Tendsto (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) atTop (nhds 0) := by
  let xBarD : D := ⟨xBar, h.ball_subset_domain hxBarBall⟩
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hShiftTendsto :
      Tendsto (fun i ↦ A (s i + 1)) atTop (nhds xBar) :=
    RestrictedBroydenMethod.shiftedSubsequence_tendsto_of_step_tendsto_zero
      A hsTendsto hStepZero
  have hDiffZero :
      Tendsto (fun i ↦ A.g (s i + 1) - A.g (s i)) atTop (nhds 0) := by
    -- Route correction: use the ambient-cluster gradient-difference bridge directly instead of
    -- rebuilding an `xStar`-specialized ball-pair argument.
    have hsTendstoD :
        Tendsto (fun i ↦ A (s i)) atTop (nhds (xBarD : Point n)) := by
      simpa [xBarD] using hsTendsto
    have hShiftTendstoD :
        Tendsto (fun i ↦ A (s i + 1)) atTop (nhds (xBarD : Point n)) := by
      simpa [xBarD] using hShiftTendsto
    exact
      RestrictedBroydenMethod.ambientGradientDiff_tendsto_zero_atCluster
        f D h A hsTendstoD hShiftTendstoD
  rcases wolfePowellParameters_iff.mp (inferInstance : WolfePowellParameters A.rho A.sigma) with
    ⟨_, _, hSigma_lt_one⟩
  have hOneSubSigmaPos : 0 < 1 - A.sigma := by
    linarith
  have hMajor :
      ∀ᶠ i in atTop,
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖ := by
    filter_upwards [] with i
    have hDescent :
        inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
      -- Positive definiteness keeps the localized search direction a strict descent direction.
      simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
        A.direction_isDescentDirectionAt (hB_posDef (s i))
    have hdPos : 0 < ‖A.d (s i)‖ := by
      exact norm_pos_iff.mpr <| by
        intro hdZero
        simpa [hdZero] using hDescent
    have hCurv :
        A.sigma * inner ℝ (gradient f (A (s i))) (A.d (s i)) ≤
          inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) := by
      simpa [dotProduct_eq_inner_local, real_inner_comm,
        (A.hasGradientAt (s i)).gradient, (A.hasGradientAt (s i + 1)).gradient] using
        A.curvature (s i)
    have hDiffLower :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) := by
      have hDiffEq :
          inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) =
            inner ℝ (gradient f (A (s i + 1))) (A.d (s i)) -
              inner ℝ (gradient f (A (s i))) (A.d (s i)) := by
        rw [inner_sub_left, (A.hasGradientAt (s i + 1)).gradient, (A.hasGradientAt (s i)).gradient]
      rw [hDiffEq]
      linarith
    have hDiffNorm :
        inner ℝ (A.g (s i + 1) - A.g (s i)) (A.d (s i)) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      real_inner_le_norm _ _
    have hBoundRaw :
        (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)))) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ * ‖A.d (s i)‖ :=
      le_trans hDiffLower hDiffNorm
    have hDiv :
        -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) ≤
          ‖A.g (s i + 1) - A.g (s i)‖ / (1 - A.sigma) := by
      have hMul :
          (1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) ≤
            ‖A.g (s i + 1) - A.g (s i)‖ := by
        have hScaled :
            ((1 - A.sigma) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i))))) /
                ‖A.d (s i)‖ ≤
              ‖A.g (s i + 1) - A.g (s i)‖ := by
          exact (div_le_iff₀ hdPos).2 <| by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hBoundRaw
        simpa [neg_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
      exact (le_div_iff₀ hOneSubSigmaPos).2 <| by simpa [mul_comm] using hMul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  have hDiffNormZero :
      Tendsto (fun i ↦ ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Norm continuity turns the ambient gradient-difference limit into a scalar majorant.
    simpa using hDiffZero.norm
  have hMajorZero :
      Tendsto (fun i ↦ (1 / (1 - A.sigma)) * ‖A.g (s i + 1) - A.g (s i)‖) atTop (nhds 0) := by
    -- Fixed scalar multiples preserve the same-index ambient gradient-difference limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (1 / (1 - A.sigma))) atTop (nhds (1 / (1 - A.sigma)))).mul
        hDiffNormZero)
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖) := by
      filter_upwards [] with i
      have hDescent :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) < 0 := by
        -- Positive definiteness keeps the localized search direction a strict descent direction.
        simpa [isDescentDirectionAt_iff, (A.hasGradientAt (s i)).gradient] using
          A.direction_isDescentDirectionAt (hB_posDef (s i))
      have hdPos : 0 < ‖A.d (s i)‖ := by
        exact norm_pos_iff.mpr <| by
          intro hdZero
          simpa [hdZero] using hDescent
      have hDivNeg :
          inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖ < 0 :=
        div_neg_of_neg_of_pos hDescent hdPos
      linarith
    -- Squeeze the normalized directional derivative between `0` and the vanishing curvature
    -- majorant at the ambient cluster.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  -- Negating the ratio recovers the textbook normalized directional derivative itself.
  simpa using hRatioNegZero.neg

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient iterate cluster already lies in the
local source ball, a same-index large-gradient subsequence with vanishing realized steps has
its cosine observable tending to `0`. -/
theorem RestrictedBroydenMethod.directionCos_tendsto_zero_atAmbientCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hStepZero : Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0))
    {εg : ℝ}
    (hεg : 0 < εg)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    Tendsto
      (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
      atTop
      (nhds 0) := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hRatioZero :
      Tendsto
        (fun i ↦ inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionalRatio_tendsto_zero_atAmbientCluster
      f D h A hB0_posDef hxBarBall hsTendsto hStepZero
  have hRatioNegZero :
      Tendsto
        (fun i ↦ -(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖))
        atTop
        (nhds 0) := by
    -- Negating the normalized directional derivative keeps the same vanishing limit.
    simpa using hRatioZero.neg
  have hMajor :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)) := by
    filter_upwards [] with i
    have hCosPos :
        0 < Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) :=
      restrictedBroyden_directionCos_pos A hB_posDef (s i)
    have hCosId :
        ‖A.g (s i)‖ * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) =
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      -- Rewrite the cosine factor through the normalized directional derivative.
      simpa [(A.hasGradientAt (s i)).gradient] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f (A (s i)) (A.d (s i))
    have hScaled :
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) ≤
          -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := by
      calc
        εg * Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))
            ≤ ‖A.g (s i)‖ *
                Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
                  exact mul_le_mul_of_nonneg_right (hsLarge i) (le_of_lt hCosPos)
        _ = -(inner ℝ (A.g (s i)) (A.d (s i)) / ‖A.d (s i)‖) := hCosId
    have hDiv :=
      (le_div_iff₀ hεg).2 <| by simpa [mul_comm, mul_left_comm, mul_assoc] using hScaled
    simpa [(A.hasGradientAt (s i)).gradient, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using hDiv
  have hMajorZero :
      Tendsto
        (fun i ↦ (1 / εg) * (-(inner ℝ (gradient f (A (s i))) (A.d (s i)) / ‖A.d (s i)‖)))
        atTop
        (nhds 0) := by
    -- Fixed scalar multiples preserve the ambient-cluster ratio limit.
    simpa [mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / εg) atTop (nhds (1 / εg))).mul
        hRatioNegZero)
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) := by
    have hNonneg :
        ∀ᶠ i in atTop,
          0 ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) := by
      filter_upwards [] with i
      exact (restrictedBroyden_directionCos_pos A hB_posDef (s i)).le
    -- Squeeze the cosine observable between `0` and the vanishing ratio majorant.
    exact squeeze_zero' hNonneg hMajor hMajorZero
  simpa using hCosZero

/-- Helper for Chapter05 Theorem 5.4.23: if the next-gradient quotient is not little-`o` of the
current ambient gradient norm, then a strictly increasing subsequence carries a fixed positive
lower bound for that quotient. -/
lemma exists_badNextGradientSubsequence_of_not_isLittleO
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f)
    (hNot :
      ¬ ((fun k ↦ ‖A.g (k + 1)‖) =o[atTop] fun k ↦ ‖gradient f (A k)‖)) :
    ∃ c > 0, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ i : ℕ, c * ‖gradient f (A (s i))‖ ≤ ‖A.g (s i + 1)‖ := by
  rw [isLittleO_iff] at hNot
  push_neg at hNot
  rcases hNot with ⟨c, hc, hFail⟩
  have hFreq :
      ∃ᶠ k : ℕ in atTop, c * ‖gradient f (A k)‖ < ‖A.g (k + 1)‖ := by
    simpa [not_le, mul_comm] using hFail
  obtain ⟨s, hsMono, hsBad⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨c, hc, s, hsMono, ?_⟩
  intro i
  exact (hsBad i).le

/-- Helper for Chapter05 Theorem 5.4.23: once a large-gradient subsequence with a uniform cosine
lower bound already converges to an ambient cluster inside the local source ball, the ambient
cluster cosine-decay theorem contradicts that fixed positive lower cosine barrier. -/
theorem restrictedBroyden_false_of_gradientCosLower_atAmbientCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    {xBar : Point n} {s : ℕ → ℕ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hsMono : StrictMono s)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    {εg cCos : ℝ}
    (hεg : 0 < εg)
    (hcCos : 0 < cCos)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖)
    (hsCos :
      ∀ i : ℕ, cCos ≤ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i)))) :
    False := by
  have hStepZero :
      Tendsto (fun i ↦ RestrictedBroydenMethod.step A (s i)) atTop (nhds 0) :=
    restrictedBroyden_stepTendsto_zero_of_gradientCosLowerSubsequence
      f D h A hB0_posDef hsMono hεg hcCos hsLarge hsCos
  have hCosZero :
      Tendsto
        (fun i ↦ Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))))
        atTop
        (nhds 0) :=
    RestrictedBroydenMethod.directionCos_tendsto_zero_atAmbientCluster
      f D h A hB0_posDef hxBarBall hsTendsto hStepZero hεg hsLarge
  have hEventuallyLt :
      ∀ᶠ i in atTop,
        Real.cos (InnerProductGeometry.angle (A.d (s i)) (-A.g (s i))) < cCos :=
    hCosZero.eventually (Iio_mem_nhds hcCos)
  rcases Filter.eventually_atTop.1 hEventuallyLt with ⟨N, hN⟩
  -- The fixed positive cosine lower bound contradicts the ambient-cluster cosine decay.
  exact (not_lt_of_ge (hsCos N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: a domain-valued cluster carrying a uniform positive
lower bound on the recorded gradient norms cannot be stationary. -/
theorem restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBound
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : D} {s : ℕ → ℕ} {εg : ℝ}
    (hεg : 0 < εg)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds (xBar : Point n)))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    gradient f (xBar : Point n) ≠ 0 := by
  intro hGradZero
  have hGradTendsto :
      Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f (xBar : Point n))) :=
    restrictedBroyden_gradientSubsequence_tendsto_gradientAtCluster f D h A hsTendsto
  have hNormZero :
      Tendsto (fun i ↦ ‖A.g (s i)‖) atTop (nhds 0) := by
    -- A stationary cluster would force the same subsequence of recorded gradient norms to vanish.
    simpa [hGradZero] using hGradTendsto.norm
  have hEventuallySmall :
      ∀ᶠ i in atTop, ‖A.g (s i)‖ < εg :=
    hNormZero.eventually (Iio_mem_nhds hεg)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
  exact (not_lt_of_ge (hsLarge N)) (hN N le_rfl)

/-- Helper for Chapter05 Theorem 5.4.23: once an ambient cluster point is known to lie in the
open source ball, the domain-valued nonstationarity lemma applies without changing the cluster
or the gradient lower-bound data. -/
theorem restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBound_atAmbientBallCluster
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    {xBar : Point n} {s : ℕ → ℕ} {εg : ℝ}
    (hxBarBall : xBar ∈ Metric.ball h.xStar h.ε)
    (hεg : 0 < εg)
    (hsTendsto : Tendsto (fun i ↦ A (s i)) atTop (nhds xBar))
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    gradient f xBar ≠ 0 := by
  let xBarD : D := ⟨xBar, h.ball_subset_domain hxBarBall⟩
  -- Repackage the ambient ball cluster as a domain-owned cluster and reuse the canonical
  -- nonstationarity lemma.
  simpa [xBarD] using
    restrictedBroyden_clusterGradient_ne_zero_of_gradNormLowerBound
      f D h A hεg (xBar := xBarD) hsTendsto hsLarge

/-- Helper for Chapter05 Theorem 5.4.23: under the localized Wolfe-Powell start condition, every
large-gradient subsequence has a further cluster subsequence whose iterate limit lies in the
closed source ball and whose normalized direction and gradient traces still converge. -/
theorem restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterData
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ} (hsMono : StrictMono s)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    ∃ xBar uBar vBar : Point n, ∃ t : ℕ → ℕ,
      StrictMono t ∧
      xBar ∈ Metric.closedBall h.xStar h.ε ∧
      Tendsto (fun i ↦ A (t i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (t i)‖)⁻¹ • A.d (t i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (t i)‖)⁻¹ • A.g (t i)) atTop (nhds vBar) ∧
      ∀ i : ℕ, εg ≤ ‖A.g (t i)‖ := by
  have hB_posDef : ∀ k : ℕ, (A.B k).PosDef :=
    A.matrices_posDef_of_initial_posDef hB0_posDef
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe f D h A hB0_posDef hStartLevel_local
  have hBounded : ∃ R > 0, ∀ k : ℕ, A k ∈ Metric.closedBall h.xStar R := by
    refine ⟨h.ε, h.ε_pos, ?_⟩
    intro k
    -- The global ball localization supplies the compact closed-ball witness demanded by the
    -- ambient extractor.
    exact Metric.mem_closedBall.mpr <| le_of_lt <| by
      simpa [Metric.mem_ball] using hBall k
  obtain ⟨xBar, uBar, vBar, t, htMono, htTendsto, huTendsto, hvTendsto, htLarge⟩ :=
    restrictedBroyden_largeGradientSubsequence_hasAmbientClusterLimits
      A hBounded hB_posDef hεg hsMono hsLarge
  have hClosed : IsClosed (Metric.closedBall h.xStar h.ε) :=
    Metric.isClosed_closedBall
  have hEventuallyClosed :
      ∀ᶠ i in atTop, A (t i) ∈ Metric.closedBall h.xStar h.ε := by
    filter_upwards [] with i
    -- Every term of the extracted subsequence still lies in the original open source ball.
    exact Metric.mem_closedBall.mpr <| le_of_lt <| by
      simpa [Metric.mem_ball] using hBall (t i)
  have hxBarClosed : xBar ∈ Metric.closedBall h.xStar h.ε :=
    hClosed.mem_of_tendsto htTendsto hEventuallyClosed
  exact ⟨xBar, uBar, vBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto, htLarge⟩

/-- Helper for Chapter05 Theorem 5.4.23: the closed-ball compactness package can be strengthened
with an actual gradient limit on the extracted actual indices, and the uniform gradient lower
bound keeps that limit nonzero. -/
theorem restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterWithGradientLimit
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hB0_posDef : A.B0.PosDef)
    (hStartLevel_local :
      lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    {εg : ℝ} (hεg : 0 < εg)
    {s : ℕ → ℕ} (hsMono : StrictMono s)
    (hsLarge : ∀ i : ℕ, εg ≤ ‖A.g (s i)‖) :
    ∃ xBar uBar vBar gBar : Point n, ∃ t : ℕ → ℕ,
      StrictMono t ∧
      xBar ∈ Metric.closedBall h.xStar h.ε ∧
      Tendsto (fun i ↦ A (t i)) atTop (nhds xBar) ∧
      Tendsto (fun i ↦ (‖A.d (t i)‖)⁻¹ • A.d (t i)) atTop (nhds uBar) ∧
      Tendsto (fun i ↦ (‖A.g (t i)‖)⁻¹ • A.g (t i)) atTop (nhds vBar) ∧
      Tendsto (fun i ↦ A.g (t i)) atTop (nhds gBar) ∧
      gBar ≠ 0 ∧
      ∀ i : ℕ, εg ≤ ‖A.g (t i)‖ := by
  obtain ⟨xBar, uBar, vBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto, htLarge⟩ :=
    restrictedBroyden_largeGradientSubsequence_hasClosedBallClusterData
      f D h A hB0_posDef hStartLevel_local hεg hsMono hsLarge
  have hBall : ∀ k : ℕ, A k ∈ Metric.ball h.xStar h.ε :=
    restrictedBroyden_iterates_mem_ball_of_localWolfe f D h A hB0_posDef hStartLevel_local
  obtain ⟨L, hLip⟩ := restrictedBroyden_gradient_lipschitzOn_ball f D h
  have hGradCauchy : CauchySeq (fun i ↦ A.g (t i)) := by
    have hIterateCauchy : CauchySeq (fun i ↦ A (t i)) :=
      htTendsto.cauchySeq
    have hGradEq :
        (fun i ↦ A.g (t i)) = fun i ↦ gradient f (A (t i)) := by
      funext i
      simpa using (A.hasGradientAt (t i)).gradient.symm
    -- The source-ball Lipschitz bound transports the iterate Cauchy sequence to the gradient
    -- sequence because every extracted iterate still lies in the same ball.
    rw [hGradEq]
    exact hLip.cauchySeq_comp hIterateCauchy <| by
      intro y hy
      rcases hy with ⟨i, rfl⟩
      exact hBall (t i)
  obtain ⟨gBar, hgBarTendsto⟩ := cauchySeq_tendsto_of_complete hGradCauchy
  have hgBar_ne : gBar ≠ 0 := by
    intro hgBar
    have hEventuallySmall :
        ∀ᶠ i in atTop, ‖A.g (t i)‖ < εg := by
      have hNormZero :
          Tendsto (fun i ↦ ‖A.g (t i)‖) atTop (nhds 0) := by
        simpa [hgBar] using hgBarTendsto.norm
      exact hNormZero.eventually (Iio_mem_nhds hεg)
    rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨N, hN⟩
    exact (not_lt_of_ge (htLarge N)) (hN N le_rfl)
  exact
    ⟨xBar, uBar, vBar, gBar, t, htMono, hxBarClosed, htTendsto, huTendsto, hvTendsto,
      hgBarTendsto, hgBar_ne, htLarge⟩

/-- Helper for Chapter05 Theorem 5.4.23: a positive-definite matrix admits a trace-based
quadratic window on Euclidean space. The constants are enlarged by `max _ 1` so both bounds stay
strictly positive even in degenerate finite-index edge cases. -/
theorem posDefQuadraticWindow_of_trace
    (B : MatrixN n) (hB : B.PosDef) :
    ∃ mB > 0, ∃ MB > 0, ∀ u : Point n,
      mB * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin B u) ∧
        dotProduct u (Matrix.toEuclideanLin B u) ≤ MB * ‖u‖ ^ (2 : ℕ) := by
  let mB : ℝ := (max (Matrix.trace B⁻¹) 1)⁻¹
  let MB : ℝ := max (Matrix.trace B) 1
  have hmB_pos : 0 < mB := by
    -- The enlarged inverse-trace denominator is at least `1`, so its reciprocal is positive.
    dsimp [mB]
    positivity
  have hMB_pos : 0 < MB := by
    -- The enlarged trace constant is at least `1`, hence strictly positive.
    dsimp [MB]
    positivity
  refine ⟨mB, hmB_pos, MB, hMB_pos, ?_⟩
  intro u
  constructor
  · have hBase :
        ‖u‖ ^ (2 : ℕ) ≤
          Matrix.trace B⁻¹ * dotProduct u (Matrix.toEuclideanLin B u) := by
      have hDet : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB.det_pos)
      have hInvInv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv (A := B) hDet
      -- Rewrite the source lower bound through `(B⁻¹)⁻¹ = B` once so the quadratic form is on
      -- the ambient Hessian spelling `B`.
      simpa [hInvInv] using
        normSq_le_trace_mul_inverseQuadratic_of_posDef
          (B := B⁻¹)
          hB.inv
          u
    have hEnlarged :
        ‖u‖ ^ (2 : ℕ) ≤
          max (Matrix.trace B⁻¹) 1 * dotProduct u (Matrix.toEuclideanLin B u) := by
      -- Enlarging the trace coefficient preserves the same lower bound.
      have hQuadNonneg :
          0 ≤ dotProduct u (Matrix.toEuclideanLin B u) := by
        exact hB.posSemidef.dotProduct_mulVec_nonneg u
      exact le_trans hBase <|
        mul_le_mul_of_nonneg_right
          (le_max_left (Matrix.trace B⁻¹) 1)
          hQuadNonneg
    have hDiv :
        ‖u‖ ^ (2 : ℕ) / max (Matrix.trace B⁻¹) 1 ≤
          dotProduct u (Matrix.toEuclideanLin B u) := by
      exact (div_le_iff₀ (show 0 < max (Matrix.trace B⁻¹) 1 by positivity)).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hEnlarged
    simpa [mB, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
  · have hBase :
        dotProduct u (Matrix.toEuclideanLin B u) ≤ Matrix.trace B * ‖u‖ ^ (2 : ℕ) :=
      quadraticForm_le_trace_mul_normSq_of_posDefEuclidean B hB u
    -- Enlarging the trace coefficient preserves the same upper quadratic window.
    exact le_trans hBase <| by
      gcongr
      exact le_max_left (Matrix.trace B) 1

open RestrictedBroydenAnalysis

/-- Theorem 5.4.23 with a local sublevel condition. The Armijo parameter
is below one half, and the two unit-step tests have priority as prescribed
by (5.4.30)–(5.4.33). The positive secant conditions of the run model
exclude a run which has already stopped at a stationary point. -/
theorem restrictedBroyden_qSuperlinear_of_localWolfePowell
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenMethod D f)
    (hStartLevel_local : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    (hB0_posDef : A.B0.PosDef) (hρ : A.rho < 1/2) (hfirst : A.UnitFirst) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have hs := wolfe_search A hB0_posDef
  have hr := local_region h _ (objective_mono _ hs) hStartLevel_local
  exact wolfe_rate h A hB0_posDef hr.secants hρ hfirst

/-- Theorem 5.4.23 on ℝⁿ. A bounded sublevel set follows from uniform
convexity. The Hessian Lipschitz bound is required only near the solution. -/
theorem restrictedBroyden_qSuperlinear_of_wolfePowell
    (f : Point n → ℝ)
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions Set.univ f)
    (A : RestrictedBroydenMethod Set.univ f)
    (hB0_posDef : A.B0.PosDef) (hρ : A.rho < 1/2) (hfirst : A.UnitFirst) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have hs := wolfe_search A hB0_posDef
  have hr := global_region h A.toRestrictedBroydenRun rfl (objective_mono _ hs)
  exact wolfe_rate h A hB0_posDef hr.secants hρ hfirst

end Chapter05Theorem5423
