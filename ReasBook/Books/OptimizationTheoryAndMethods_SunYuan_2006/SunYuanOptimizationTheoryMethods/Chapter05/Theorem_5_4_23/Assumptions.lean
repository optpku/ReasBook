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
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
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

/-- A `C²` objective on a convex domain has the local superlinear-convergence assumptions for the
restricted Broyden class when `xStar` is a local minimizer, the Hessian field is represented by
an explicit matrix field `hessian`, the quadratic form `u ↦ uᵀ (hessian x) u` is bounded below
uniformly by `m * ‖u‖²` on `D`, and the Hessian field is Lipschitz on a ball about `xStar`. -/
structure HasRestrictedBroydenLocalSuperlinearAssumptions
    (D : Set (Point n)) (f : Point n → ℝ) where
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 2 f D
  xStar : Point n
  xStar_mem : xStar ∈ D
  isLocalMin : IsLocalMin f xStar
  hessian : Point n → MatrixN n
  hessian_hasFDerivAt :
    ∀ x ∈ D,
      HasFDerivAt (gradient f)
        (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (hessian x)))
        x
  m : ℝ
  m_pos : 0 < m
  uniform_convex :
    ∀ x ∈ D, ∀ u : Point n,
      m * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin (hessian x) u)
  ε : ℝ
  ε_pos : 0 < ε
  ball_subset_domain : Metric.ball xStar ε ⊆ D
  γ : ℝ
  hessian_lipschitz :
    ∀ x xBar,
      x ∈ Metric.ball xStar ε →
      xBar ∈ Metric.ball xStar ε →
      ‖hessian xBar - hessian x‖ ≤ γ * ‖xBar - x‖

/-- Membership in `HasRestrictedBroydenLocalSuperlinearAssumptions D f` is membership in the
ambient domain `D`. -/
instance instMembershipPointHasRestrictedBroydenLocalSuperlinearAssumptions
    {D : Set (Point n)} {f : Point n → ℝ} :
    Membership (Point n) (HasRestrictedBroydenLocalSuperlinearAssumptions D f) where
  mem _ x := x ∈ D

namespace HasRestrictedBroydenLocalSuperlinearAssumptions

@[simp] theorem mem_iff
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) (x : Point n) :
    x ∈ h ↔ x ∈ D :=
  Iff.rfl

@[simp] theorem mem_xStar
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    h.xStar ∈ h :=
  h.xStar_mem

/-- The distinguished local minimizer `xStar` from the restricted-Broyden assumption package,
viewed as a point of `D`. -/
def xStarInDomain
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) : D :=
  ⟨h.xStar, h.xStar_mem⟩

@[simp] theorem coe_xStarInDomain
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ((xStarInDomain h : D) : Point n) = h.xStar :=
  rfl

@[simp] theorem xStarInDomain_mem
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    (xStarInDomain h : Point n) ∈ D :=
  h.xStar_mem

/-- Source-semantic expansion of
`HasRestrictedBroydenLocalSuperlinearAssumptions D f`. -/
theorem spec
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    Convex ℝ D ∧
      ContDiffOn ℝ 2 f D ∧
      h.xStar ∈ D ∧
      IsLocalMin f h.xStar ∧
      (∀ x ∈ D,
        HasFDerivAt (gradient f)
          (((Matrix.toEuclideanCLM : MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (h.hessian x)))
          x) ∧
      0 < h.m ∧
      (∀ x ∈ D, ∀ u : Point n,
        h.m * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u (Matrix.toEuclideanLin (h.hessian x) u)) ∧
      0 < h.ε ∧
      Metric.ball h.xStar h.ε ⊆ D ∧
      ∀ x xBar,
        x ∈ Metric.ball h.xStar h.ε →
        xBar ∈ Metric.ball h.xStar h.ε →
        ‖h.hessian xBar - h.hessian x‖ ≤ h.γ * ‖xBar - x‖ := by
  exact ⟨h.convex_domain, h.contDiffOn, h.xStar_mem, h.isLocalMin, h.hessian_hasFDerivAt,
    h.m_pos, h.uniform_convex, h.ε_pos, h.ball_subset_domain, h.hessian_lipschitz⟩

end HasRestrictedBroydenLocalSuperlinearAssumptions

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

/-- Helper for Chapter05 Theorem 5.4.23: on real Euclidean space, `dotProduct` is the inner
product with reversed arguments. This support-level spelling keeps the support files independent
from the later aggregate helper with the same mathematical content. -/
lemma dotProduct_eq_inner_assumptions (u v : Point n) :
    dotProduct u v = inner ℝ v u := by
  -- Rewrite the coordinate formula once so the support proofs can stay on the ambient
  -- inner-product surface.
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Theorem 5.4.23: the uniform-convex Hessian lower bound makes the
ambient gradient field strongly monotone along every chord of the convex domain `D`. This
support-level owner is kept in the assumptions layer so later support files do not depend on a
later aggregate declaration. -/
theorem restrictedBroyden_gradientStrongMonotoneAlongChordOnDomain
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
          rw [dotProduct_eq_inner_assumptions, map_sub, inner_sub_right, inner_sub_left,
            real_inner_comm]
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
distance to `h.xStar` by the ambient gradient norm. This companion lives in support so the
convergence support file can use it without depending on a later aggregate declaration. -/
theorem restrictedBroyden_distance_le_invMulGradientOnDomain
    (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f) :
    ∀ x ∈ D, ‖x - h.xStar‖ ≤ (1 / h.m) * ‖gradient f x‖ := by
  intro x hx
  have hGradStarZero : gradient f h.xStar = 0 := by
    -- The distinguished local minimizer is stationary.
    rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]
  have hmono :
      h.m * ‖x - h.xStar‖ ^ (2 : ℕ) ≤
        dotProduct (gradient f x - gradient f h.xStar) (x - h.xStar) :=
    restrictedBroyden_gradientStrongMonotoneAlongChordOnDomain f D h h.xStar_mem hx
  have hquad :
      h.m * ‖x - h.xStar‖ ^ (2 : ℕ) ≤ ‖gradient f x‖ * ‖x - h.xStar‖ := by
    have hinner_le :
        inner ℝ (gradient f x - gradient f h.xStar) (x - h.xStar) ≤
          ‖gradient f x - gradient f h.xStar‖ * ‖x - h.xStar‖ :=
      real_inner_le_norm _ _
    exact le_trans hmono <| by
      simpa [dotProduct_eq_inner_assumptions, hGradStarZero, mul_comm, mul_left_comm, mul_assoc]
        using hinner_le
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

end Chapter05Theorem5423
