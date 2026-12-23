/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Holder
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Cauchy
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Fraction
import ReasLib.Optimization.LeastSquares.GaussNewton.ModelResidual
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_10
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_6
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_4
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_3_9
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_3
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.EventuallyGaussNewtonTailBridge
import SunYuanOptimizationTheoryMethods.Chapter07.Notation_7_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_4
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_7

noncomputable section

open Filter
open scoped LeastSquares Matrix.Norms.L2Operator

section

variable {m n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

/-- Auxiliary predicate for the stronger exact-subproblem variant of Chapter07 Exercise 7.4:
every accepted Step-3 trust-region subproblem is solved exactly. -/
def TrustRegionLevenbergMarquardtAlgorithm.AcceptedStepsSolveSubproblems
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) : Prop :=
  ∀ k : ℕ, ∀ hk : run.activeAt k,
    (run.subproblem k (run.acceptIndex k) hk (le_rfl)).IsSolution
      (run.step k (run.acceptIndex k))

/-- Helper for Chapter07 Exercise 7.4: `run.AcceptedStepsSolveSubproblems` expands to exact
optimality of each accepted Step-3 trust-region subproblem. -/
theorem TrustRegionLevenbergMarquardtAlgorithm.acceptedStepsSolveSubproblems_iff
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    run.AcceptedStepsSolveSubproblems ↔
      ∀ k : ℕ, ∀ hk : run.activeAt k,
        (run.subproblem k (run.acceptIndex k) hk (le_rfl)).IsSolution
          (run.step k (run.acceptIndex k)) :=
  Iff.rfl


private lemma residualJacobianClm_eq_fderiv
    (r : Point → ResidualVector)
    (x : Point) :
    (Matrix.toEuclideanLin (residualJacobianMatrix r x)).toContinuousLinearMap =
      fderiv ℝ r x := by
  let pointBasis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let residualBasis := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  -- Compare the Jacobian matrix and the derivative through their pointwise actions.
  have hToLin :
      Matrix.toEuclideanLin (residualJacobianMatrix r x) = (fderiv ℝ r x).toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    dsimp [pointBasis, residualBasis, residualJacobianMatrix]
    exact Matrix.toLin_toMatrix pointBasis residualBasis (fderiv ℝ r x).toLinearMap
  ext v i
  simpa using congrArg (fun z : ResidualVector ↦ z i) <|
    congrArg (fun L : Point →ₗ[ℝ] ResidualVector ↦ L v) hToLin

private lemma trustRegionLmGaussNewtonPosDefAtLimit
    (r : Point → ResidualVector)
    (xStar : Point)
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0) :
    (gaussNewtonNormalMatrix r xStar).PosDef := by
  have hEq : G[r](xStar) = gaussNewtonNormalMatrix r xStar := by
    calc
      G[r](xStar) = gaussNewtonNormalMatrix r xStar + S[r](xStar) := by
        simp [leastSquaresHessianMatrix, gaussNewtonNormalMatrix_eq]
      _ = gaussNewtonNormalMatrix r xStar := by
        simp [hCorrectionVanishes]
  rw [← hEq]
  exact hHessianPosDef

private lemma trustRegionLmGaussNewton_exists_positive_smallestSpectrum
    (r : Point → ResidualVector)
    (xStar : Point)
    (hNonempty : Nonempty (Fin n))
    (hPosDef : (gaussNewtonNormalMatrix r xStar).PosDef) :
    ∃ lam > 0, IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam := by
  classical
  let s : Set ℝ := Set.range (posDefEigenvalues (gaussNewtonNormalMatrix r xStar) hPosDef)
  have hFinite : s.Finite := by
    simpa [s] using
      (Set.finite_range (posDefEigenvalues (gaussNewtonNormalMatrix r xStar) hPosDef))
  have hRangeNonempty : s.Nonempty := by
    let i0 : Fin n := Classical.choice hNonempty
    exact ⟨posDefEigenvalues (gaussNewtonNormalMatrix r xStar) hPosDef i0, ⟨i0, rfl⟩⟩
  obtain ⟨lam, hLeast⟩ := hFinite.isCompact.exists_isLeast hRangeNonempty
  have hLamPos : 0 < lam := by
    rcases (show lam ∈ s from hLeast.1) with ⟨i, hi⟩
    rw [← hi]
    simpa [posDefEigenvalues_def] using hPosDef.eigenvalues_pos i
  have hSpectrum :
      spectrum ℝ (gaussNewtonNormalMatrix r xStar) =
        Set.range (posDefEigenvalues (gaussNewtonNormalMatrix r xStar) hPosDef) := by
    simpa [posDefEigenvalues_def] using hPosDef.isHermitian.spectrum_eq_image_range
  refine ⟨lam, hLamPos, ?_⟩
  rw [hSpectrum]
  simpa [s] using hLeast

private lemma trustRegionLmGaussNewton_rootQuadraticLower
    (r : Point → ResidualVector)
    (xStar : Point)
    {lam : ℝ}
    (hSmallest :
      IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam)
    (hLamPos : 0 < lam) :
    ∀ u : Point,
      lam * ‖u‖ ^ (2 : ℕ) ≤
        dotProduct u ((gaussNewtonNormalMatrix r xStar).mulVec u) := by
  let A : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r xStar
  have hPosSemidef : A.PosSemidef := by
    -- The frozen Gauss-Newton matrix is a Gram matrix.
    simpa [A, gaussNewtonNormalMatrix_eq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (J[r](xStar)))
  have hAUnit : IsUnit A := by
    -- A positive least spectral value excludes `0` from the spectrum.
    apply (spectrum.zero_notMem_iff ℝ).mp
    intro hZero
    exact (not_le_of_gt hLamPos) (hSmallest.2 hZero)
  have hPosDef : A.PosDef := (Matrix.PosSemidef.posDef_iff_isUnit hPosSemidef).2 hAUnit
  have hLeastPosDef :
      IsLeast (Set.range (posDefEigenvalues A hPosDef)) lam := by
    have hSpectrum :
        spectrum ℝ A = Set.range (posDefEigenvalues A hPosDef) := by
      simpa [posDefEigenvalues_def] using hPosDef.isHermitian.spectrum_eq_image_range
    rw [← hSpectrum]
    exact hSmallest
  intro u
  by_cases hu : u = 0
  · -- The zero direction makes both sides vanish.
    subst hu
    simp
  · have hRay :=
      leastPosDefEigenvalue_le_euclideanRayleighQuotient A hPosDef lam hLeastPosDef u hu
    have huSqPos : 0 < ‖u‖ ^ (2 : ℕ) := by
      exact pow_pos (norm_pos_iff.mpr hu) 2
    have hInner :
        lam * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (Matrix.toEuclideanLin A u) u := by
      exact (le_div_iff₀ huSqPos).mp hRay
    simpa [A, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hInner

private lemma trustRegionLmResidualContDiffOnBall
    (r : Point → ResidualVector)
    (xStar : Point)
    (hResidualC2At : ContDiffAt ℝ 2 r xStar) :
    ∃ δ > 0, ContDiffOn ℝ 2 r (Metric.ball xStar δ) := by
  have hResidualC2Nhds : ∃ s ∈ nhds xStar, ContDiffOn ℝ 2 r s := by
    -- Convert the pointwise `ContDiffAt` hypothesis into a neighborhood statement first.
    simpa using hResidualC2At.contDiffOn le_rfl (by simp)
  rcases hResidualC2Nhds with ⟨s, hsNhd, hsC2⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨δ, hδ, hBallSubset⟩
  -- Then shrink the neighborhood form to a metric ball centered at `xStar`.
  exact ⟨δ, hδ, hsC2.mono hBallSubset⟩

private lemma trustRegionLmResidualJacobianNeighborhoodLipschitz
    (r : Point → ResidualVector)
    (xStar : Point)
    (hResidualC2At : ContDiffAt ℝ 2 r xStar) :
    NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar := by
  have hFDerivC1At :
      ContDiffAt ℝ 1 (fun z : Point ↦ fderiv ℝ r z) xStar := by
    -- Route correction: differentiate the local `C²` residual map once and extract the
    -- neighborhood Lipschitz control directly from the generic `C¹`-implies-local-Lipschitz API.
    simpa using hResidualC2At.fderiv_right_succ
  rcases hFDerivC1At.exists_lipschitzOnWith with ⟨K, t, ht, hLip⟩
  rcases Metric.mem_nhds_iff.mp ht with ⟨δ, hδ, hBallSubset⟩
  let M : ℝ := max (K : ℝ) 1
  have hM_pos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨⟨δ, hδ⟩, ⟨M, hM_pos⟩, ?_⟩
  intro x y hx hy
  have hLipClm :
      ‖fderiv ℝ r x - fderiv ℝ r y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    have hLipDist :
        dist (fderiv ℝ r x) (fderiv ℝ r y) ≤ (K : ℝ) * dist x y := by
      exact
        (lipschitzOnWith_iff_dist_le_mul.mp hLip)
          x (hBallSubset hx) y (hBallSubset hy)
    simpa [dist_eq_norm] using hLipDist
  -- Move the operator-field estimate back through `Matrix.toEuclideanLin`.
  calc
    ‖residualJacobianMatrix r x - residualJacobianMatrix r y‖
        = ‖(Matrix.toEuclideanLin
              (residualJacobianMatrix r x - residualJacobianMatrix r y)).toContinuousLinearMap‖ := by
            simp [Matrix.l2_opNorm_def]
    _ = ‖fderiv ℝ r x - fderiv ℝ r y‖ := by
          have hJacobianSub :
              (Matrix.toEuclideanLin
                  (residualJacobianMatrix r x - residualJacobianMatrix r y)).toContinuousLinearMap =
                (Matrix.toEuclideanLin (residualJacobianMatrix r x)).toContinuousLinearMap -
                  (Matrix.toEuclideanLin (residualJacobianMatrix r y)).toContinuousLinearMap := by
            ext v i
            simp
          rw [hJacobianSub, residualJacobianClm_eq_fderiv, residualJacobianClm_eq_fderiv]
    _ = ‖fderiv ℝ r x - fderiv ℝ r y‖ := by rfl
    _ ≤ (K : ℝ) * ‖x - y‖ := hLipClm
    _ ≤ ((⟨M, hM_pos⟩ : {c : ℝ // 0 < c}) : ℝ) * ‖x - y‖ := by
          exact mul_le_mul_of_nonneg_right (by
            dsimp [M]
            exact le_max_left _ _) (norm_nonneg _)

private lemma trustRegionLm_matrixAction_norm_le
    (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Point) :
    ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
  -- Move once to the continuous-linear-map avatar where the operator norm bound is canonical.
  calc
    ‖Matrix.toEuclideanLin A u‖
        = ‖((Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point) A) u‖ := by
            rfl
    _ ≤ ‖((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point) A)‖ * ‖u‖ := by
          exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖u‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]

private lemma trustRegionLm_quadraticForm_abs_le
    (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Point) :
    |dotProduct u (A.mulVec u)| ≤ ‖A‖ * ‖u‖ ^ (2 : ℕ) := by
  have hApply :
      ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ :=
    trustRegionLm_matrixAction_norm_le A u
  -- Convert once to the Euclidean inner product and then apply Cauchy-Schwarz.
  calc
    |dotProduct u (A.mulVec u)|
        = |inner ℝ u (Matrix.toEuclideanLin A u)| := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanLin A u‖ := by
          exact abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := by
          gcongr
    _ = ‖A‖ * ‖u‖ ^ (2 : ℕ) := by
          ring

private lemma trustRegionLm_localGaussNewtonPerturbationBound
    (r : Point → ResidualVector)
    (xStar : Point)
    (hJacobianLip :
      NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar) :
    ∃ δ > 0, ∃ c > 0, ∀ y : Point,
      y ∈ Metric.ball xStar δ →
        ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ ≤
          c * ‖y - xStar‖ := by
  rcases hJacobianLip with ⟨δ, c, hJdiff⟩
  let C : ℝ := (2 * ‖J[r](xStar)‖ + c.1) * c.1
  have hC_pos : 0 < C := by
    -- The Gram coefficient is positive because the local Jacobian bound has positive slope.
    dsimp [C]
    have hFront : 0 < 2 * ‖J[r](xStar)‖ + c.1 := by
      have hNorm : 0 ≤ ‖J[r](xStar)‖ := norm_nonneg _
      linarith [c.2, hNorm]
    exact mul_pos hFront c.2
  refine ⟨min δ.1 1, lt_min δ.2 zero_lt_one, C, hC_pos, ?_⟩
  intro y hy
  have hyδ : y ∈ Metric.ball xStar δ.1 := by
    have hy' : dist y xStar < min δ.1 1 := by
      simpa [Metric.mem_ball] using hy
    simpa [Metric.mem_ball] using lt_of_lt_of_le hy' (min_le_left _ _)
  have hyOne : ‖y - xStar‖ ≤ 1 := by
    have hy' : ‖y - xStar‖ < min δ.1 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (le_of_lt hy').trans (min_le_right _ _)
  have hDelta :
      ‖J[r](y) - J[r](xStar)‖ ≤ c.1 * ‖y - xStar‖ := by
    have hxStarδ : xStar ∈ Metric.ball xStar δ.1 := by
      exact Metric.mem_ball_self δ.2
    simpa using hJdiff y xStar hyδ hxStarδ
  have hDeltaBound : ‖J[r](y) - J[r](xStar)‖ ≤ c.1 := by
    calc
      ‖J[r](y) - J[r](xStar)‖ ≤ c.1 * ‖y - xStar‖ := hDelta
      _ ≤ c.1 * 1 := by
            exact mul_le_mul_of_nonneg_left hyOne (le_of_lt c.2)
      _ = c.1 := by ring
  have hJStarNonneg : 0 ≤ ‖J[r](xStar)‖ := norm_nonneg _
  have hDeltaNonneg : 0 ≤ ‖J[r](y) - J[r](xStar)‖ := norm_nonneg _
  have hJStarPlusCNonneg : 0 ≤ ‖J[r](xStar)‖ + c.1 := by
    linarith [hJStarNonneg, c.2]
  have hJyBound : ‖J[r](y)‖ ≤ ‖J[r](xStar)‖ + c.1 := by
    -- Rewrite `J(y)` as perturbation plus the base Jacobian and apply the triangle inequality.
    have hDecomp : (J[r](y) - J[r](xStar)) + J[r](xStar) = J[r](y) := by
      exact sub_add_cancel (J[r](y)) (J[r](xStar))
    calc
      ‖J[r](y)‖ = ‖(J[r](y) - J[r](xStar)) + J[r](xStar)‖ := by rw [hDecomp]
      _ ≤ ‖J[r](y) - J[r](xStar)‖ + ‖J[r](xStar)‖ := norm_add_le _ _
      _ ≤ c.1 + ‖J[r](xStar)‖ := by
            exact add_le_add hDeltaBound le_rfl
      _ = ‖J[r](xStar)‖ + c.1 := by ring
  have hTransposeJy : ‖(J[r](y)).transpose‖ = ‖J[r](y)‖ := by
    -- The spectral norm is invariant under transpose over `ℝ`.
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (J[r](y))
  have hTransposeDelta :
      ‖(J[r](y) - J[r](xStar)).transpose‖ = ‖J[r](y) - J[r](xStar)‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (J[r](y) - J[r](xStar))
  have hTerm1 :
      ‖(J[r](y)).transpose * (J[r](y) - J[r](xStar))‖ ≤
        (‖J[r](xStar)‖ + c.1) * (c.1 * ‖y - xStar‖) := by
    calc
      ‖(J[r](y)).transpose * (J[r](y) - J[r](xStar))‖
          ≤ ‖(J[r](y)).transpose‖ * ‖J[r](y) - J[r](xStar)‖ := by
            simpa using Matrix.l2_opNorm_mul (J[r](y)).transpose (J[r](y) - J[r](xStar))
      _ = ‖J[r](y)‖ * ‖J[r](y) - J[r](xStar)‖ := by rw [hTransposeJy]
      _ ≤ (‖J[r](xStar)‖ + c.1) * ‖J[r](y) - J[r](xStar)‖ := by
            exact mul_le_mul_of_nonneg_right hJyBound hDeltaNonneg
      _ ≤ (‖J[r](xStar)‖ + c.1) * (c.1 * ‖y - xStar‖) := by
            exact mul_le_mul_of_nonneg_left hDelta hJStarPlusCNonneg
  have hTerm2 :
      ‖(J[r](y) - J[r](xStar)).transpose * J[r](xStar)‖ ≤
        ‖J[r](xStar)‖ * (c.1 * ‖y - xStar‖) := by
    calc
      ‖(J[r](y) - J[r](xStar)).transpose * J[r](xStar)‖
          ≤ ‖(J[r](y) - J[r](xStar)).transpose‖ * ‖J[r](xStar)‖ := by
            simpa using Matrix.l2_opNorm_mul (J[r](y) - J[r](xStar)).transpose (J[r](xStar))
      _ = ‖J[r](y) - J[r](xStar)‖ * ‖J[r](xStar)‖ := by rw [hTransposeDelta]
      _ ≤ (c.1 * ‖y - xStar‖) * ‖J[r](xStar)‖ := by
            exact mul_le_mul_of_nonneg_right hDelta hJStarNonneg
      _ = ‖J[r](xStar)‖ * (c.1 * ‖y - xStar‖) := by ring
  -- Keep the perturbation estimate in operator norm throughout; only the final coefficient is
  -- source-facing.
  calc
    ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖
        = ‖(J[r](y)).transpose * (J[r](y) - J[r](xStar)) +
            (J[r](y) - J[r](xStar)).transpose * J[r](xStar)‖ := by
            rw [gaussNewtonNormalMatrix_eq, gaussNewtonNormalMatrix_eq, gramMatrixDifferenceSplit]
    _ ≤ ‖(J[r](y)).transpose * (J[r](y) - J[r](xStar))‖ +
          ‖(J[r](y) - J[r](xStar)).transpose * J[r](xStar)‖ := norm_add_le _ _
    _ ≤ (‖J[r](xStar)‖ + c.1) * (c.1 * ‖y - xStar‖) +
          ‖J[r](xStar)‖ * (c.1 * ‖y - xStar‖) := by
          exact add_le_add hTerm1 hTerm2
    _ = C * ‖y - xStar‖ := by
          dsimp [C]
          ring

private lemma trustRegionLm_localGaussNewtonCoerciveQuadratic
    (r : Point → ResidualVector)
    (xStar : Point)
    (hJacobianLip :
      NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar)
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0) :
    ∃ lam0 > 0, ∃ δ > 0, ∀ y : Point,
      y ∈ Metric.ball xStar δ →
        ∀ u : Point,
          lam0 * ‖u‖ ^ (2 : ℕ) ≤
            dotProduct u ((gaussNewtonNormalMatrix r y).mulVec u) := by
  by_cases hne : Nonempty (Fin n)
  · letI : Nonempty (Fin n) := hne
    have hPosDef :
        (gaussNewtonNormalMatrix r xStar).PosDef :=
      trustRegionLmGaussNewtonPosDefAtLimit
        r xStar hHessianPosDef hCorrectionVanishes
    obtain ⟨lam, hLamPos, hSmallest⟩ :=
      trustRegionLmGaussNewton_exists_positive_smallestSpectrum
        r xStar hne hPosDef
    obtain ⟨δPerturb, hδPerturb, cPerturb, hcPerturb, hPerturb⟩ :=
      trustRegionLm_localGaussNewtonPerturbationBound r xStar hJacobianLip
    let δ : ℝ := min δPerturb (lam / (2 * cPerturb))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min hδPerturb ?_
      positivity
    refine ⟨lam / 2, by positivity, δ, hδ_pos, ?_⟩
    intro y hy u
    have hyPerturb : y ∈ Metric.ball xStar δPerturb := by
      exact Metric.ball_subset_ball (by dsimp [δ]; exact min_le_left _ _) hy
    have hySmall :
        ‖y - xStar‖ < lam / (2 * cPerturb) := by
      exact Metric.ball_subset_ball (by dsimp [δ]; exact min_le_right _ _) hy
    have hPerturbNorm :
        ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ ≤
          cPerturb * ‖y - xStar‖ :=
      hPerturb y hyPerturb
    have hPerturbHalf :
        ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ ≤ lam / 2 := by
      have hScaled :
          cPerturb * ‖y - xStar‖ ≤ cPerturb * (lam / (2 * cPerturb)) := by
        gcongr
      have hCancel :
          cPerturb * (lam / (2 * cPerturb)) = lam / 2 := by
        field_simp [hcPerturb.ne']
      exact le_trans hPerturbNorm (by simpa [hCancel] using hScaled)
    have hStarLower :
        lam * ‖u‖ ^ (2 : ℕ) ≤
          dotProduct u ((gaussNewtonNormalMatrix r xStar).mulVec u) :=
      trustRegionLmGaussNewton_rootQuadraticLower
        r xStar hSmallest hLamPos u
    have hPerturbAbs :
        |dotProduct u
            ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u)| ≤
          ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ *
            ‖u‖ ^ (2 : ℕ) :=
      trustRegionLm_quadraticForm_abs_le
        (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) u
    have hPerturbLower :
        -‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ *
            ‖u‖ ^ (2 : ℕ) ≤
          dotProduct u
            ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u) := by
      have hNeg :
          -(‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ * ‖u‖ ^ (2 : ℕ)) ≤
            dotProduct u
              ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u) :=
        neg_le_of_abs_le hPerturbAbs
      simpa [neg_mul] using hNeg
    have hSplit :
        dotProduct u ((gaussNewtonNormalMatrix r y).mulVec u) =
          dotProduct u ((gaussNewtonNormalMatrix r xStar).mulVec u) +
            dotProduct u
              ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u) := by
      -- Split the nearby quadratic form into its frozen part at `xStar` and the perturbation.
      have hMatrixSplit :
          gaussNewtonNormalMatrix r y =
            gaussNewtonNormalMatrix r xStar +
              (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) := by
        abel_nf
      have hMulVecSplit :
          (gaussNewtonNormalMatrix r y).mulVec u =
            (gaussNewtonNormalMatrix r xStar +
                (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar)).mulVec u := by
        exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec u) hMatrixSplit
      calc
        dotProduct u ((gaussNewtonNormalMatrix r y).mulVec u) =
            dotProduct u
              ((gaussNewtonNormalMatrix r xStar +
                  (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar)).mulVec u) := by
              exact congrArg (dotProduct u) hMulVecSplit
        _ = dotProduct u ((gaussNewtonNormalMatrix r xStar).mulVec u) +
              dotProduct u
                ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u) := by
              rw [Matrix.add_mulVec, dotProduct_add]
    have hNormSqNonneg : 0 ≤ ‖u‖ ^ (2 : ℕ) := by
      positivity
    calc
      (lam / 2) * ‖u‖ ^ (2 : ℕ)
          ≤ lam * ‖u‖ ^ (2 : ℕ) -
              ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ *
                ‖u‖ ^ (2 : ℕ) := by
              nlinarith
      _ ≤ dotProduct u ((gaussNewtonNormalMatrix r xStar).mulVec u) +
            dotProduct u
              ((gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar).mulVec u) := by
            nlinarith
      _ = dotProduct u ((gaussNewtonNormalMatrix r y).mulVec u) := by
            rw [hSplit]
  · letI : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro y _hy u
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    simp

private lemma trustRegionLm_hessianQuadratic_close_on_ball
    (f : Point → ℝ)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 f) :
    ∀ ⦃η : ℝ⦄, 0 < η →
      ∃ δ > 0, ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar δ → ∀ u : Point,
        |inner ℝ u (((hessianAt f z) - (hessianAt f xStar)) u)| ≤
          η * ‖u‖ ^ (2 : ℕ) := by
  intro η hη
  have hNormTendsto :
      Tendsto
        (fun z : Point ↦ ‖hessianAt f z - hessianAt f xStar‖)
        (nhds xStar)
        (nhds 0) := by
    -- The Hessian is continuous at `xStar`, so its operator-norm difference from the frozen
    -- Hessian tends to `0`.
    have hSub :
        ContinuousAt (fun z : Point ↦ hessianAt f z - hessianAt f xStar) xStar := by
      have hHessianContAt : ContinuousAt (fun z : Point ↦ hessianAt f z) xStar :=
        continuousAt_hessianAt_of_contDiffAt hObjectiveC2.contDiffAt
      exact hHessianContAt.sub continuousAt_const
    simpa using hSub.norm.tendsto
  have hNormSmall :
      {z : Point | ‖hessianAt f z - hessianAt f xStar‖ < η} ∈ nhds xStar := by
    simpa [Set.preimage, Metric.mem_ball, dist_eq_norm] using
      hNormTendsto (Metric.ball_mem_nhds 0 hη)
  rcases Metric.mem_nhds_iff.mp hNormSmall with ⟨δ, hδ_pos, hδ_small⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro z hz u
  have hz_small : ‖hessianAt f z - hessianAt f xStar‖ < η := hδ_small hz
  have hApply :
      ‖((hessianAt f z - hessianAt f xStar) u)‖ ≤
        ‖hessianAt f z - hessianAt f xStar‖ * ‖u‖ := by
    exact (hessianAt f z - hessianAt f xStar).le_opNorm u
  -- Route correction: first bound the Hessian-action defect by the operator norm, then freeze
  -- the resulting coefficient at the chosen neighborhood budget `η`.
  calc
    |inner ℝ u (((hessianAt f z) - (hessianAt f xStar)) u)| ≤
        ‖u‖ * ‖((hessianAt f z - hessianAt f xStar) u)‖ := by
          exact abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖hessianAt f z - hessianAt f xStar‖ * ‖u‖) := by
          exact mul_le_mul_of_nonneg_left hApply (norm_nonneg _)
    _ = ‖hessianAt f z - hessianAt f xStar‖ * ‖u‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring
    _ ≤ η * ‖u‖ ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_right (le_of_lt hz_small) (sq_nonneg ‖u‖)

private lemma trustRegionLm_traceIntegral_upper_on_ball
    (f : Point → ℝ)
    (xStar x0 s : Point)
    {δ η : ℝ}
    (hBallC2 : ContDiffOn ℝ 2 f (Metric.ball xStar δ))
    (hSegment : segment ℝ x0 (x0 + s) ⊆ Metric.ball xStar δ)
    (hQuadratic :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar δ →
        |inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s)| ≤
          η * ‖s‖ ^ (2 : ℕ)) :
    ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s) ≤
      (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) +
        (η / 2) * ‖s‖ ^ (2 : ℕ) := by
  have hCore :
      ContinuousOn
        (fun t : ℝ ↦ inner ℝ s ((hessianAt f (x0 + t • s)) s))
        (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hz :
        x0 + t • s ∈ Metric.ball xStar δ := by
      have hSegmentOne : segment ℝ x0 (x0 + (1 : ℝ) • s) ⊆ Metric.ball xStar δ := by
        simpa [one_smul] using hSegment
      have hMapsTo := unit_interval_trace_mapsTo_domain x0 s 1 hSegmentOne
      have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using ht
      simpa [one_smul, mul_one] using hMapsTo ht'
    have hC2t : ContDiffAt ℝ 2 f (x0 + t • s) :=
      hBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hTraceCont :
        ContinuousAt (fun z : Point ↦ inner ℝ s ((hessianAt f z) s)) (x0 + t • s) := by
      -- Restrict the continuous Hessian field to the frozen trial direction `s`.
      have hHessianContAt :
          ContinuousAt (fun z : Point ↦ hessianAt f z) (x0 + t • s) :=
        continuousAt_hessianAt_of_contDiffAt hC2t
      exact ContinuousAt.inner continuousAt_const (hHessianContAt.clm_apply continuousAt_const)
    let path : ℝ → Point := fun u ↦ x0 + u • s
    let trace : Point → ℝ := fun z ↦ inner ℝ s ((hessianAt f z) s)
    have hPathAt : ContinuousAt path t := by
      dsimp [path]
      exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hTraceAt : ContinuousAt trace (path t) := by
      simpa [path, trace] using hTraceCont
    change
      ContinuousWithinAt
        (trace ∘ path)
        (Set.Icc (0 : ℝ) 1)
        t
    exact (hTraceAt.comp hPathAt).continuousWithinAt
  have hWeight :
      ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc (0 : ℝ) 1) := by
    intro t _ht
    exact (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
  have hWeightedInt :
      IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s))
        MeasureTheory.volume
        0
        1 := by
    exact (hWeight.mul hCore).intervalIntegrable_of_Icc zero_le_one
  have hUpperInt :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)))
        MeasureTheory.volume
        0
        1 := by
    exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hPointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) := by
    intro t ht
    have ht_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hz :
        x0 + t • s ∈ Metric.ball xStar δ := by
      have hSegmentOne : segment ℝ x0 (x0 + (1 : ℝ) • s) ⊆ Metric.ball xStar δ := by
        simpa [one_smul] using hSegment
      have hMapsTo := unit_interval_trace_mapsTo_domain x0 s 1 hSegmentOne
      have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using ht
      simpa [one_smul, mul_one] using hMapsTo ht'
    have hUpperDiff :
        inner ℝ s (((hessianAt f (x0 + t • s)) - (hessianAt f xStar)) s) ≤
          η * ‖s‖ ^ (2 : ℕ) := by
      exact (abs_le.mp (hQuadratic hz)).2
    have hUpper :
        inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
          inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ) := by
      have hSplit :
          inner ℝ s (((hessianAt f (x0 + t • s)) - (hessianAt f xStar)) s) =
            inner ℝ s ((hessianAt f (x0 + t • s)) s) -
              inner ℝ s ((hessianAt f xStar) s) := by
        rw [_root_.sub_apply, inner_sub_right]
      linarith
    exact mul_le_mul_of_nonneg_left hUpper ht_nonneg
  have hMono :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) := by
    exact intervalIntegral.integral_mono_on zero_le_one hWeightedInt hUpperInt hPointwise
  have hWeightEval :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) =
      (1 / 2 : ℝ) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) := by
    have hConst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hId : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    -- Integrate the affine weight once and keep the frozen quadratic term outside.
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hConst hId,
      intervalIntegral.integral_const, integral_id]
    ring
  -- Route correction: rewrite `fderiv ℝ (gradient f)` through `hessianAt f`, then dominate the
  -- integral by the frozen Hessian quadratic form at `xStar` plus the local Hessian budget.
  calc
    ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)
        = ∫ t in (0 : ℝ)..1,
            (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) := by
              simp [hessianAt]
    _ ≤ ∫ t in (0 : ℝ)..1,
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) := hMono
    _ = (1 / 2 : ℝ) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ (2 : ℕ)) := hWeightEval
    _ = (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) + (η / 2) * ‖s‖ ^ (2 : ℕ) := by
          ring

private lemma trustRegionLm_traceIntegral_absDeviation_on_ball
    (f : Point → ℝ)
    (xStar x0 s : Point)
    {δ η : ℝ}
    (hBallC2 : ContDiffOn ℝ 2 f (Metric.ball xStar δ))
    (hSegment : segment ℝ x0 (x0 + s) ⊆ Metric.ball xStar δ)
    (hQuadratic :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar δ →
        |inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s)| ≤
          η * ‖s‖ ^ (2 : ℕ)) :
    |(∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)) -
        (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s)| ≤
      (η / 2) * ‖s‖ ^ (2 : ℕ) := by
  let I : ℝ :=
    ∫ t in (0 : ℝ)..1,
      (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)
  have hGradNeg :
      gradient (fun z : Point ↦ -f z) = fun z : Point ↦ -gradient f z := by
    funext z
    simp [gradient]
  have hFDerivGradNeg :
      ∀ z : Point, fderiv ℝ (gradient fun z : Point ↦ -f z) z = -fderiv ℝ (gradient f) z := by
    intro z
    rw [hGradNeg]
    simp
  have hUpper :
      I ≤ (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) +
        (η / 2) * ‖s‖ ^ (2 : ℕ) := by
    simpa [I] using
      trustRegionLm_traceIntegral_upper_on_ball
        f xStar x0 s hBallC2 hSegment hQuadratic
  have hLower :
      (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) -
        (η / 2) * ‖s‖ ^ (2 : ℕ) ≤ I := by
    have hUpperNeg :
        ∫ t in (0 : ℝ)..1,
            (1 - t) * inner ℝ s
              ((fderiv ℝ (gradient fun z : Point ↦ -f z) (x0 + t • s)) s) ≤
          (1 / 2 : ℝ) * inner ℝ s ((hessianAt (fun z : Point ↦ -f z) xStar) s) +
            (η / 2) * ‖s‖ ^ (2 : ℕ) := by
      have hQuadraticNeg :
          ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar δ →
            |inner ℝ s
                (((hessianAt (fun z : Point ↦ -f z) z) -
                    (hessianAt (fun z : Point ↦ -f z) xStar)) s)| ≤
              η * ‖s‖ ^ (2 : ℕ) := by
        intro z hz
        have hQuadraticAtZ := hQuadratic (z := z) hz
        have hNegEq :
            inner ℝ s
                (((hessianAt (fun z : Point ↦ -f z) z) -
                    (hessianAt (fun z : Point ↦ -f z) xStar)) s) =
              -inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s) := by
          rw [hessianAt, hessianAt, hFDerivGradNeg z, hFDerivGradNeg xStar]
          have hApply :
              ((-fderiv ℝ (gradient f) z - -fderiv ℝ (gradient f) xStar) s) =
                -((fderiv ℝ (gradient f) z) s - (fderiv ℝ (gradient f) xStar) s) := by
            simp [sub_eq_add_neg, add_comm]
          calc
            inner ℝ s
                (((-fderiv ℝ (gradient f) z) - (-fderiv ℝ (gradient f) xStar)) s) =
                inner ℝ s (-((fderiv ℝ (gradient f) z) s - (fderiv ℝ (gradient f) xStar) s)) := by
                    rw [hApply]
            _ = -inner ℝ s
                ((fderiv ℝ (gradient f) z) s - (fderiv ℝ (gradient f) xStar) s) := by
                    simp [inner_sub_right]
            _ = -inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s) := by
                    simp [hessianAt]
        calc
          |inner ℝ s
              (((hessianAt (fun z : Point ↦ -f z) z) -
                  (hessianAt (fun z : Point ↦ -f z) xStar)) s)| =
              |-inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s)| := by
                rw [hNegEq]
          _ = |inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s)| := by
                rw [abs_neg]
          _ ≤ η * ‖s‖ ^ (2 : ℕ) := hQuadraticAtZ
      simpa using
        trustRegionLm_traceIntegral_upper_on_ball
          (fun z : Point ↦ -f z) xStar x0 s hBallC2.neg hSegment hQuadraticNeg
    -- Apply the upper bound to `-f` to recover the complementary lower bound for `f`.
    have hIntegralNeg :
        ∫ t in (0 : ℝ)..1,
            (1 - t) * inner ℝ s
              ((fderiv ℝ (gradient fun z : Point ↦ -f z) (x0 + t • s)) s) =
          -I := by
      have hPointwiseNeg :
          ∀ t : ℝ,
            (1 - t) * inner ℝ s
                ((fderiv ℝ (gradient fun z : Point ↦ -f z) (x0 + t • s)) s) =
              -((1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)) := by
        intro t
        rw [hFDerivGradNeg (x0 + t • s)]
        simp
      calc
        ∫ t in (0 : ℝ)..1,
            (1 - t) * inner ℝ s
              ((fderiv ℝ (gradient fun z : Point ↦ -f z) (x0 + t • s)) s) =
            ∫ t in (0 : ℝ)..1,
              -((1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)) := by
                refine intervalIntegral.integral_congr_ae ?_
                filter_upwards [] with t ht
                exact hPointwiseNeg t
        _ = -I := by
              rw [intervalIntegral.integral_neg]
    have hHessianNeg :
        inner ℝ s ((hessianAt (fun z : Point ↦ -f z) xStar) s) =
          -inner ℝ s ((hessianAt f xStar) s) := by
      rw [hessianAt, hFDerivGradNeg xStar]
      simp
    rw [hIntegralNeg] at hUpperNeg
    rw [hHessianNeg] at hUpperNeg
    linarith
  -- Assemble the upper and lower inequalities into the desired absolute-value estimate.
  have hUpper' :
      I - (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) ≤
        (η / 2) * ‖s‖ ^ (2 : ℕ) := by
    linarith
  have hLower' :
      -((η / 2) * ‖s‖ ^ (2 : ℕ)) ≤
        I - (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) := by
    linarith
  have hIntegralRewrite :
      (∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s) -
            (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s)) =
        I - (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) := by
    have hCore :
        ContinuousOn
          (fun t : ℝ ↦ inner ℝ s ((hessianAt f (x0 + t • s)) s))
          (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hz :
          x0 + t • s ∈ Metric.ball xStar δ := by
        have hSegmentOne : segment ℝ x0 (x0 + (1 : ℝ) • s) ⊆ Metric.ball xStar δ := by
          simpa [one_smul] using hSegment
        have hMapsTo := unit_interval_trace_mapsTo_domain x0 s 1 hSegmentOne
        have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le zero_le_one] using ht
        simpa [one_smul, mul_one] using hMapsTo ht'
      have hC2t : ContDiffAt ℝ 2 f (x0 + t • s) :=
        hBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      have hTraceCont :
          ContinuousAt (fun z : Point ↦ inner ℝ s ((hessianAt f z) s)) (x0 + t • s) := by
        have hHessianContAt :
            ContinuousAt (fun z : Point ↦ hessianAt f z) (x0 + t • s) :=
          continuousAt_hessianAt_of_contDiffAt hC2t
        exact ContinuousAt.inner continuousAt_const (hHessianContAt.clm_apply continuousAt_const)
      let path : ℝ → Point := fun u ↦ x0 + u • s
      let trace : Point → ℝ := fun z ↦ inner ℝ s ((hessianAt f z) s)
      have hPathAt : ContinuousAt path t := by
        dsimp [path]
        exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hTraceAt : ContinuousAt trace (path t) := by
        simpa [path, trace] using hTraceCont
      change
        ContinuousWithinAt
          (trace ∘ path)
          (Set.Icc (0 : ℝ) 1)
          t
      exact (hTraceAt.comp hPathAt).continuousWithinAt
    have hWeight :
        ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc (0 : ℝ) 1) := by
      intro t _ht
      exact (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
    have hMainInt :
        IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s))
          MeasureTheory.volume
          0
          1 := by
      let weightedTrace : ℝ → ℝ :=
        ((fun t : ℝ ↦ 1 - t) *
          fun t : ℝ ↦ inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s))
      have hWeightedTrace :
          IntervalIntegrable weightedTrace MeasureTheory.volume 0 1 := by
        simpa [weightedTrace, hessianAt] using
          (hWeight.mul hCore).intervalIntegrable_of_Icc zero_le_one
      have hWeightedTraceEq :
          weightedTrace =
            (fun t : ℝ ↦ (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)) := by
        funext t
        rfl
      simpa [hWeightedTraceEq] using hWeightedTrace
    have hConstInt :
        IntervalIntegrable
          (fun _ : ℝ ↦ (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s))
          MeasureTheory.volume
          0
          1 := by
      exact continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hMainInt hConstInt, intervalIntegral.integral_const]
    simp [I, sub_eq_add_neg, add_comm]
  exact abs_le.mpr ⟨hLower', hUpper'⟩

private lemma trustRegionLm_eq_limit_of_terminatedAt
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hStationaryContinuation : ∀ j : ℕ, run.terminatedAt j → run (j + 1) = run j)
    (xStar : Point)
    (hTendsto : Tendsto run atTop (nhds xStar))
    (k : ℕ)
    (hk : run.terminatedAt k) :
    run k = xStar := by
  have hTailConst : ∀ n : ℕ, run (k + n) = run k := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hTermTail : run.terminatedAt (k + n) := by
          -- Reuse the original stopping inequality after identifying the current tail iterate
          -- with the stopped iterate `run k`.
          rw [TrustRegionLevenbergMarquardtAlgorithm.terminatedAt_iff]
          rw [ih]
          exact (TrustRegionLevenbergMarquardtAlgorithm.terminatedAt_iff run k).1 hk
        have hStepTail : run (k + n + 1) = run (k + n) :=
          hStationaryContinuation (k + n) hTermTail
        simpa [Nat.add_assoc, ih] using hStepTail
  have hTailTendsto : Tendsto (fun n : ℕ ↦ run (k + n)) atTop (nhds xStar) :=
    by
      simpa [Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat k).2 hTendsto
  have hConstTendsto : Tendsto (fun _ : ℕ ↦ run k) atTop (nhds xStar) := by
    -- The stationary tail has the same limit as the original convergent run.
    exact Tendsto.congr' (Filter.Eventually.of_forall hTailConst) hTailTendsto
  have hxk_eq : xStar = run k := tendsto_nhds_unique hConstTendsto tendsto_const_nhds
  exact hxk_eq.symm

private lemma trustRegionLm_activeAt_of_noTerminate
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hEpsilonZero : run.ε = 0)
    (hNoTerminate : ¬ ∃ k, run.terminatedAt k)
    (k : ℕ) :
    run.activeAt k := by
  -- Nontermination rules out the exact-stopping inequality at every outer iterate.
  rw [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff, hEpsilonZero]
  by_contra hkNotActive
  have hkTerm : run.terminatedAt k := by
    rw [TrustRegionLevenbergMarquardtAlgorithm.terminatedAt_iff, hEpsilonZero]
    exact le_of_not_gt hkNotActive
  exact hNoTerminate ⟨k, hkTerm⟩

private lemma trustRegionLmAcceptedStepMultiplierData
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hEpsilonZero : run.ε = 0)
    (hAcceptedStepsSolveSubproblems : run.AcceptedStepsSolveSubproblems)
    (hNoTerminate : ¬ ∃ k, run.terminatedAt k)
    (k : ℕ) :
    ∃ μ : ℝ,
      IsLevenbergMarquardtTrustRegionMultiplier
        (residualJacobianMatrix r (run k))
        (r (run k))
        (run.trialRadius k (run.acceptIndex k))
        (run.step k (run.acceptIndex k))
        μ ∧
      run (k + 1) = run k + run.step k (run.acceptIndex k) := by
  have hkActive : run.activeAt k :=
    trustRegionLm_activeAt_of_noTerminate r run hEpsilonZero hNoTerminate k
  have hΔ :
      0 < run.trialRadius k (run.acceptIndex k) :=
    (run.attempt_radius_mem k (run.acceptIndex k) hkActive (le_rfl)).1
  have hAccepted :
      (run.subproblem k (run.acceptIndex k) hkActive (le_rfl)).IsSolution
        (run.step k (run.acceptIndex k)) :=
    (TrustRegionLevenbergMarquardtAlgorithm.acceptedStepsSolveSubproblems_iff run).1
      hAcceptedStepsSolveSubproblems k hkActive
  have hAccepted' :
      run.step k (run.acceptIndex k) ∈
          Metric.closedBall 0 (run.trialRadius k (run.acceptIndex k)) ∧
        IsMinOn
          (fun s : Point ↦
            ((1 : ℝ) / 2) *
              ‖Matrix.toEuclideanLin (residualJacobianMatrix r (run k)) s + r (run k)‖ ^
                (2 : ℕ))
          (Metric.closedBall 0 (run.trialRadius k (run.acceptIndex k)))
          (run.step k (run.acceptIndex k)) := by
    simpa using
      (least_squares_trust_region_subproblem_isSolution_iff
        (residualJacobianMatrix r (run k))
        (r (run k))
        (run.trialRadius k (run.acceptIndex k))
        hΔ
        (run.step k (run.acceptIndex k))).1 hAccepted
  obtain ⟨μ, hμ⟩ :=
    (levenbergMarquardtTrustRegionSolution_iff_exists_multiplier
      (residualJacobianMatrix r (run k))
      (r (run k))
      (run.trialRadius k (run.acceptIndex k))
      hΔ
      (run.step k (run.acceptIndex k))).1 hAccepted'
  refine ⟨μ, hμ, ?_⟩
  -- The accepted retry updates the outer iterate by the stored accepted step.
  simpa using run.iterate_update k hkActive

private lemma trustRegionLm_solvesGaussNewtonNormalEquation_of_multiplier_zero
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k : ℕ)
    {μ : ℝ}
    (hMultiplier :
      IsLevenbergMarquardtTrustRegionMultiplier
        (residualJacobianMatrix r (run k))
        (r (run k))
        (run.trialRadius k (run.acceptIndex k))
        (run.step k (run.acceptIndex k))
        μ)
    (hμ : μ = 0)
    (hUpdate : run (k + 1) = run k + run.step k (run.acceptIndex k)) :
    solvesGaussNewtonNormalEquation r (run k) (run (k + 1)) := by
  -- Rewrite the iterate update first, then specialize the multiplier stationarity at `μ = 0`.
  rw [solvesGaussNewtonNormalEquation_iff, hUpdate]
  have hStep :
      run k + run.step k (run.acceptIndex k) - run k = run.step k (run.acceptIndex k) := by
    abel_nf
  rw [hStep]
  apply WithLp.ofLp_injective
  simpa [solvesLevenbergMarquardtNormalEquation, hμ, gaussNewtonNormalMatrix_eq,
    trustRegionLevenbergMarquardtGradient, leastSquaresGradient] using
    hMultiplier.stationarity

private lemma trustRegionLm_step_eq_trialRadius_of_multiplier_pos
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k : ℕ)
    {μ : ℝ}
    (hMultiplier :
      IsLevenbergMarquardtTrustRegionMultiplier
        (residualJacobianMatrix r (run k))
        (r (run k))
        (run.trialRadius k (run.acceptIndex k))
        (run.step k (run.acceptIndex k))
        μ)
    (hμpos : 0 < μ) :
    ‖run.step k (run.acceptIndex k)‖ = run.trialRadius k (run.acceptIndex k) := by
  have hBoundaryGap :
      run.trialRadius k (run.acceptIndex k) - ‖run.step k (run.acceptIndex k)‖ = 0 := by
    rcases mul_eq_zero.mp hMultiplier.complementarySlackness with hμzero | hGap
    · exact (ne_of_gt hμpos hμzero).elim
    · exact hGap
  -- The complementary-slackness gap is the boundary equation in difference form.
  exact (sub_eq_zero.mp hBoundaryGap).symm

private lemma trustRegionLm_stepDifference_tendsto_zero
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (xStar : Point)
    (hTendsto : Tendsto run atTop (nhds xStar)) :
    Tendsto (fun k : ℕ ↦ run (k + 1) - run k) atTop (nhds 0) := by
  have hTendstoSucc :
      Tendsto (fun k : ℕ ↦ run (k + 1)) atTop (nhds xStar) := by
    simpa [Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat 1).2 hTendsto
  have hSuccCentered :
      Tendsto (fun k : ℕ ↦ run (k + 1) - xStar) atTop (nhds 0) := by
    simpa using
      (hTendstoSucc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ xStar) atTop (nhds xStar)))
  have hCentered :
      Tendsto (fun k : ℕ ↦ run k - xStar) atTop (nhds 0) := by
    simpa using
      (hTendsto.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ xStar) atTop (nhds xStar)))
  have hDiffEq :
      ∀ k : ℕ,
        (run (k + 1) - xStar) - (run k - xStar) = run (k + 1) - run k := by
    intro k
    abel_nf
  -- Compare both iterates to the common limit point and subtract the centered errors.
  simpa using
    Tendsto.congr' (Filter.Eventually.of_forall hDiffEq) (hSuccCentered.sub hCentered)

private lemma trustRegionLm_eventually_smallAcceptedStep
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hEpsilonZero : run.ε = 0)
    (xStar : Point)
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hNoTerminate : ¬ ∃ k, run.terminatedAt k)
    {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      ‖run.step k (run.acceptIndex k)‖ < δ := by
  have hStepDiffZero :
      Tendsto (fun k : ℕ ↦ run (k + 1) - run k) atTop (nhds 0) :=
    trustRegionLm_stepDifference_tendsto_zero run xStar hTendsto
  have hTail :
      ∀ᶠ k : ℕ in atTop,
        ‖run (k + 1) - run k‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hStepDiffZero.eventually (Metric.ball_mem_nhds (0 : Point) hδ)
  filter_upwards [hTail] with k hk
  have hkActive : run.activeAt k :=
    trustRegionLm_activeAt_of_noTerminate r run hEpsilonZero hNoTerminate k
  have hUpdate :
      run (k + 1) = run k + run.step k (run.acceptIndex k) :=
    run.iterate_update k hkActive
  -- Rewrite the accepted-step update so the vanishing iterate gap becomes the step itself.
  have hStepEq :
      run (k + 1) - run k = run.step k (run.acceptIndex k) := by
    rw [hUpdate]
    abel_nf
  simpa [hStepEq] using hk

private lemma trustRegionLm_actualPredictedError_eq_tracePlusQuadraticPieces
    (r : Point → ResidualVector)
    (xStar y s : Point)
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hCorrectionVanishes : S[r](xStar) = 0)
    (hTaylor :
      nonlinearLeastSquaresObjective r (y + s) =
        nonlinearLeastSquaresObjective r y +
          dotProduct (g[r](y)) s +
            ∫ t in (0 : ℝ)..1,
              (1 - t) * inner ℝ s
                ((fderiv ℝ (gradient (nonlinearLeastSquaresObjective r)) (y + t • s)) s))
    :
    let I : ℝ :=
      ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((fderiv ℝ (gradient (nonlinearLeastSquaresObjective r)) (y + t • s)) s)
    TrustRegionSubproblem.actualReduction y (nonlinearLeastSquaresObjective r) s -
        (-(dotProduct (g[r](y)) s) -
          (1 / 2 : ℝ) * dotProduct s ((gaussNewtonNormalMatrix r y).mulVec s)) =
      (1 / 2 : ℝ) * dotProduct s
          (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s) +
        ((1 / 2 : ℝ) * inner ℝ s
            ((hessianAt (nonlinearLeastSquaresObjective r) xStar) s) - I) := by
  let f : Point → ℝ := nonlinearLeastSquaresObjective r
  let I : ℝ :=
    ∫ t in (0 : ℝ)..1,
      (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (y + t • s)) s)
  let Ay : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r y
  let AStar : Matrix (Fin n) (Fin n) ℝ := gaussNewtonNormalMatrix r xStar
  have hTaylor' :
      f (y + s) = f y + dotProduct (g[r](y)) s + I := by
    simpa [f, I] using hTaylor
  have hActual :
      TrustRegionSubproblem.actualReduction y f s =
        -(dotProduct (g[r](y)) s) - I := by
    -- Rewrite the actual reduction through the integral Taylor formula at the current stage.
    calc
      TrustRegionSubproblem.actualReduction y f s = f y - f (y + s) := by
        simp [TrustRegionSubproblem.actualReduction_eq_sub]
      _ = -(dotProduct (g[r](y)) s) - I := by
        rw [hTaylor']
        ring
  have hLimitQuad :
      (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) =
        (1 / 2 : ℝ) * dotProduct s (AStar.mulVec s) := by
    -- Collapse the frozen Hessian quadratic form at `xStar` to the Gauss-Newton owner there.
    have hEq :
        inner ℝ s ((hessianAt f xStar) s) =
          dotProduct s (AStar.mulVec s) := by
      calc
        inner ℝ s ((hessianAt f xStar) s) =
            inner ℝ s
              (((Matrix.toEuclideanCLM :
                  Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                (hessianMatrixAt f xStar)) s) := by
                  exact
                    congrArg (fun T : Point →L[ℝ] Point ↦ inner ℝ s (T s))
                      (toEuclideanCLM_hessianMatrixAt f xStar).symm
        _ =
            inner ℝ s
              (((Matrix.toEuclideanCLM :
                  Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                (G[r](xStar))) s) := by
                  rw [leastSquaresObjective_hessianMatrix_eq r xStar hResidualC2At]
        _ =
            inner ℝ s
              (((Matrix.toEuclideanCLM :
                  Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                (gaussNewtonNormalMatrix r xStar + S[r](xStar))) s) := by
                  simp [leastSquaresHessianMatrix, gaussNewtonNormalMatrix_eq]
        _ =
            inner ℝ s
              (((Matrix.toEuclideanCLM :
                  Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                (gaussNewtonNormalMatrix r xStar)) s) := by
                  simp [hCorrectionVanishes]
        _ = dotProduct s (AStar.mulVec s) := by
              exact
                Matrix.inner_toEuclideanCLM (gaussNewtonNormalMatrix r xStar) s s
    rw [hEq]
  have hCurrentSplit :
      dotProduct s (Ay.mulVec s) =
        dotProduct s ((Ay - AStar).mulVec s) +
          dotProduct s (AStar.mulVec s) := by
    -- Separate the current Gauss-Newton quadratic form into the frozen `xStar` form and the
    -- local perturbation error once.
    calc
      dotProduct s (Ay.mulVec s) =
          dotProduct s (((Ay - AStar) + AStar).mulVec s) := by
            congr 1
            abel_nf
      _ =
          dotProduct s ((Ay - AStar).mulVec s) +
            dotProduct s (AStar.mulVec s) := by
              rw [Matrix.add_mulVec, dotProduct_add]
  have hCore :
      TrustRegionSubproblem.actualReduction y f s -
          (-(dotProduct (g[r](y)) s) -
            (1 / 2 : ℝ) * dotProduct s (Ay.mulVec s)) =
        (1 / 2 : ℝ) * dotProduct s (Ay.mulVec s) - I := by
    -- After the Taylor rewrite, only the traced remainder and the quadratic model term remain.
    rw [hActual]
    ring
  have hSplit :
      (1 / 2 : ℝ) * dotProduct s (Ay.mulVec s) - I =
        (1 / 2 : ℝ) * dotProduct s ((Ay - AStar).mulVec s) +
          ((1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I) := by
    -- Re-express the current quadratic model as the frozen limit quadratic form plus the local
    -- Gauss-Newton perturbation.
    calc
      (1 / 2 : ℝ) * dotProduct s (Ay.mulVec s) - I =
          (1 / 2 : ℝ) *
              (dotProduct s ((Ay - AStar).mulVec s) + dotProduct s (AStar.mulVec s)) - I := by
                rw [hCurrentSplit]
      _ =
          (1 / 2 : ℝ) * dotProduct s ((Ay - AStar).mulVec s) +
            ((1 / 2 : ℝ) * dotProduct s (AStar.mulVec s) - I) := by
              ring
      _ =
          (1 / 2 : ℝ) * dotProduct s ((Ay - AStar).mulVec s) +
            ((1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I) := by
              rw [← hLimitQuad]
  -- Route correction: keep the normalization separate from every later absolute-value budget so
  -- the accepted and retry-`0` ratio consumers only reuse one stable rewrite.
  simpa [f, I, Ay, AStar] using hCore.trans hSplit

private lemma trustRegionLm_eta2_le_of_abs_sub_one_le
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    {ρ : ℝ}
    (hClose : |ρ - 1| ≤ 1 - run.η2) :
    run.η2 ≤ ρ := by
  have hBounds := abs_le.mp hClose
  -- The lower half of the absolute-value estimate gives the required accepted-stage
  -- very-successful inequality.
  nlinarith [hBounds.1, run.eta2_lt_one]

private lemma trustRegionLm_eta1_le_of_abs_sub_one_le
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    {ρ : ℝ}
    (hClose : |ρ - 1| ≤ 1 - run.η2) :
    run.η1 ≤ ρ := by
  -- Spend the accepted-stage arithmetic only once: `η₁ ≤ η₂` and the previous helper close the
  -- weaker retry-`0` acceptance threshold immediately.
  exact le_trans run.eta1_le_eta2 (trustRegionLm_eta2_le_of_abs_sub_one_le run hClose)

private lemma trustRegionLm_abs_sub_one_le_of_actualPredictedError
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    {pred ared : ℝ}
    (hPredPos : 0 < pred)
    (hError : |ared - pred| ≤ (1 - run.η2) * pred) :
    |ared / pred - 1| ≤ 1 - run.η2 := by
  have hPredNe : pred ≠ 0 := ne_of_gt hPredPos
  have hRatioRewrite : ared / pred - 1 = (ared - pred) / pred := by
    calc
      ared / pred - 1 = ared / pred - pred / pred := by rw [div_self hPredNe]
      _ = (ared - pred) / pred := by ring
  -- Rewrite the ratio difference as a single division so the reduction-error budget can be spent
  -- directly against the positive denominator `pred`.
  rw [hRatioRewrite, abs_div, abs_of_pos hPredPos]
  have hDiv :
      |ared - pred| / pred ≤ ((1 - run.η2) * pred) / pred := by
    exact div_le_div_of_nonneg_right hError (le_of_lt hPredPos)
  simpa [hPredNe, hPredPos.ne'] using hDiv

private lemma trustRegionLm_acceptedRadius_le_nextRadius
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k : ℕ)
    (hk : run.activeAt k) :
    run.trialRadius k (run.acceptIndex k) ≤ run.Δ (k + 1) := by
  rw [run.radius_update k hk]
  by_cases hExpand :
      run.η2 ≤
          (leastSquaresTrustRegionSubproblem
              (residualJacobianMatrix r (run k))
              (r (run k))
              (run.trialRadius k (run.acceptIndex k))
              (run.attempt_radius_mem k (run.acceptIndex k) hk (le_rfl)).1).reductionRatio
            (run k) (nonlinearLeastSquaresObjective r) (run.step k (run.acceptIndex k)) ∧
        ‖run.step k (run.acceptIndex k)‖ = run.trialRadius k (run.acceptIndex k)
  · simp [hExpand]
    have hAcceptedPos :
        0 < run.trialRadius k (run.acceptIndex k) :=
      (run.attempt_radius_mem k (run.acceptIndex k) hk (le_rfl)).1
    have hAcceptedLeDeltaBar :
        run.trialRadius k (run.acceptIndex k) ≤ run.ΔBar :=
      (run.attempt_radius_mem k (run.acceptIndex k) hk (le_rfl)).2
    have hAcceptedLeScaled :
        run.trialRadius k (run.acceptIndex k) ≤
          run.γ2 * run.trialRadius k (run.acceptIndex k) := by
      nlinarith [run.gamma2_gt_one, hAcceptedPos]
    exact ⟨hAcceptedLeScaled, hAcceptedLeDeltaBar⟩
  · simp [hExpand]

private lemma trustRegionLm_localGaussNewtonOperatorBound_onBall
    (r : Point → ResidualVector)
    (xStar : Point)
    (hResidualC2At : ContDiffAt ℝ 2 r xStar) :
    ∃ δ > 0, ∃ B > 0, ∀ y : Point,
      y ∈ Metric.ball xStar δ →
        ‖gaussNewtonNormalMatrix r y‖ ≤ B := by
  have hJacobianLip :
      NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar :=
    trustRegionLmResidualJacobianNeighborhoodLipschitz r xStar hResidualC2At
  obtain ⟨δPert, hδPert, cPert, hcPert, hPerturb⟩ :=
    trustRegionLm_localGaussNewtonPerturbationBound r xStar hJacobianLip
  let δ : ℝ := min δPert 1
  let B : ℝ := ‖gaussNewtonNormalMatrix r xStar‖ + cPert
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδPert zero_lt_one
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro y hy
  have hyPert : y ∈ Metric.ball xStar δPert := by
    exact Metric.ball_subset_ball (by dsimp [δ]; exact min_le_left _ _) hy
  have hyUnit : ‖y - xStar‖ ≤ 1 := by
    have hyLt : ‖y - xStar‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact le_trans (le_of_lt hyLt) (by dsimp [δ]; exact min_le_right _ _)
  -- Split the nearby Gauss-Newton matrix into the frozen matrix at `xStar` plus the local
  -- perturbation term before bounding each piece separately.
  calc
    ‖gaussNewtonNormalMatrix r y‖ =
        ‖(gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) +
            gaussNewtonNormalMatrix r xStar‖ := by
          congr 1
          abel_nf
    _ ≤ ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ +
          ‖gaussNewtonNormalMatrix r xStar‖ := norm_add_le _ _
    _ ≤ cPert * ‖y - xStar‖ + ‖gaussNewtonNormalMatrix r xStar‖ := by
          exact add_le_add (hPerturb y hyPert) le_rfl
    _ ≤ cPert * 1 + ‖gaussNewtonNormalMatrix r xStar‖ := by
          gcongr
    _ = B := by
          dsimp [B]
          ring

private lemma trustRegionLm_localGaussNewtonQuadraticPerturbationBound
    (r : Point → ResidualVector)
    (xStar : Point)
    (hResidualC2At : ContDiffAt ℝ 2 r xStar) :
    ∃ δ > 0, ∃ C > 0, ∀ y : Point,
      y ∈ Metric.ball xStar δ →
        ∀ s : Point,
          |dotProduct s
              (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| ≤
            (C * ‖y - xStar‖) * ‖s‖ ^ (2 : ℕ) := by
  have hJacobianLip :
      NeighborhoodLipschitzEstimateAt (residualJacobianMatrix r) xStar :=
    trustRegionLmResidualJacobianNeighborhoodLipschitz r xStar hResidualC2At
  obtain ⟨δ, hδ, C, hC, hPerturb⟩ :=
    trustRegionLm_localGaussNewtonPerturbationBound r xStar hJacobianLip
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro y hy s
  have hQuadAbs :
      |dotProduct s
          (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| ≤
        ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ * ‖s‖ ^ (2 : ℕ) :=
    trustRegionLm_quadraticForm_abs_le
      (gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar) s
  -- Spend the matrix perturbation estimate once and keep the quadratic-form comparison on the
  -- owner-level Gauss-Newton matrix.
  calc
    |dotProduct s
        (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| ≤
        ‖gaussNewtonNormalMatrix r y - gaussNewtonNormalMatrix r xStar‖ * ‖s‖ ^ (2 : ℕ) :=
      hQuadAbs
    _ ≤ (C * ‖y - xStar‖) * ‖s‖ ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_right (hPerturb y hy) (pow_nonneg (norm_nonneg _) _)

private lemma trustRegionLm_actualPredictedError_le_mul_sqNorm_on_ball
    (r : Point → ResidualVector)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hCorrectionVanishes : S[r](xStar) = 0) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ > 0, ∀ y s : Point,
        y ∈ Metric.ball xStar δ →
        y + s ∈ Metric.ball xStar δ →
          |TrustRegionSubproblem.actualReduction y (nonlinearLeastSquaresObjective r) s -
              (-(dotProduct (g[r](y)) s) -
                (1 / 2 : ℝ) * dotProduct s ((gaussNewtonNormalMatrix r y).mulVec s))| ≤
            ε * ‖s‖ ^ (2 : ℕ) := by
  intro ε hε
  let f : Point → ℝ := nonlinearLeastSquaresObjective r
  obtain ⟨δResidual, hδResidual, hResidualC2OnBall⟩ :=
    trustRegionLmResidualContDiffOnBall r xStar hResidualC2At
  obtain ⟨δHess, hδHess, hHessQuad⟩ :=
    trustRegionLm_hessianQuadratic_close_on_ball f xStar hObjectiveC2 hε
  obtain ⟨δPert, hδPert, cPert, hcPert, hPertQuad⟩ :=
    trustRegionLm_localGaussNewtonQuadraticPerturbationBound r xStar hResidualC2At
  let δ : ℝ := min δHess (min δResidual (min δPert (ε / cPert)))
  have hδ : 0 < δ := by
    dsimp [δ]
    refine lt_min hδHess ?_
    refine lt_min hδResidual ?_
    refine lt_min hδPert ?_
    exact div_pos hε hcPert
  refine ⟨δ, hδ, ?_⟩
  intro y s hy hyNext
  let I : ℝ :=
    ∫ t in (0 : ℝ)..1,
      (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (y + t • s)) s)
  have hyResidual : y ∈ Metric.ball xStar δResidual := by
    exact
      Metric.ball_subset_ball
        (by
          dsimp [δ]
          exact le_trans (min_le_right _ _) (min_le_left _ _))
        hy
  have hyHess : y ∈ Metric.ball xStar δHess := by
    exact Metric.ball_subset_ball (by dsimp [δ]; exact min_le_left _ _) hy
  have hyPert : y ∈ Metric.ball xStar δPert := by
    exact
      Metric.ball_subset_ball
        (by
          dsimp [δ]
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        hy
  have hBallC2 : ContDiffOn ℝ 2 f (Metric.ball xStar δ) := by
    exact hObjectiveC2.contDiffOn.mono (by
      intro z hz
      exact Set.mem_univ z)
  have hSegment : segment ℝ y (y + s) ⊆ Metric.ball xStar δ :=
    (convex_ball xStar δ).segment_subset hy hyNext
  have hyResidualC2At : ContDiffAt ℝ 2 r y :=
    hResidualC2OnBall.contDiffAt (Metric.isOpen_ball.mem_nhds hyResidual)
  have hyDiff : DifferentiableAt ℝ r y :=
    hyResidualC2At.differentiableAt (by norm_num)
  have hGradientEqY : gradient f y = g[r](y) := by
    simpa [f] using leastSquaresObjective_gradient_eq r y hyDiff
  have hTaylor :=
    lineTaylorFormula_withIntegralHessianRemainder
      (D := Metric.ball xStar δ)
      f y s 1 Metric.isOpen_ball (by simpa [one_smul] using hSegment) hBallC2
  have hTaylorEq :
      f (y + s) =
        f y + dotProduct (g[r](y)) s + I := by
    -- Freeze the full-step Taylor formula at `α = 1` before spending the Hessian and
    -- Gauss-Newton perturbation budgets.
    simpa [f, I, LineSearch.profile_apply, LineSearch.profile_zero, hGradientEqY, one_smul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      using hTaylor
  have hHessBudget :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar δ →
        |inner ℝ s (((hessianAt f z) - (hessianAt f xStar)) s)| ≤
          ε * ‖s‖ ^ (2 : ℕ) := by
    intro z hz
    exact hHessQuad
      (z := z)
      (Metric.ball_subset_ball (by dsimp [δ]; exact min_le_left _ _) hz)
      s
  have hTraceBudget :
      |I - (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s)| ≤
        (ε / 2) * ‖s‖ ^ (2 : ℕ) := by
    -- Control the traced Taylor remainder by the frozen Hessian quadratic form at `xStar`.
    simpa [I] using
      trustRegionLm_traceIntegral_absDeviation_on_ball
        f xStar y s hBallC2 hSegment hHessBudget
  have hyNormLe : ‖y - xStar‖ ≤ δ := by
    exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hδBudget : δ ≤ ε / cPert := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hPertCoeff :
      cPert * ‖y - xStar‖ ≤ ε := by
    calc
      cPert * ‖y - xStar‖ ≤ cPert * δ := by
        exact mul_le_mul_of_nonneg_left hyNormLe hcPert.le
      _ ≤ cPert * (ε / cPert) := by
        exact mul_le_mul_of_nonneg_left hδBudget hcPert.le
      _ = ε := by
        field_simp [hcPert.ne']
  have hPertBudget :
      |(1 / 2 : ℝ) * dotProduct s
          (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| ≤
        (ε / 2) * ‖s‖ ^ (2 : ℕ) := by
    have hPertRaw :=
      hPertQuad y hyPert s
    -- First bound the quadratic-form perturbation by `cPert * ‖y - xStar‖`, then spend the
    -- small-ball budget `δ ≤ ε / cPert`.
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    calc
      (1 / 2 : ℝ) *
          |dotProduct s
              (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| ≤
        (1 / 2 : ℝ) * ((cPert * ‖y - xStar‖) * ‖s‖ ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hPertRaw (by norm_num)
      _ = ((1 / 2 : ℝ) * (cPert * ‖y - xStar‖)) * ‖s‖ ^ (2 : ℕ) := by
            ring
      _ ≤ ((1 / 2 : ℝ) * ε) * ‖s‖ ^ (2 : ℕ) := by
            exact
              mul_le_mul_of_nonneg_right
                (by nlinarith [hPertCoeff])
                (pow_nonneg (norm_nonneg _) _)
      _ = (ε / 2) * ‖s‖ ^ (2 : ℕ) := by
            ring
  have hSplit :
      TrustRegionSubproblem.actualReduction y f s -
          (-(dotProduct (g[r](y)) s) -
            (1 / 2 : ℝ) * dotProduct s ((gaussNewtonNormalMatrix r y).mulVec s)) =
        (1 / 2 : ℝ) * dotProduct s
            (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s) +
          ((1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I) := by
    -- Spend the Taylor normalization once so the final estimate only sees the two scalar error
    -- pieces that already have ready-made budgets.
    simpa [f, I] using
      trustRegionLm_actualPredictedError_eq_tracePlusQuadraticPieces
        r xStar y s hResidualC2At hCorrectionVanishes hTaylorEq
  calc
    |TrustRegionSubproblem.actualReduction y f s -
        (-(dotProduct (g[r](y)) s) -
          (1 / 2 : ℝ) * dotProduct s ((gaussNewtonNormalMatrix r y).mulVec s))|
        =
      |(1 / 2 : ℝ) * dotProduct s
          (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s) +
        ((1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I)| := by
          rw [hSplit]
    _ ≤
        |(1 / 2 : ℝ) * dotProduct s
            (((gaussNewtonNormalMatrix r y) - (gaussNewtonNormalMatrix r xStar)).mulVec s)| +
          |(1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I| := by
            exact abs_add_le _ _
    _ ≤ (ε / 2) * ‖s‖ ^ (2 : ℕ) + (ε / 2) * ‖s‖ ^ (2 : ℕ) := by
          have hTraceBudget' :
              |(1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) - I| ≤
                (ε / 2) * ‖s‖ ^ (2 : ℕ) := by
            simpa [abs_sub_comm] using hTraceBudget
          exact add_le_add hPertBudget hTraceBudget'
    _ = ε * ‖s‖ ^ (2 : ℕ) := by
          ring

/-- On a nonterminating run small radii preclude rejection, including
for approximate trial steps. No optimality of the accepted step is used. -/
private lemma trustRegionLm_radius_floor
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hEpsilonZero : run.ε = 0)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0)
    (hNoTerminate : ¬ ∃ k, run.terminatedAt k) :
    ∃ b > 0, ∀ᶠ k in atTop, b ≤ run.trialRadius k (run.acceptIndex k) := by
  have hactive := trustRegionLm_activeAt_of_noTerminate r run hEpsilonZero hNoTerminate
  obtain ⟨μ,hμ,δ₁,hδ₁,hcoercive⟩ :=
    trustRegionLm_localGaussNewtonCoerciveQuadratic r xStar
      (trustRegionLmResidualJacobianNeighborhoodLipschitz r xStar hResidualC2At)
      hHessianPosDef hCorrectionVanishes
  obtain ⟨δ₂,hδ₂,B,hB,hop⟩ :=
    trustRegionLm_localGaussNewtonOperatorBound_onBall r xStar hResidualC2At
  let C := TrustRegion.decreaseFactor run.β₂ μ B
  have hC : 0 < C := TrustRegion.decreaseFactor_pos run.beta2_mem.1 hμ hB
  have hη := sub_pos.mpr run.eta2_lt_one
  obtain ⟨δ,hδ,hmodel⟩ :=
    trustRegionLm_actualPredictedError_le_mul_sqNorm_on_ball r xStar
      hObjectiveC2 hResidualC2At hCorrectionVanishes (mul_pos hη hC)
  have hh : 0 < δ / 2 := half_pos hδ
  have hrej : ∀ᶠ k : ℕ in atTop, ∀ j, j < run.acceptIndex k → δ / 2 ≤ run.trialRadius k j := by
    filter_upwards [hTendsto.eventually (Metric.ball_mem_nhds xStar hδ₁),
      hTendsto.eventually (Metric.ball_mem_nhds xStar hδ₂),
      hTendsto.eventually (Metric.ball_mem_nhds xStar hh)] with k hk₁ hk₂ hk
    intro j hj
    by_contra! hsmall
    let s := run.step k j
    let P := run.subproblem k j (hactive k) hj.le
    have hs : ‖s‖ < δ / 2 :=
      (run.step_norm_le_trialRadius_of_activeAt k j (hactive k) hj.le).trans_lt hsmall
    have hy : run k + s ∈ Metric.ball xStar δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      have hx := Metric.mem_ball.mp hk
      rw [dist_eq_norm] at hx
      exact (norm_add_le _ _).trans_lt (by linarith)
    obtain ⟨hp,hlo,heq⟩ := TrustRegionLm.predictedReduction_bound r run k j (hactive k)
      hj.le hμ hB (hop _ hk₂) (hcoercive _ hk₁)
    have he : |TrustRegionSubproblem.actualReduction (run k) (nonlinearLeastSquaresObjective r) s -
        P.predictedReduction s| ≤ (1 - run.η2) * P.predictedReduction s := by
      calc
        _ ≤ (1 - run.η2) * C * ‖s‖^2 := by
          rw [show P.predictedReduction s = _ from heq]
          exact hmodel _ _ (Metric.ball_subset_ball (half_lt_self hδ).le hk) hy
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo hη.le
    have hgood := trustRegionLm_eta1_le_of_abs_sub_one_le run
      (trustRegionLm_abs_sub_one_le_of_actualPredictedError run hp he)
    exact (not_lt.mpr hgood) (run.rejected_ratio_lt_eta1 k j (hactive k) hj)
  obtain ⟨b,hb,hfloor⟩ := TrustRegion.eventually_radius_ge
    (Δ := run.Δ) (r := run.trialRadius) (j := run.acceptIndex)
    run.gamma1_mem.1 hh (fun k => (run.delta_mem k).1)
    (fun k => run.trialRadius_initial k (hactive k))
    (fun k => trustRegionLm_acceptedRadius_le_nextRadius r run k (hactive k))
    (fun k j hj => run.rejected_radius_update k j (hactive k) hj) hrej
  exact ⟨b, hb, hfloor⟩

/-- Exact accepted solutions are eventually interior and solve the
Gauss–Newton equation. -/
private lemma trustRegionLm_eventuallyGaussNewtonTail
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hEpsilonZero : run.ε = 0)
    (hExact : run.AcceptedStepsSolveSubproblems)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0)
    (hNoTerminate : ¬ ∃ k, run.terminatedAt k) :
    ∀ᶠ k : ℕ in atTop, solvesGaussNewtonNormalEquation r (run k) (run (k + 1)) := by
  obtain ⟨b,hb,hfloor⟩ := trustRegionLm_radius_floor r run hEpsilonZero xStar
    hObjectiveC2 hResidualC2At hTendsto hHessianPosDef hCorrectionVanishes hNoTerminate
  have hsmall := trustRegionLm_eventually_smallAcceptedStep r run hEpsilonZero xStar
    hTendsto hNoTerminate hb
  filter_upwards [hfloor,hsmall] with k hk hs
  obtain ⟨ν,hν,hu⟩ :=
    trustRegionLmAcceptedStepMultiplierData r run hEpsilonZero hExact hNoTerminate k
  have hz : ν = 0 := by
    by_contra hn
    have he := trustRegionLm_step_eq_trialRadius_of_multiplier_pos r run k hν
      (lt_of_le_of_ne hν.nonneg (Ne.symm hn))
    exact (hs.trans_le hk).ne he
  exact trustRegionLm_solvesGaussNewtonNormalEquation_of_multiplier_zero r run k hν hz hu

open Asymptotics

namespace TrustRegionLevenbergMarquardtAlgorithm

variable {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)}
    {z : EuclideanSpace ℝ (Fin n)}

/-- In a zero-tolerance run a stopped iterate is stationary. -/
private lemma stopped_gradient (hr : run.IsExactStoppingRun)
    {k : ℕ} (hk : run.terminatedAt k) : g[r](run k) = 0 := by
  rw [terminatedAt_iff, hr.epsilon_eq_zero] at hk
  exact norm_le_zero_iff.mp hk

/-- Local stationarity for the approximate-step algorithm. The radius stays
positive, so fractional Cauchy decrease forces the gradients to vanish as
the accepted steps tend to zero. -/
theorem stationary_of_tendsto
    (hr : run.IsExactStoppingRun)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    g[r](z) = 0 := by
  by_cases h : ∃ k, run.terminatedAt k
  · obtain ⟨k,hk⟩ := h
    rw [← trustRegionLm_eq_limit_of_terminatedAt r run hr.stationaryContinuation z hx k hk]
    exact stopped_gradient hr hk
  have ha := trustRegionLm_activeAt_of_noTerminate r run hr.epsilon_eq_zero h
  obtain ⟨b,hb,hfloor⟩ := trustRegionLm_radius_floor r run hr.epsilon_eq_zero z
    hf hc hx hp hs h
  obtain ⟨μ,hμ,a,ha',hlo⟩ := trustRegionLm_localGaussNewtonCoerciveQuadratic r z
    (trustRegionLmResidualJacobianNeighborhoodLipschitz r z hc) hp hs
  obtain ⟨c,hc',B,hB,hhi⟩ := trustRegionLm_localGaussNewtonOperatorBound_onBall r z hc
  by_contra hn
  let G₀ := ‖g[r](z)‖ / 2
  have hG : 0 < G₀ := half_pos (norm_pos_iff.mpr hn)
  have hgt : ∀ᶠ k in atTop, G₀ < ‖g[r](run k)‖ :=
    (((hasFDerivAt_leastSquaresGradient r z hc).continuousAt.tendsto.comp hx).norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hn))))
  have hβ : 0 < 1 / 2 * run.β₂ := mul_pos (by norm_num) run.beta2_mem.1
  have hsmall := trustRegionLm_eventually_smallAcceptedStep r run hr.epsilon_eq_zero z hx h
    (lt_min (mul_pos hβ hb) (div_pos (mul_pos hβ hG) hB))
  obtain ⟨k,hk,hsk,hgk,hak,hck⟩ := (hfloor.and (hsmall.and (hgt.and
    ((hx.eventually (Metric.ball_mem_nhds z ha')).and
      (hx.eventually (Metric.ball_mem_nhds z hc')))))).exists
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hsk
  have hupper := TrustRegionLm.gradient_bound r run k (run.acceptIndex k) (ha k) le_rfl
    hμ hB (hhi _ hck) (hlo _ hak) (h1.trans_le (mul_le_mul_of_nonneg_left hk hβ.le))
  have hlower := (mul_lt_mul_of_pos_left hgk hβ).trans_le hupper
  rw [lt_div_iff₀ hB, mul_comm _ B] at h2
  exact (not_lt.mpr hlower.le) h2

/-- A necessary and sufficient relative residual test for the superlinear
rate in the original approximate-step algorithm. -/
theorem superlinear_iff_stepResidual
    (hr : run.IsExactStoppingRun)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    HasSuperlinearConvergenceTo run.x z ↔
      (fun k => GaussNewton.stepResidual r (run k) (run (k+1))) =o[atTop]
        fun k => g[r](run k) :=
  GaussNewton.superlinear_iff hc hx (stationary_of_tendsto hr hf hc hx hp hs) hp hs

/-- A necessary and sufficient quadratic residual test with only a
one-point Hessian estimate. The accepted subproblem may be inexact. -/
theorem quadratic_iff_stepResidual
    (hr : run.IsExactStoppingRun)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0)
    (hl : LocalDifferenceEstimateAt (fun y => G[r](y)) z) :
    HasQuadraticConvergenceTo run.x z ↔
      (fun k => GaussNewton.stepResidual r (run k) (run (k+1))) =O[atTop]
        fun k => ‖g[r](run k)‖^2 :=
  GaussNewton.quadratic_iff_of_hessian hc hx (stationary_of_tendsto hr hf hc hx hp hs) hp hs hl

/-- Exact accepted solutions have zero normal-equation residual eventually,
including runs continued at a stopped iterate. -/
theorem eventually_stepResidual_eq_zero
    (hr : run.IsExactStoppingRun) (he : run.AcceptedStepsSolveSubproblems)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    ∀ᶠ k in atTop, GaussNewton.stepResidual r (run k) (run (k+1)) = 0 := by
  by_cases h : ∃ k, run.terminatedAt k
  · obtain ⟨k,hk⟩ := h
    have ht (i : ℕ) : run.terminatedAt (k+i) := by
      induction i with
      | zero => exact hk
      | succ i ih =>
        rw [Nat.add_succ, terminatedAt_iff]
        change trustRegionLevenbergMarquardtGradientNorm r (residualJacobianMatrix r)
          (run (k+i+1)) ≤ _
        rw [hr.stationaryContinuation _ ih]
        exact ih
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hr.stationaryContinuation _ (ht i), GaussNewton.stepResidual_eq_zero_iff,
      solvesGaussNewtonNormalEquation_iff, stopped_gradient hr (ht i),
      sub_self, map_zero, neg_zero]
  filter_upwards [trustRegionLm_eventuallyGaussNewtonTail r run hr.epsilon_eq_zero he z
    hf hc hx hp hs h] with k hk
  exact (GaussNewton.stepResidual_eq_zero_iff _ _ _).mpr hk

/-- Exact accepted solutions give a superlinear rate at the original C²
regularity, with no Lipschitz condition on the Hessian. -/
theorem superlinear_of_exact
    (hr : run.IsExactStoppingRun) (he : run.AcceptedStepsSolveSubproblems)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0) :
    HasSuperlinearConvergenceTo run.x z := by
  apply (superlinear_iff_stepResidual hr hf hc hx hp hs).mpr
  apply isLittleO_iff.mpr
  intro c hc'
  filter_upwards [eventually_stepResidual_eq_zero hr he hf hc hx hp hs] with k hk
  rw [hk, norm_zero]
  positivity

/-- The exact-step quadratic result with a one-point bound and no
assumption on the initial level set. -/
theorem quadratic_of_exact
    (hr : run.IsExactStoppingRun) (he : run.AcceptedStepsSolveSubproblems)
    (hf : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hc : ContDiffAt ℝ 2 r z) (hx : Tendsto run.x atTop (nhds z))
    (hp : (G[r](z)).PosDef) (hs : S[r](z) = 0)
    (hl : LocalDifferenceEstimateAt (fun y => G[r](y)) z) :
    HasQuadraticConvergenceTo run.x z := by
  apply (quadratic_iff_stepResidual hr hf hc hx hp hs hl).mpr
  apply IsBigO.of_bound 0
  filter_upwards [eventually_stepResidual_eq_zero hr he hf hc hx hp hs] with k hk
  rw [hk, norm_zero, zero_mul]

end TrustRegionLevenbergMarquardtAlgorithm

/-- sun_yuan_merged58_sunyuanoptimizationtheorymethods_chapter07_exercise_7_4

Chapter07 Exercise 7.4: let `run` be a trust-region type Levenberg-Marquardt Algorithm 7.3.9 run
for `f(x) = (1 / 2) * ∑ i, (r_i(x))^2`, assume the Chapter 7 exact-stopping conditions
bundled by `run.IsExactStoppingRun`, and additionally that
every accepted Step-3 trust-region subproblem is solved exactly. Assume the nonlinear
least-squares objective `f` is twice continuously differentiable, and assume also that `r` is
twice continuously differentiable at `xStar` so that the Chapter 7 least-squares correction and
Hessian owners `S[r](xStar)` and `G[r](xStar)` coincide there with the source quantities
`∑ i, r_i(xStar) • ∇² r_i(xStar)` and `∇² f(xStar)`, and assume additionally that the source
Hessian owner `G[r]` is locally Lipschitz near `xStar`. If the level set
`L(x₀) = {x | f x ≤ f x₀}` is bounded, the iterate sequence `run` converges to `xStar`, the
least-squares Hessian `G(xStar)` is positive definite, and
`S(xStar) = ∑ i, r_i(xStar) • ∇² r_i(xStar) = 0`. Then `run` converges to `xStar` with quadratic
rate, encoded by the canonical owner `HasQuadraticConvergenceTo run xStar`. -/
theorem trustRegionLevenbergMarquardt_qQuadraticConvergence_of_tendsto
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hAcceptedStepsSolveSubproblems : run.AcceptedStepsSolveSubproblems)
    (xStar : Point)
    (hObjectiveC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (hResidualC2At : ContDiffAt ℝ 2 r xStar)
    (hHessianRegular : NeighborhoodLipschitzEstimateAt (fun y : Point ↦ G[r](y)) xStar)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hHessianPosDef : (G[r](xStar)).PosDef)
    (hCorrectionVanishes : S[r](xStar) = 0) :
    HasQuadraticConvergenceTo run xStar := by
  -- Retained in this public signature for compatibility with the earlier statement.
  clear hLevelSetBounded
  exact TrustRegionLevenbergMarquardtAlgorithm.quadratic_of_exact hRun
    hAcceptedStepsSolveSubproblems hObjectiveC2 hResidualC2At hTendsto hHessianPosDef
    hCorrectionVanishes hHessianRegular.localDifferenceEstimateAt

/-- Exercise 7.4 in the zero-residual case. A second-order bound for the
residual itself suffices. Neither a Lipschitz Hessian nor boundedness of the
whole initial level set is needed. -/
theorem trustRegionLevenbergMarquardt_quadratic_of_zero_residual
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun) (hExact : run.AcceptedStepsSolveSubproblems)
    (xStar : Point) (hC2 : ContDiff ℝ 2 r) (hz : r xStar = 0)
    (hTendsto : Tendsto run atTop (nhds xStar))
    (hPos : (G[r](xStar)).PosDef) :
    HasQuadraticConvergenceTo run xStar := by
  apply (GaussNewton.quadratic_iff_of_zero hC2.contDiffAt hTendsto hz hPos).mpr
  have hs : S[r](xStar) = 0 := by simp [leastSquaresCorrectionMatrix, hz]
  apply IsBigO.of_bound 0
  filter_upwards [TrustRegionLevenbergMarquardtAlgorithm.eventually_stepResidual_eq_zero
    hRun hExact hC2.nonlinearLeastSquaresObjective hC2.contDiffAt hTendsto hPos hs] with k hk
  rw [hk, norm_zero, zero_mul]

end

namespace HolderLM

/-- Chapter 7 Exercise 4 can fail for a sequence of *exact* subproblem
minimizers. The full residual is C², and the exact Q-order is 3/2,
with asymptotic constant one. -/
theorem counterexample :
    run.AcceptedStepsSolveSubproblems ∧ run.IsExactStoppingRun ∧ (∀ k, run.activeAt k) ∧
    ContDiff ℝ 2 r ∧ ContDiff ℝ 2 (nonlinearLeastSquaresObjective r) ∧
    Bornology.IsBounded (initialSublevelSet f run.x0) ∧
    r 0 ≠ 0 ∧ (G[r]((0 : V))).PosDef ∧ S[r]((0 : V)) = 0 ∧
    Tendsto run.x atTop (nhds 0) ∧ HasQOrderConvergenceTo run.x 0 (3/2) 1 ∧
    ¬HasQuadraticConvergenceTo run.x 0 :=
  ⟨exact_step, stopping, active, smooth, smooth.nonlinearLeastSquaresObjective, bounded _,
    nonzero, positive, corr, converges, order, failure⟩

/-- Even linear variation from the single base point fails here. -/
theorem not_linear_at_limit : ¬LocalDifferenceEstimateAt (fun y : V => G[r](y)) (0:V) := by
  intro h
  exact failure (TrustRegionLevenbergMarquardtAlgorithm.quadratic_of_exact stopping
    exact_step smooth.nonlinearLeastSquaresObjective smooth.contDiffAt converges positive corr h)

/-- The objective Hessian also fails the pairwise Lipschitz condition. -/
theorem not_lipschitz : ¬NeighborhoodLipschitzEstimateAt (fun y : V => G[r](y)) (0:V) := by
  exact fun h => not_linear_at_limit h.localDifferenceEstimateAt

end HolderLM
