/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1

-- Semantic recall: Chapter 13 Theorem 13.5.1 already owns the source-facing CDT quadratic
-- model, feasible set, residual threshold, shifted Hessian, and multiplier conditions. This file
-- reuses that owner and adds the positive-semidefinite sufficiency theorem.
--
-- Domain-style sampling for this theorem:
-- * primary domain: quadratic trust-region subproblems with norm constraints and matrix
--   positive-semidefiniteness;
-- * sampled owner declarations:
--   `IsCdtSolution`, `cdtConstraintResidual`, `cdtShiftedHessian`, and `IsCdtOptimalityPair`
--   from `Theorem_13_5_1`,
--   `IsMinOn` from mathlib,
--   `Matrix.PosSemidef` / `Matrix.PosSemidef.dotProduct_mulVec_nonneg` from mathlib;
-- * owner choice:
--   `Theorem_13_5_1` remains the source-facing CDT owner,
--   while `IsMinOn` and `Matrix.PosSemidef` are the core/canonical abstractions used in the
--   proof;
-- * primitive vs derived split:
--   the primitive data stay the CDT step, multipliers, and shifted Hessian,
--   and the global-minimizer conclusion is derived from that owner surface.

noncomputable section

section

variable {m n : ℕ}

local notation "StepVector" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin n) (Fin m) ℝ

/-- Helper for Chapter13 Theorem 13.5.2: in the Euclidean step and residual spaces,
`dotProduct x x` is the squared norm `‖x‖^2`. -/
private lemma dotProduct_self_eq_norm_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    dotProduct x x = ‖x‖ ^ 2 := by
  -- Convert the coordinate dot product into the ambient real inner product.
  have h := EuclideanSpace.inner_eq_star_dotProduct x x
  simpa [real_inner_self_eq_norm_sq] using h.symm

/-- Helper for Chapter13 Theorem 13.5.2: pairing `Matrix.toEuclideanLin A u` with `v`
transfers the matrix action to the transpose. -/
private lemma dotProduct_toEuclideanLin_eq_transpose
    (A : Matrix (Fin n) (Fin m) ℝ) (u : ConstraintVector) (v : StepVector) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both dot products to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter13 Theorem 13.5.2: positive semidefiniteness of the shifted Hessian
forces the base Hessian `B` to be symmetric. -/
lemma cdtBaseHessian_isSymm_of_shiftedPosSemidef
    {B : MatrixN} {A : JacobianMatrix} {lambdaStar muStar : ℝ}
    (hPosSemidef : (cdtShiftedHessian B A lambdaStar muStar).PosSemidef) :
    B.IsSymm := by
  -- Recover symmetry of the shifted Hessian from positive semidefiniteness and subtract the
  -- symmetric correction term `lambdaStar I + muStar A Aᵀ`.
  have hShifted : (cdtShiftedHessian B A lambdaStar muStar).IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hPosSemidef.isHermitian
  have hAAT : (A * A.transpose).IsSymm := by
    change Matrix.transpose (A * A.transpose) = A * A.transpose
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hCorrection :
      (lambdaStar • (1 : MatrixN) + muStar • (A * A.transpose)).IsSymm := by
    exact (Matrix.isSymm_one.smul lambdaStar).add (hAAT.smul muStar)
  have hBase :
      (cdtShiftedHessian B A lambdaStar muStar -
        (lambdaStar • (1 : MatrixN) + muStar • (A * A.transpose))).IsSymm :=
    hShifted.sub hCorrection
  have hEq :
      cdtShiftedHessian B A lambdaStar muStar -
        (lambdaStar • (1 : MatrixN) + muStar • (A * A.transpose)) = B := by
    ext i j
    simp [cdtShiftedHessian]
  simpa [hEq] using hBase

/-- Helper for Chapter13 Theorem 13.5.2: the affine residual at `d` is the residual at `dStar`
plus the transpose-Jacobian action on the displacement `d - dStar`. -/
lemma cdtConstraintResidual_sub_eq
    {A : JacobianMatrix} {c : ConstraintVector} (d dStar : StepVector) :
    cdtConstraintResidual c A d =
      cdtConstraintResidual c A dStar + Matrix.toEuclideanLin A.transpose (d - dStar) := by
  -- Expand the affine residual and use linearity on the displacement.
  rw [cdtConstraintResidual, cdtConstraintResidual, LinearMap.map_sub]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter13 Theorem 13.5.2: the CDT objective gap equals the shifted-Hessian
quadratic term plus the trust-region and residual norm gaps. -/
lemma cdtObjectiveDifference_eq_shiftedHessian
    {B : MatrixN} {g : StepVector} {A : JacobianMatrix} {c : ConstraintVector}
    {Δ ξ : ℝ} {dStar : StepVector} {lambdaStar muStar : ℝ} {d : StepVector}
    (hOptimality :
      IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hB : B.IsSymm) :
    cdtObjective B g d - cdtObjective B g dStar =
      (1 / 2 : ℝ) *
          dotProduct (d - dStar)
            ((cdtShiftedHessian B A lambdaStar muStar).mulVec (d - dStar)) +
        (lambdaStar / 2) * (‖dStar‖ ^ 2 - ‖d‖ ^ 2) +
        (muStar / 2) *
          (‖cdtConstraintResidual c A dStar‖ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2) := by
  -- Normalize the CDT objective to the Chapter 4 quadratic objective and expand at `dStar`.
  let s : StepVector := d - dStar
  let rStar : ConstraintVector := cdtConstraintResidual c A dStar
  let r : ConstraintVector := cdtConstraintResidual c A d
  have hObjEq : cdtObjective B g = quadraticObjective B g 0 := by
    funext y
    simp [cdtObjective, quadraticObjective, dotProduct, PiLp.inner_apply, mul_comm,
      add_assoc, add_left_comm, add_comm]
  have hQuad :=
    quadraticObjective_eq_at_reference_add_gradient_displacement B g 0 hB dStar s
  rw [gradient_quadraticObjective B g 0 hB dStar] at hQuad
  have hObjectiveDifference :
      cdtObjective B g d - cdtObjective B g dStar =
        dotProduct (Matrix.toEuclideanLin B dStar + g) s +
          (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) := by
    -- Re-express `d` as the reference point plus the displacement `s = d - dStar`.
    have hs : dStar + s = d := by
      simp [s]
    have hBmul : Matrix.toEuclideanLin B s = B.mulVec s := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    calc
      cdtObjective B g d - cdtObjective B g dStar
        = quadraticObjective B g 0 (dStar + s) - quadraticObjective B g 0 dStar := by
            simp [hObjEq, hs]
      _ = ((Matrix.toEuclideanLin B) dStar + g).ofLp ⬝ᵥ s.ofLp +
            (1 / 2 : ℝ) * (s.ofLp ⬝ᵥ B.mulVec s.ofLp) := by
            linarith [hQuad]
      _ = dotProduct (Matrix.toEuclideanLin B dStar + g) s +
            (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) := by
            rw [hBmul]
  have hStationarityZero :
      Matrix.toEuclideanLin B dStar + g +
        (lambdaStar • dStar + muStar • Matrix.toEuclideanLin A rStar) = 0 := by
    -- Expand the shifted-Hessian stationarity condition into the base Hessian plus penalty terms.
    have hExpanded :
        Matrix.toEuclideanLin B dStar + lambdaStar • dStar +
          muStar • Matrix.toEuclideanLin (A * A.transpose) dStar =
        -(g + muStar • Matrix.toEuclideanLin A c) := by
      simpa [cdtShiftedHessian, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using
        hOptimality.stationarity
    have hResidualImage :
        Matrix.toEuclideanLin A rStar =
          Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
      simp [rStar, cdtConstraintResidual, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_add, Matrix.mulVec_mulVec]
    have hZero :
        Matrix.toEuclideanLin B dStar + lambdaStar • dStar +
          muStar • Matrix.toEuclideanLin (A * A.transpose) dStar +
          (g + muStar • Matrix.toEuclideanLin A c) = 0 := by
      exact eq_neg_iff_add_eq_zero.mp hExpanded
    calc
      Matrix.toEuclideanLin B dStar + g +
          (lambdaStar • dStar + muStar • Matrix.toEuclideanLin A rStar)
        = Matrix.toEuclideanLin B dStar + g +
            (lambdaStar • dStar +
              (muStar • Matrix.toEuclideanLin A c +
                muStar • Matrix.toEuclideanLin (A * A.transpose) dStar)) := by
              rw [hResidualImage]
              simp [smul_add]
      _ = Matrix.toEuclideanLin B dStar + lambdaStar • dStar +
            muStar • Matrix.toEuclideanLin (A * A.transpose) dStar +
            (g + muStar • Matrix.toEuclideanLin A c) := by
              abel_nf
      _ = 0 := hZero
  have hStationarity :
      Matrix.toEuclideanLin B dStar + g =
        -(lambdaStar • dStar + muStar • Matrix.toEuclideanLin A rStar) := by
    -- Move the multiplier contribution to the right-hand side.
    rw [eq_neg_iff_add_eq_zero]
    exact hStationarityZero
  have hTrustGap :
      -lambdaStar * dotProduct dStar s - (lambdaStar / 2) * dotProduct s s =
        (lambdaStar / 2) * (‖dStar‖ ^ 2 - ‖d‖ ^ 2) := by
    -- Expand the squared norms of `d` and `dStar` in dot-product form.
    have hd : dotProduct d d = ‖d‖ ^ 2 := dotProduct_self_eq_norm_sq d
    have hdStar : dotProduct dStar dStar = ‖dStar‖ ^ 2 := dotProduct_self_eq_norm_sq dStar
    simp [s, hd, hdStar, dotProduct_sub, sub_dotProduct, dotProduct_comm]
    ring
  have hResidualCross :
      dotProduct (Matrix.toEuclideanLin A rStar) s =
        dotProduct rStar (Matrix.toEuclideanLin A.transpose s) :=
    dotProduct_toEuclideanLin_eq_transpose A rStar s
  have hResidualQuadratic :
      dotProduct (Matrix.toEuclideanLin A.transpose s) (Matrix.toEuclideanLin A.transpose s) =
        dotProduct s ((A * A.transpose).mulVec s) := by
    -- Move one transpose action across the dot product and collapse the matrix composite.
    calc
      dotProduct (Matrix.toEuclideanLin A.transpose s) (Matrix.toEuclideanLin A.transpose s)
        = dotProduct s
            (Matrix.toEuclideanLin A (Matrix.toEuclideanLin A.transpose s)) := by
              simpa [dotProduct_comm] using
                (dotProduct_toEuclideanLin_eq_transpose A
                  (Matrix.toEuclideanLin A.transpose s) s).symm
      _ = dotProduct s ((A * A.transpose).mulVec s) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hResidualGap :
      -muStar * dotProduct (Matrix.toEuclideanLin A rStar) s -
          (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s) =
        (muStar / 2) * (‖rStar‖ ^ 2 - ‖r‖ ^ 2) := by
    -- Rewrite the affine residual norm at `d` as the norm at `dStar` plus the transpose action.
    have hrEq : r = rStar + Matrix.toEuclideanLin A.transpose s := by
      simpa [r, rStar, s] using cdtConstraintResidual_sub_eq (A := A) (c := c) d dStar
    have hResidualNorm :
        ‖r‖ ^ 2 =
          ‖rStar‖ ^ 2 +
            2 * dotProduct rStar (Matrix.toEuclideanLin A.transpose s) +
            dotProduct (Matrix.toEuclideanLin A.transpose s)
              (Matrix.toEuclideanLin A.transpose s) := by
      rw [hrEq]
      calc
        ‖rStar + Matrix.toEuclideanLin A.transpose s‖ ^ 2
          = dotProduct (rStar + Matrix.toEuclideanLin A.transpose s)
              (rStar + Matrix.toEuclideanLin A.transpose s) := by
                symm
                exact dotProduct_self_eq_norm_sq (rStar + Matrix.toEuclideanLin A.transpose s)
        _ = dotProduct rStar rStar +
              2 * dotProduct rStar (Matrix.toEuclideanLin A.transpose s) +
              dotProduct (Matrix.toEuclideanLin A.transpose s)
                (Matrix.toEuclideanLin A.transpose s) := by
              simp [dotProduct_add, add_dotProduct, dotProduct_comm, two_mul, add_assoc,
                add_left_comm, add_comm]
        _ = ‖rStar‖ ^ 2 +
              2 * dotProduct rStar (Matrix.toEuclideanLin A.transpose s) +
              dotProduct (Matrix.toEuclideanLin A.transpose s)
                (Matrix.toEuclideanLin A.transpose s) := by
              rw [dotProduct_self_eq_norm_sq rStar]
    calc
      -muStar * dotProduct (Matrix.toEuclideanLin A rStar) s -
          (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s)
        = -muStar * dotProduct rStar (Matrix.toEuclideanLin A.transpose s) -
            (muStar / 2) *
              dotProduct (Matrix.toEuclideanLin A.transpose s)
                (Matrix.toEuclideanLin A.transpose s) := by
              rw [hResidualCross, hResidualQuadratic]
      _ = (muStar / 2) * (‖rStar‖ ^ 2 - ‖r‖ ^ 2) := by
            rw [hResidualNorm]
            ring
  have hSplit :
      -lambdaStar * dotProduct dStar s - muStar * dotProduct (Matrix.toEuclideanLin A rStar) s +
          (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) =
        ((1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) +
            (lambdaStar / 2) * dotProduct s s +
            (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s)) +
          (-lambdaStar * dotProduct dStar s - (lambdaStar / 2) * dotProduct s s) +
          (-muStar * dotProduct (Matrix.toEuclideanLin A rStar) s -
            (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s)) := by
    ring
  have hShiftedQuadratic :
      (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) +
          (lambdaStar / 2) * dotProduct s s +
          (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s) =
        (1 / 2 : ℝ) *
          dotProduct s ((cdtShiftedHessian B A lambdaStar muStar).mulVec s) := by
    -- Collect the three quadratic terms into the shifted-Hessian action.
    have hBmul : Matrix.toEuclideanLin B s = B.mulVec s := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hBmul, cdtShiftedHessian, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul]
    ring
  -- Combine the quadratic expansion, stationarity, and the two norm-gap identities.
  calc
    cdtObjective B g d - cdtObjective B g dStar
      = dotProduct (Matrix.toEuclideanLin B dStar + g) s +
          (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) := hObjectiveDifference
    _ = dotProduct (-(lambdaStar • dStar + muStar • Matrix.toEuclideanLin A rStar)) s +
          (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) := by
            rw [hStationarity]
    _ = -lambdaStar * dotProduct dStar s -
          muStar * dotProduct (Matrix.toEuclideanLin A rStar) s +
          (1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) := by
            simp [dotProduct_add, dotProduct_smul]
            ring
    _ = ((1 / 2 : ℝ) * dotProduct s (Matrix.toEuclideanLin B s) +
          (lambdaStar / 2) * dotProduct s s +
          (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s)) +
        (-lambdaStar * dotProduct dStar s - (lambdaStar / 2) * dotProduct s s) +
        (-muStar * dotProduct (Matrix.toEuclideanLin A rStar) s -
          (muStar / 2) * dotProduct s ((A * A.transpose).mulVec s)) := hSplit
    _ = (1 / 2 : ℝ) *
          dotProduct s ((cdtShiftedHessian B A lambdaStar muStar).mulVec s) +
        (lambdaStar / 2) * (‖dStar‖ ^ 2 - ‖d‖ ^ 2) +
        (muStar / 2) * (‖rStar‖ ^ 2 - ‖r‖ ^ 2) := by
          rw [hShiftedQuadratic, hTrustGap, hResidualGap]
    _ = (1 / 2 : ℝ) *
          dotProduct (d - dStar)
            ((cdtShiftedHessian B A lambdaStar muStar).mulVec (d - dStar)) +
        (lambdaStar / 2) * (‖dStar‖ ^ 2 - ‖d‖ ^ 2) +
        (muStar / 2) *
          (‖cdtConstraintResidual c A dStar‖ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2) := by
          simp [s, r, rStar]

/-- Chapter13 Theorem 13.5.2: let `dStar` be a feasible point of the CDT subproblem with
objective `cdtObjective B g` and feasible set `cdtFeasibleSet Δ ξ c A`. If there exist
nonnegative multipliers `lambdaStar` and `muStar` satisfying the optimality conditions
`(13.5.11)`-`(13.5.13)`, and the shifted Hessian
`cdtShiftedHessian B A lambdaStar muStar = B + lambdaStar I + muStar A Aᵀ` is positive
semidefinite, then `dStar` is a global solution of the CDT subproblem. -/
theorem cdtGlobalSolution_of_optimalityPair_and_posSemidef
    {B : MatrixN} {g : StepVector} {A : JacobianMatrix} {c : ConstraintVector}
    {Δ ξ : ℝ} {dStar : StepVector} {lambdaStar muStar : ℝ}
    (hFeasible : dStar ∈ cdtFeasibleSet Δ ξ c A)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hPosSemidef : (cdtShiftedHessian B A lambdaStar muStar).PosSemidef) :
    IsCdtSolution B g A c Δ ξ dStar := by
  -- Route correction: prove the global-minimum claim from one objective-gap identity and three
  -- nonnegativity estimates, rather than searching for a later multiplier theorem.
  rw [isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn]
  refine ⟨hFeasible, ?_⟩
  rw [isMinOn_iff]
  intro d hd
  rcases (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hd with ⟨hTrust, hResidual⟩
  rcases (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hFeasible with ⟨hTrustStar, hResidualStar⟩
  have hB : B.IsSymm :=
    cdtBaseHessian_isSymm_of_shiftedPosSemidef (A := A) (lambdaStar := lambdaStar)
      (muStar := muStar) hPosSemidef
  have hQuadratic :
      0 ≤ (1 / 2 : ℝ) *
        dotProduct (d - dStar)
          ((cdtShiftedHessian B A lambdaStar muStar).mulVec (d - dStar)) := by
    -- Positive semidefiniteness controls the shifted-Hessian quadratic term.
    have hNonneg :=
      Matrix.PosSemidef.dotProduct_mulVec_nonneg hPosSemidef (d - dStar)
    have hHalf : 0 ≤ (1 / 2 : ℝ) := by positivity
    have hCore :
        0 ≤ dotProduct (d - dStar)
          ((cdtShiftedHessian B A lambdaStar muStar).mulVec (d - dStar)) := by
      simpa using hNonneg
    exact mul_nonneg hHalf hCore
  have hTrustGap :
      0 ≤ (lambdaStar / 2) * (‖dStar‖ ^ 2 - ‖d‖ ^ 2) := by
    -- Complementarity reduces the trust-region term to either `0` or the boundary gap.
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hOptimality.trustRegionComplementarity with
      hLambda | hBoundary
    · simp [hLambda]
    · have hNormEq : ‖dStar‖ = Δ := by
        linarith
      have hDeltaSq : 0 ≤ Δ ^ 2 - ‖d‖ ^ 2 := by
        have hSub : 0 ≤ Δ - ‖d‖ := sub_nonneg.mpr hTrust
        have hDeltaNonneg : 0 ≤ Δ := le_trans (norm_nonneg d) hTrust
        have hSum : 0 ≤ Δ + ‖d‖ := by
          nlinarith [hDeltaNonneg, norm_nonneg d]
        have hMul : 0 ≤ (Δ - ‖d‖) * (Δ + ‖d‖) := mul_nonneg hSub hSum
        nlinarith
      have hScaled : 0 ≤ (lambdaStar / 2) * (Δ ^ 2 - ‖d‖ ^ 2) := by
        have hHalf : 0 ≤ lambdaStar / 2 := by
          nlinarith [hOptimality.lambda_nonneg]
        exact mul_nonneg hHalf hDeltaSq
      simpa [hNormEq] using hScaled
  have hResidualGap :
      0 ≤ (muStar / 2) *
        (‖cdtConstraintResidual c A dStar‖ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2) := by
    -- Complementarity reduces the residual term to either `0` or the active-boundary gap.
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hOptimality.residualComplementarity with
      hMu | hBoundary
    · simp [hMu]
    · have hResidualEq : ‖cdtConstraintResidual c A dStar‖ = ξ := by
        linarith
      have hXiSq : 0 ≤ ξ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2 := by
        have hSub : 0 ≤ ξ - ‖cdtConstraintResidual c A d‖ := sub_nonneg.mpr hResidual
        have hXiNonneg : 0 ≤ ξ := le_trans (norm_nonneg (cdtConstraintResidual c A d)) hResidual
        have hSum : 0 ≤ ξ + ‖cdtConstraintResidual c A d‖ := by
          nlinarith [hXiNonneg, norm_nonneg (cdtConstraintResidual c A d)]
        have hMul :
            0 ≤ (ξ - ‖cdtConstraintResidual c A d‖) *
              (ξ + ‖cdtConstraintResidual c A d‖) := mul_nonneg hSub hSum
        nlinarith
      have hScaled :
          0 ≤ (muStar / 2) *
            (ξ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2) := by
        have hHalf : 0 ≤ muStar / 2 := by
          nlinarith [hOptimality.mu_nonneg]
        exact mul_nonneg hHalf hXiSq
      simpa [hResidualEq] using hScaled
  have hDifference :=
    cdtObjectiveDifference_eq_shiftedHessian (B := B) (g := g) (A := A) (c := c)
      (Δ := Δ) (ξ := ξ) (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      (d := d) hOptimality hB
  have hNonnegDifference : 0 ≤ cdtObjective B g d - cdtObjective B g dStar := by
    rw [hDifference]
    nlinarith
  linarith

end
