/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

section

variable {n m : ℕ}

section Lemma1215

variable
  (method :
    _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
  (xStar : LagrangeNewtonPoint n)
  (lambdaStar : LagrangeNewtonMultiplier m)

namespace LagrangeNewtonMethod

section Main

variable (problem : EqualityConstrainedProblem n m)
include problem

omit method xStar lambdaStar problem in
/-- Helper for Chapter12 Lemma 12.1.5: the `WithLp` norm of a primal-dual pair is bounded by the
sum of the norms of its primal and multiplier blocks. -/
lemma withLpNorm_pair_le_sum
    (z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :
    ‖WithLp.toLp 2 z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  have hSplit :
      WithLp.toLp 2 z =
        WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m)) +
          WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2) := by
    have hPairDecomp :
        z = (z.1, (0 : LagrangeNewtonMultiplier m)) +
          ((0 : LagrangeNewtonPoint n), z.2) := by
      ext <;> simp
    -- Split the pair into its primal and multiplier blocks before applying the linearity of
    -- `WithLp.toLp`.
    calc
      WithLp.toLp 2 z =
          WithLp.toLp 2
            ((z.1, (0 : LagrangeNewtonMultiplier m)) +
              ((0 : LagrangeNewtonPoint n), z.2)) := by
              exact congrArg (WithLp.toLp 2) hPairDecomp
      _ =
          WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m)) +
            WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2) := by
              rw [WithLp.toLp_add]
  -- Compare the full `WithLp` norm with the sum of the two block norms.
  calc
    ‖WithLp.toLp 2 z‖
        =
      ‖WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m)) +
          WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2)‖ := by
            simpa using congrArg norm hSplit
    _ ≤ ‖WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m))‖ +
          ‖WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2)‖ := by
            exact norm_add_le _ _
    _ = ‖z.1‖ + ‖z.2‖ := by
          simp

/-- Helper for Chapter12 Lemma 12.1.5: splitting a matrix as `W0 + (W - W0)` splits its
Euclidean action on any vector into the frozen part plus the live correction. -/
lemma matrixToEuclideanLin_sub_split
    (W W0 : Matrix (Fin n) (Fin n) ℝ)
    (v : LagrangeNewtonPoint n) :
    Matrix.toEuclideanLin W v =
      Matrix.toEuclideanLin W0 v + Matrix.toEuclideanLin (W - W0) v := by
  -- Rewrite `W` once as the frozen matrix plus the live difference, then use linearity of the
  -- matrix action in the matrix argument.
  have hMatrixSplit : W = W0 + (W - W0) := by
    ext row col
    simp
  have hActionAdd :
      Matrix.toEuclideanLin (W0 + (W - W0)) =
        Matrix.toEuclideanLin W0 + Matrix.toEuclideanLin (W - W0) := by
    simpa using
      (Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonPoint n →ₗ[ℝ] LagrangeNewtonPoint n)).map_add W0 (W - W0)
  calc
    Matrix.toEuclideanLin W v = Matrix.toEuclideanLin (W0 + (W - W0)) v := by
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.toEuclideanLin M v) hMatrixSplit
    _ = (Matrix.toEuclideanLin W0 + Matrix.toEuclideanLin (W - W0)) v := by
      exact congrArg (fun f : LagrangeNewtonPoint n →ₗ[ℝ] LagrangeNewtonPoint n ↦ f v) hActionAdd
    _ = Matrix.toEuclideanLin W0 v + Matrix.toEuclideanLin (W - W0) v := by
      rfl

/-- Helper for Chapter12 Lemma 12.1.5: the live `lambda`-dependent Hessian correction contributes
only to the upper block of the exact trial-pair rhs owner. -/
def liveLambdaHessianCorrectionPair
    (k : ℕ) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  let x := method.iterate k
  let lam := method.multiplier k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let W0 := hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) x
  (Matrix.toEuclideanLin (W - W0) (x - xStar), 0)

/-- Helper for Chapter12 Lemma 12.1.5: the frozen current-base rhs slice at stage `k`, written in
the exact owner later consumed by the trial-pair rhs asymptotic estimates. -/
def currentBaseFrozenPointSlice
    (k : ℕ) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  let x := method.iterate k
  let W0 := hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) x
  let A := problem.constraintGradientMatrix x
  ( Matrix.toEuclideanLin W0 (x - xStar) -
      (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar)
  , problem.constraintVector x -
      WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp) )

/-- Helper for Chapter12 Lemma 12.1.5: the exact rhs owner consumed by the trial-pair transport,
packaged under a single stable name so downstream inverse-transport lemmas do not need to
re-normalize the long `let`-binder spelling. -/
def exactTrialPairRhsSlice
    (k : ℕ) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  let x := method.iterate k
  let lam := method.multiplier k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let A := problem.constraintGradientMatrix x
  ( Matrix.toEuclideanLin W (x - xStar) -
      (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar)
  , problem.constraintVector x -
      WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp) )

/-- Helper for Chapter12 Lemma 12.1.5: the exact trial-pair rhs owner splits into the frozen
current-base point-slice term plus the live lambda-Hessian correction. -/
lemma exactTrialPairRhs_decomposition_currentBase
    (k : ℕ) :
    exactTrialPairRhsSlice method xStar lambdaStar problem k =
      currentBaseFrozenPointSlice method xStar lambdaStar problem k +
        liveLambdaHessianCorrectionPair method xStar lambdaStar problem k := by
  let x := method.iterate k
  let lam := method.multiplier k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let W0 := hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) x
  let A := problem.constraintGradientMatrix x
  have hActionSplit :
      Matrix.toEuclideanLin W (x - xStar) =
        Matrix.toEuclideanLin W0 (x - xStar) +
          Matrix.toEuclideanLin (W - W0) (x - xStar) := by
    -- Route correction: use the dedicated matrix-action split helper instead of repeating the
    -- coordinatewise `ext` algebra inside this exact-owner decomposition.
    simpa using matrixToEuclideanLin_sub_split W W0 (x - xStar)
  have hUpper :
      Matrix.toEuclideanLin W (x - xStar) -
          (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar) =
        (Matrix.toEuclideanLin W0 (x - xStar) -
            (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar)) +
          Matrix.toEuclideanLin (W - W0) (x - xStar) := by
    -- Push the matrix-action split through the fixed residual subtraction once, then normalize
    -- the resulting vector-space expression.
    have hUpperRaw :
        Matrix.toEuclideanLin W (x - xStar) -
            (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar) =
          (Matrix.toEuclideanLin W0 (x - xStar) +
              Matrix.toEuclideanLin (W - W0) (x - xStar)) -
            (gradient problem.objective x - Matrix.toEuclideanLin A lambdaStar) := by
      rw [hActionSplit]
    simpa [sub_add_eq_add_sub] using hUpperRaw
  -- Split only the upper rhs block into the frozen current-base contribution and the live
  -- lambda-Hessian correction; the lower block is already in the frozen current-base owner.
  refine Prod.ext ?_ ?_
  · simpa [exactTrialPairRhsSlice, currentBaseFrozenPointSlice, liveLambdaHessianCorrectionPair,
      x, lam, W, W0, A] using hUpper
  -- The multiplier block is already in the frozen current-base owner, so the correction adds
  -- only zero there.
  · simp [exactTrialPairRhsSlice, currentBaseFrozenPointSlice, liveLambdaHessianCorrectionPair,
      x, lam, W, W0, A]

/-- Helper for Chapter12 Lemma 12.1.5: the `WithLp` norm of the frozen current-base pair is
bounded by the sum of the norms of its primal and multiplier blocks. -/
lemma currentBaseFrozenPointSlice_norm_le_upper_lower
    (k : ℕ) :
    ‖WithLp.toLp 2
        (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖ ≤
      ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖ +
        ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖ := by
  -- Route correction: keep the exact owner spelling here, but discharge the norm comparison
  -- through the generic pair helper so downstream quadratic estimates do not reopen this algebra.
  simpa using
    withLpNorm_pair_le_sum
      (z := currentBaseFrozenPointSlice method xStar lambdaStar problem k)

end Main

end LagrangeNewtonMethod

end Lemma1215

end
