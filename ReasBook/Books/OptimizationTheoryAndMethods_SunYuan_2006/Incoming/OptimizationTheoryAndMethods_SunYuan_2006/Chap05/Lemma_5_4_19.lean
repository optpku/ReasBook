/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_19
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_21.Bridge

-- S-029-L220
-- Use the Hessian-run conversion from the DFP/BFGS bridge.
recall _root_.DFPHessianRun.toGeneralQuasiNewtonMethod {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (A : DFPHessianRun D f) :
    GeneralQuasiNewtonMethod f

noncomputable section
section Chapter05Lemma5419
variable {n : ℕ}
open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
namespace DFPFrobenius

-- S-029-L105
recall _root_.DFPFrobenius.dfpOneThirdConditionInNeighborhood_of_onBall {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f}
    (h_ball : dfpOneThirdConditionOnBall h) :
    frobeniusDfpOneThirdConditionInNeighborhood h

end DFPFrobenius
end Chapter05Lemma5419
end

noncomputable section
section Chapter05Lemma5419
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
open DFPFrobenius (DFPHessianRun dfpErrorAngle
  dfpErrorAngle_eq_weightedRatio_of_den_ne_local toEuclideanLin_mul_apply)

-- S-029-L303
recall _root_.exists_local_dfp_error_contraction_constants (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : frobeniusDfpOneThirdConditionInNeighborhood h) :
    ∃ ρ > 0, ∃ δ > 0, ∃ β1 > 0, ∃ β2 > 0, ∃ β3 > 0, ∀ (A : DFPFrobenius.DFPHessianRun D f) (k : ℕ),
      A.x k ∈ Metric.ball h.xStar ρ →
      A.x (k + 1) ∈ Metric.ball h.xStar ρ →
      frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) < δ →
        frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B (k + 1) - frobeniusDfpReferenceHessian h) ≤
          (Real.sqrt
              (1 -
                β1 *
                  (DFPFrobenius.dfpErrorAngle (frobeniusDfpReferenceHessian h) (A.B k) (A.x (k + 1) - A.x k)) ^
                    (2 : ℕ)) +
            β2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar) *
              frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) +
            β3 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar

end Chapter05Lemma5419
end
