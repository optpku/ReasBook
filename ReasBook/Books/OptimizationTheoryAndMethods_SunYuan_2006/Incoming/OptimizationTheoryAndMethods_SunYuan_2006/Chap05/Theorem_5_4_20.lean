/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20
import Mathlib.Tactic.Recall

noncomputable section
section Chapter05Theorem5420
open Filter
open scoped MatrixOrder
open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Operator" => Point →L[ℝ] Point
open Chapter05Theorem5420LocalContraction

-- S-039-L82
recall _root_.dfpMethod_tendsto_and_superlinear_of_small_initial_errors (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ B0 : Matrix (Fin n) (Fin n) ℝ,
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      DFPSmallStartSuperlinearConvergence D f h.xStar x0 B0

end Chapter05Theorem5420
end
