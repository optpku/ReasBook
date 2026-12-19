/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_22
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
section Chapter05Theorem5422
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Operator" => Point →L[ℝ] Point
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-040-L139
recall _root_.inverseBfgsMethod_converges_of_small_initial_errors (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : bfgsOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 H0,
      ‖x0 - h.xStar‖ < ε →
      bfgsMatrixNorm (quasiNewtonHessianMatrix f h.xStar) (H0 - bfgsReferenceInverse h) < δ →
      H0.PosDef →
      InverseBFGSSmallStartConvergence D f h.xStar x0 H0

end Chapter05Theorem5422
end
