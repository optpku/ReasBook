/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_7_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.LBFGS.Run
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling for this refine pass:
-- * primary domain: Euclidean L-BFGS method data on Chapter 5's real Hilbert-space model;
-- * sampled owners in this domain:
--   `LBFGS.twoLoop`,
--   `LBFGS.CorrectionPair`,
--   `satisfiesCurvatureCondition`,
--   `HasGradientAt`;
-- * source-facing owner kept here: `LBFGSMethod`;
-- * core/canonical owners reused here: the Algorithm 5.7.1 two-loop-recursion surface, the
--   Chapter 5 curvature owner, and the Chapter 2 Wolfe-Powell parameter owner;
-- * primitive data here: iterate / gradient / direction / line-search / secant sequences, the
--   initial Euclidean matrix, the memory bound, and the L-BFGS-specific step laws;
-- * derived API here: secant-curvature positivity, symmetry of the initial matrix, gradient
--   equality, post-termination gradient stabilization, and the nonzero scaling denominator.

#check @LBFGS.scalingMatrix
#check @LBFGS.historyWindow
#check @LBFGS.initialMatrix

#check @_root_.LBFGSMethod

/-- An L-BFGS method can be used as its iterate sequence `x`. -/
instance : CoeFun (LBFGSMethod n f) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)) where
  coe A := A.x

#check @_root_.LBFGSMethod.terminatedAt

#check @_root_.LBFGSMethod.x_eq_succ_of_terminatedAt

#check @_root_.LBFGSMethod.g_eq_succ_of_terminatedAt

#check @_root_.LBFGSMethod.gradient_eq

#check @_root_.LBFGSMethod.H0_isSymm

#check @_root_.LBFGSMethod.secant_curvature_pos

#check @_root_.LBFGSMethod.scalingDenom_ne_zero

#check @_root_.LBFGSMethod.stepSpec
example {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    A.d k =
        -LBFGS.twoLoop
          (LBFGS.initialMatrix A.H0 A.s A.y k).toEuclideanLin
          (A.g k)
          (LBFGS.historyWindow A.s A.y A.m k) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      f (A.x k + A.α k • A.d k) ≤
        f (A.x k) + A.rho * A.α k * inner ℝ (A.g k) (A.d k) ∧
      A.sigma * inner ℝ (A.g k) (A.d k) ≤ inner ℝ (A.g (k + 1)) (A.d k) ∧
      A.s k = A.x (k + 1) - A.x k ∧
      A.y k = A.g (k + 1) - A.g k ∧
      0 < dotProduct (A.s k) (A.y k) ∧
      ‖A.y k‖ ^ 2 ≠ 0 := by
  apply _root_.LBFGSMethod.stepSpec <;> assumption

end
