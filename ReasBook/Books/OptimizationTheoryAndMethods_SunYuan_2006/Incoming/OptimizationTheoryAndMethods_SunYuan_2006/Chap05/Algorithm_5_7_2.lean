/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.LBFGS
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.LBFGS.Run

open scoped InnerProductSpace

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Algorithm_5_7_2.lean
Algorithm 5.7.2 uses the operator-valued two-loop recursion from Algorithm 5.7.1,
the Chapter 5 secant curvature condition, and the Chapter 2 Wolfe–Powell parameters.
-/
#check (_root_.LBFGSMethod : (n : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → Type)

#check (_root_.LBFGS.scalingMatrix :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.LBFGS.historyWindow :
  ∀ {n : ℕ}, (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin n)) →
    (m k : ℕ) → List (LBFGS.CorrectionPair (EuclideanSpace ℝ (Fin n))))

#check (_root_.LBFGS.initialMatrix :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → (ℕ → EuclideanSpace ℝ (Fin n)) →
    (ℕ → EuclideanSpace ℝ (Fin n)) → ℕ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.LBFGSMethod.instCoeFun :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    CoeFun (LBFGSMethod n f) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)))

#check (_root_.LBFGSMethod.terminatedAt :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ},
    LBFGSMethod n f → ℕ → Prop)

#check (_root_.LBFGSMethod.x_eq_succ_of_terminatedAt :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ},
    A.terminatedAt k → A.x (k + 1) = A.x k)

#check (_root_.LBFGSMethod.g_eq_succ_of_terminatedAt :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ},
    A.terminatedAt k → A.g (k + 1) = A.g k)

#check (_root_.LBFGSMethod.gradient_eq :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) (k : ℕ),
    gradient f (A.x k) = A.g k)

#check (_root_.LBFGSMethod.H0_isSymm :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f),
    A.H0.IsSymm)

#check (_root_.LBFGSMethod.secant_curvature_pos :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ},
    A.ε < ‖A.g k‖ → 0 < dotProduct (A.s k) (A.y k))

#check (_root_.LBFGSMethod.scalingDenom_ne_zero :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ},
    A.ε < ‖A.g k‖ → ‖A.y k‖ ^ 2 ≠ 0)

#check (_root_.LBFGSMethod.stepSpec :
  ∀ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ}, A.ε < ‖A.g k‖ →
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
      ‖A.y k‖ ^ 2 ≠ 0)
