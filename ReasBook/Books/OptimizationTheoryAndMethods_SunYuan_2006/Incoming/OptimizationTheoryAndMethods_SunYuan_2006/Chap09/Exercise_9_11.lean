/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

open Matrix

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_11.lean
Chapter09 Exercise 9.11 (1), equation (9.3.53). The inverse KKT decomposition
(9.3.50) names its (1,1), (1,2), and (2,2) blocks U, W, and T respectively.
The three formulas assume a positive-definite Hessian and full column rank.
-/
#check (_root_.kktInverseU_eq :
  ∀ {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ),
    G.PosDef → Matrix.rank A = m →
      kktInverseU G A = G⁻¹ - G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹ * A.transpose * G⁻¹)

/- Chapter09 Exercise 9.11 (2), equation (9.3.54) for the W block. -/
#check (_root_.kktInverseW_eq :
  ∀ {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ),
    G.PosDef → Matrix.rank A = m →
      kktInverseW G A = -(G⁻¹ * A * (A.transpose * G⁻¹ * A)⁻¹))

/- Chapter09 Exercise 9.11 (3), equation (9.3.55) for the T block. -/
#check (_root_.kktInverseT_eq :
  ∀ {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ),
    G.PosDef → Matrix.rank A = m →
      kktInverseT G A = -((A.transpose * G⁻¹ * A)⁻¹))
