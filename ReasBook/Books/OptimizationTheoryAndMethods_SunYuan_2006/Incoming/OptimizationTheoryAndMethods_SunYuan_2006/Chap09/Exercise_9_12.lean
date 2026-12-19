/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter09.Exercise_9_11
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

open Matrix

/-
Exercise 9.11 identifies the inverse KKT blocks U, W, and T. The generalized-elimination
formulas below use the reduced projection P and a right inverse Y of Aᵀ.
-/

-- The linear operator P and its defining formula (9.3.31).
#check (_root_.EqualityConstrained.reducedProjection :
  ∀ {n k : ℕ}, Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin k) ℝ →
    Matrix (Fin n) (Fin n) ℝ)

#check (_root_.EqualityConstrained.reducedProjection_eq :
  ∀ {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ),
    EqualityConstrained.reducedProjection G Z = 1 - G * Z * (Zᵀ * G * Z)⁻¹ * Zᵀ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_12.lean
Part (1), formula (9.3.58) for the primal-to-primal inverse KKT block U. -/
#check (_root_.EqualityConstrained.kktInverseU_eq_reduced :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    Function.Injective A.mulVec → G.IsSymm → IsReducedNullMatrix A Z →
    (Zᵀ * G * Z).PosDef → kktInverseU G A = Z * (Zᵀ * G * Z)⁻¹ * Zᵀ)

#check (_root_.EqualityConstrained.reducedProjection_transpose_eq :
  ∀ {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ),
    G.IsSymm → (Zᵀ * G * Z).PosDef →
    (EqualityConstrained.reducedProjection G Z)ᵀ = 1 - (Z * (Zᵀ * G * Z)⁻¹ * Zᵀ) * G)

#check (_root_.EqualityConstrained.reducedProjection_transpose_mul_eq_zero :
  ∀ {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ),
    G.IsSymm → (Zᵀ * G * Z).PosDef → (EqualityConstrained.reducedProjection G Z)ᵀ * Z = 0)

#check (_root_.EqualityConstrained.reducedProjection_transpose_mul_rightInverse :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    G.IsSymm → Aᵀ * Y = 1 → IsReducedNullMatrix A Z → (Zᵀ * G * Z).PosDef →
    (EqualityConstrained.reducedProjection G Z)ᵀ * Y * Aᵀ =
      (EqualityConstrained.reducedProjection G Z)ᵀ)

-- Part (2), formula (9.3.59) for the dual-to-primal inverse KKT block W.
#check (_root_.EqualityConstrained.kktInverseW_eq_reduced :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    Function.Injective A.mulVec → G.IsSymm → Aᵀ * Y = 1 → IsReducedNullMatrix A Z →
    (Zᵀ * G * Z).PosDef → kktInverseW G A = -(EqualityConstrained.reducedProjection G Z)ᵀ * Y)

-- Part (3), formula (9.3.60) for the dual-to-multiplier inverse KKT block T.
#check (_root_.EqualityConstrained.kktInverseT_eq_reduced :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    Function.Injective A.mulVec → G.IsSymm → Aᵀ * Y = 1 → IsReducedNullMatrix A Z →
    (Zᵀ * G * Z).PosDef →
    kktInverseT G A = -Yᵀ * G * (EqualityConstrained.reducedProjection G Z)ᵀ * Y)
