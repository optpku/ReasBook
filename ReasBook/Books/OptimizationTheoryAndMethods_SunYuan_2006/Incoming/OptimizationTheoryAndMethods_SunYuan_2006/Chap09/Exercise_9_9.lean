/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import ReasLib.LinearAlgebra.Matrix.NullSpaceCorrection

open Matrix
open scoped Matrix

/- The generic correction (9.3.42) sends the seed V to (I - U Aᵀ) V. -/
#check (_root_.Matrix.nullSpaceCorrection :
  ∀ {m k : ℕ}, Matrix (Sum (Fin m) (Fin k)) (Fin m) ℝ →
    Matrix (Sum (Fin m) (Fin k)) (Fin m) ℝ →
    Matrix (Sum (Fin m) (Fin k)) (Fin k) ℝ →
    Matrix (Sum (Fin m) (Fin k)) (Fin k) ℝ)

#check (_root_.Matrix.nullSpaceCorrection_eq :
  ∀ {m k : ℕ} (U A : Matrix (Sum (Fin m) (Fin k)) (Fin m) ℝ)
    (V : Matrix (Sum (Fin m) (Fin k)) (Fin k) ℝ),
    Matrix.nullSpaceCorrection U A V = (1 - U * A.transpose) * V)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_9.lean
Chapter09 Exercise 9.9 (1). For Aᵀ = [B  N], inserting the seed [[0], [I_(n-m)]]
into (9.3.42) recovers the standard choice [[-B⁻¹ N], [I_(n-m)]] in (9.3.37)–(9.3.38).
-/
#check (_root_.Matrix.nullSpaceCorrection_blockSeed :
  ∀ {m k : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin m) (Fin k) ℝ),
    Matrix.nullSpaceCorrection
        (Matrix.fromRows B⁻¹ (0 : Matrix (Fin k) (Fin m) ℝ))
        (Matrix.fromCols B N)ᵀ
        (Matrix.fromRows (0 : Matrix (Fin m) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)) =
      Matrix.fromRows (-(B⁻¹ * N)) (1 : Matrix (Fin k) (Fin k) ℝ))

/- Chapter09 Exercise 9.9 (2). For the QR-based choice (9.3.40), substituting V = Q₂9340
into (9.3.42) recovers Q₂9340 under the null-block relation A9340ᵀ Q₂9340 = 0. -/
#check (_root_.Matrix.nullSpaceCorrection_eq_self_of_transpose_mul_eq_zero :
  ∀ {m k : ℕ} (A9340 U9340 : Matrix (Sum (Fin m) (Fin k)) (Fin m) ℝ)
    (Q₂9340 : Matrix (Sum (Fin m) (Fin k)) (Fin k) ℝ),
    A9340.transpose * Q₂9340 = 0 →
    Matrix.nullSpaceCorrection U9340 A9340 Q₂9340 = Q₂9340)
