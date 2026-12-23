/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_2.lean
Chapter01 Exercise 1.2

The six comparisons among the absolute-sum, Euclidean, and coordinate supremum norms are
proved in `ReasLib.Analysis.Normed.Lp.CoordinateNorm`, which also defines `lpNorm`.
The chapter introduces the notation `‖·‖₁`, `‖·‖₂`, and `‖·‖∞` in Definition 1.2.1
and refers to these inequalities in Definition 1.2.3 (2)–(7).
-/
#check (@_root_.vectorTwoNorm_le_vectorOneNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    l2Norm x ≤ l1Norm x)

#check (@_root_.vectorOneNorm_le_sqrt_mul_vectorTwoNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    l1Norm x ≤ Real.sqrt (n : ℝ) * l2Norm x)

#check (@_root_.vectorInfNorm_le_vectorTwoNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    linftyNorm x ≤ l2Norm x)

#check (@_root_.vectorTwoNorm_le_sqrt_mul_vectorInfNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    l2Norm x ≤ Real.sqrt (n : ℝ) * linftyNorm x)

#check (@_root_.vectorInfNorm_le_vectorOneNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    linftyNorm x ≤ l1Norm x)

#check (@_root_.vectorOneNorm_le_nat_mul_vectorInfNorm : ∀ {n : ℕ} (x : Fin n → ℝ),
    l1Norm x ≤ (n : ℝ) * linftyNorm x)
