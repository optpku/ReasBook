/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.ThirdOrderTensor.SymmetricInterpolation

open ThirdOrderTensor.SymmetricInterpolation

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_3_5.lean
Theorem 6.3.5, problem (6.3.43). The symmetric interpolant with least full Frobenius norm
is the sum of the three placements of each coefficient among two copies of its site.
The coefficients are uniquely determined by the diagonal interpolation equations.
The book's condition `p ≤ n` follows from linear independence of the sites in `ℝ^n`.
-/
#check (_root_.ThirdOrderTensor.SymmetricInterpolation.leastNormSolution_spec :
  ∀ {n p : ℕ} (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s),
    leastNormSolution s a hlin = combination s (leastNormCoefficients s a hlin) ∧
      IsLeastNormSolution s a (leastNormSolution s a hlin))

#check (_root_.ThirdOrderTensor.SymmetricInterpolation.exists_isLeastNormSolution :
  ∀ {n p : ℕ} (s a : Fin p → EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ s →
    ∃ T : ThirdOrderTensor n, IsLeastNormSolution s a T)

#check (_root_.ThirdOrderTensor.SymmetricInterpolation.existsUnique_isLeastNormSolution :
  ∀ {n p : ℕ} (s a : Fin p → EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ s →
    ∃! T : ThirdOrderTensor n, IsLeastNormSolution s a T)

#check (_root_.ThirdOrderTensor.SymmetricInterpolation.leastNormCoefficients_spec :
  ∀ {n p : ℕ} (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s),
    leastNormSolution s a hlin = combination s (leastNormCoefficients s a hlin) ∧
      CombinationInterpolates s a (leastNormCoefficients s a hlin))

#check (_root_.ThirdOrderTensor.SymmetricInterpolation.existsUnique_leastNormCoefficients :
  ∀ {n p : ℕ} (s a : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s),
    ∃! b : Fin p → EuclideanSpace ℝ (Fin n),
      leastNormSolution s a hlin = combination s b ∧ CombinationInterpolates s a b)

#check (_root_.ThirdOrderTensor.SymmetricInterpolation.IsLeastNormSolution.existsUnique_coefficients :
  ∀ {n p : ℕ} {s a : Fin p → EuclideanSpace ℝ (Fin n)}, LinearIndependent ℝ s →
    ∀ {T : ThirdOrderTensor n}, IsLeastNormSolution s a T →
      ∃! b : Fin p → EuclideanSpace ℝ (Fin n),
        T = combination s b ∧ CombinationInterpolates s a b)
