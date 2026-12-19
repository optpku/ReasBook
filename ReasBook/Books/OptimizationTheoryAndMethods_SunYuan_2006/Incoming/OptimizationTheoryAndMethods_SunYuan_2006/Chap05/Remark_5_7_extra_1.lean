/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import ReasLib.Optimization.BFGS.InverseUpdate
import ReasLib.Optimization.LBFGS.Matrix

/- Remark 5.7-extra-1 uses the identity-initialized inverse BFGS update and
the one-pair specialization of Algorithm 5.7.1 with its derived reciprocal curvature. -/
#check (_root_.BFGS.memorylessInverseUpdate :
  {n : ℕ} → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.BFGS.memorylessInverseUpdate_eq_product :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)),
    BFGS.memorylessInverseUpdate s y =
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec s s)

#check (_root_.BFGS.memorylessInverseUpdate_secant :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)), dotProduct s y ≠ 0 →
    Matrix.toEuclideanLin (BFGS.memorylessInverseUpdate s y) y = s)

#check (_root_.BFGS.memorylessInverseUpdate_eq_gram :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)),
    BFGS.memorylessInverseUpdate s y =
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).transpose *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec s s)

#check (_root_.BFGS.rightFactor_mulVec :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) (ρ : ℝ),
    (1 - ρ • Matrix.vecMulVec y s).mulVec x = x - (ρ * dotProduct s x) • y)

#check (_root_.BFGS.rightFactor_dotProduct_ne_zero_of_mulVec_eq_zero :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ), x ≠ 0 →
    (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).mulVec x = 0 →
    dotProduct s x ≠ 0)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Remark_5_7_extra_1.lean
The memoryless BFGS matrix is positive definite under positive curvature. -/
#check (_root_.BFGS.memorylessInverseUpdate_posDef :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)), 0 < dotProduct s y →
    (BFGS.memorylessInverseUpdate s y).PosDef)

#check (_root_.LBFGS.twoLoop_singleton_eq_memorylessInverseUpdate :
  ∀ {n : ℕ} (g s y : EuclideanSpace ℝ (Fin n)),
    let entry : LBFGS.CorrectionPair (EuclideanSpace ℝ (Fin n)) := { s := s, y := y }
    LBFGS.twoLoop (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g [entry] =
      Matrix.toEuclideanLin (BFGS.memorylessInverseUpdate s y) g)
