/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.SR1

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_1_extra_2.lean
Symmetric rank-one inverse-Hessian update on the Euclidean space of dimension `n`.
-/
#check (_root_.SR1.update :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin n) ℝ)

#check (_root_.SR1.residual :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n))

#check (_root_.SR1.update_def :
  ∀ (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)),
    SR1.update H s y =
      H + (dotProduct (SR1.residual H y s) y)⁻¹ •
        Matrix.vecMulVec (SR1.residual H y s) (SR1.residual H y s))

#check (_root_.SR1.update_secant :
  ∀ (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)),
    dotProduct (SR1.residual H y s) y ≠ 0 → (SR1.update H s y).toEuclideanLin y = s)

#check (_root_.SR1.update_isSymm :
  ∀ {H : Matrix (Fin n) (Fin n) ℝ}, H.IsSymm → ∀ (s y : EuclideanSpace ℝ (Fin n)),
    (SR1.update H s y).IsSymm)
