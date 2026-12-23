/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.Bordered

open scoped Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Exercise_11_7.lean
Equation (11.5.39). For invertible `B`, the bordered matrix is invertible exactly when the
scalar Schur complement is nonzero. The criterion also holds without symmetry of `B`.
-/
#check (_root_.Matrix.isUnit_bordered_iff :
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β : ℝ),
    IsUnit B → (IsUnit (Matrix.bordered B b β) ↔ Matrix.borderedSchurComplement B b β ≠ 0))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Exercise_11_7.lean
Equation (11.5.40). For symmetric invertible `B` and an invertible bordered matrix, the
inverse is the block diagonal term plus the scaled rank-one correction with vector
`[B⁻¹ b; -1]` in both slots of the outer product.
-/
#check (_root_.Matrix.inv_bordered_eq :
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (β : ℝ),
    B.IsSymm → IsUnit B → IsUnit (Matrix.bordered B b β) →
      (Matrix.bordered B b β)⁻¹ =
        Matrix.fromBlocks B⁻¹ 0 0 0 +
          (Matrix.borderedSchurComplement B b β)⁻¹ •
            Matrix.vecMulVec (Matrix.borderedRankOneVector B b) (Matrix.borderedRankOneVector B b))
