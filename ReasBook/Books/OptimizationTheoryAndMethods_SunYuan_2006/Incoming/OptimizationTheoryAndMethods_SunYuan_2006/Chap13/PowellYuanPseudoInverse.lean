/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.MoorePenrose

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap13/PowellYuanPseudoInverse.lean
In the Powell–Yuan method, `B` represents the stage pseudoinverse `A_k⁺`
and `A` represents the stage Jacobian `A_k`.
-/
#check (_root_.Matrix.IsMoorePenroseInverse :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ → Prop)

#check (_root_.Matrix.isMoorePenroseInverse_iff_inverse_first :
  ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ),
    Matrix.IsMoorePenroseInverse B A ↔
      A * B * A = A ∧
        B * A * B = B ∧
        (A * B).transpose = A * B ∧
        (B * A).transpose = B * A)
