/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Matrix.Pseudoinverse

open scoped Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_5.lean
For a singular value decomposition `A = U * D * Vᴴ`, the Moore–Penrose pseudoinverse is
`A⁺ = V * D⁺ * Uᴴ`. Formula (1.2.54) computes `D⁺` by transposing the rectangular diagonal
matrix and taking reciprocals of its nonzero entries. -/
#check (_root_.Matrix.pseudoinverse_eq_mul_pseudoinverse_of_singularValueDecomposition :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ),
    Matrix.IsSingularValueDecomposition A U D V → A⁺ = V * D⁺ * Uᴴ)

#check (_root_.Matrix.pseudoinverse_apply_of_isRectangularDiagonal :
  ∀ {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℂ), Matrix.IsRectangularDiagonal D →
    ∀ (i : Fin n) (j : Fin m),
      D⁺ i j = if i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0)
