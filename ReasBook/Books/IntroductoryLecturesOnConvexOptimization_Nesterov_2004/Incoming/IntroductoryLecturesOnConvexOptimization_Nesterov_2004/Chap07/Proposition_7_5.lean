/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_21

import ReasLib.LinearAlgebra.Matrix.GramWork

open scoped Matrix.Norms.Frobenius

set_option linter.hashCommand false

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_5.lean
Proposition 7.5 [Chapter7_2.json:38]. For real square coefficient matrices
`A₁, …, Aₚ` of size `n × n`, the Frobenius Gram matrix has entries
`G^(i,j) = ⟪Aᵢ, Aⱼ⟫_F`. Its formation and inversion have modeled costs `p^2 n^2`
and `p^3`, respectively. Under `p < n (n + 1) / 2`, the total modeled work is
bounded by a constant multiple of `p^2 n^2`. -/
#check (_root_.Matrix.gramWork_has_quadratic_bound :
  ∀ {n p : ℕ}, p < n * (n + 1) / 2 →
    ∃ C : ℕ, Matrix.gramWork n p ≤ C * (p ^ 2 * n ^ 2))

section

variable (p n : ℕ)

/- The coefficient pairing is the entrywise Frobenius pairing from Definition 7.21. -/
#check (_root_.Matrix.gram ℝ :
  (Fin p → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin p) (Fin p) ℝ)

end

#check (_root_.Matrix.gramWork : ℕ → ℕ → ℕ)

#check (_root_.Matrix.gramWork_eq :
  ∀ n p : ℕ, Matrix.gramWork n p = p ^ 2 * n ^ 2 + p ^ 3)

#check (_root_.Matrix.gramWork_le_two_mul :
  ∀ {n p : ℕ}, p < n * (n + 1) / 2 →
    Matrix.gramWork n p ≤ 2 * (p ^ 2 * n ^ 2))
