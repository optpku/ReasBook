/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import ReasLib.Analysis.Matrix.SymmetricFrobenius

open Matrix
open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_42.lean
Definition 6.42: for a real symmetric matrix `X : 𝕊^n` and a natural exponent `k`,
the quantity `π_k(X)`, written `π[k] X`, is the ambient trace `Trace (X^k)`.
The power on `𝕊^n` is induced by the ambient matrix power, and its trace
equals the Frobenius pairing `⟪1, X^k⟫_F`. The trace-power map also appears
in the Hessian formula of Theorem 6.9. -/
#check (_root_.RealSymmetricMatrixSpace.powerTrace :
  ∀ {n : ℕ}, ℕ → 𝕊^n → ℝ)

#check (_root_.RealSymmetricMatrixSpace.instPowNat :
  ∀ {n : ℕ}, Pow (𝕊^n) ℕ)

#check (_root_.RealSymmetricMatrixSpace.coe_pow :
  ∀ {n : ℕ} (X : 𝕊^n) (k : ℕ),
    ((X ^ k : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ) = (X : Matrix (Fin n) (Fin n) ℝ) ^ k)

#check (_root_.RealSymmetricMatrixSpace.powerTrace_def :
  ∀ {n : ℕ} (k : ℕ) (X : 𝕊^n),
    π[k] X = Matrix.trace ((X : Matrix (Fin n) (Fin n) ℝ) ^ k))

#check (_root_.RealSymmetricMatrixSpace.powerTrace_eq_frobeniusInner_one :
  ∀ {n : ℕ} (k : ℕ) (X : 𝕊^n), π[k] X = ⟪(1 : 𝕊^n), X ^ k⟫_F)
