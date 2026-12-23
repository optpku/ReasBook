/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2

open Matrix
open scoped BigOperators RealSymmetricMatrixSpace

/- Definition 7.20 uses the Frobenius geometry on real symmetric matrices.
Chapter 5 supplies the notation `𝕊^n` for the real symmetric submodule. The shared
symmetric Frobenius module supplies the inherited pairing and norm on this
submodule and the entrywise evaluation of the pairing. Mathlib's
`Matrix.frobenius_norm_def` gives the ambient matrix Frobenius norm formula. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_20.lean
Definition 7.20: on `𝕊^n`, the Frobenius inner product is the inherited real
inner product `RealSymmetricMatrixSpace.frobeniusInner`. -/
#check (_root_.RealSymmetricMatrixSpace.frobeniusInner : ∀ {n : ℕ}, 𝕊^n → 𝕊^n → ℝ)

/- The associated Frobenius norm on `𝕊^n` is the inherited norm and equals
the square root of the Frobenius self-pairing. -/
#check (_root_.RealSymmetricMatrixSpace.norm_eq_sqrt_frobeniusInner :
  ∀ {n : ℕ} (X : 𝕊^n), ‖X‖ = Real.sqrt ⟪X, X⟫_F)

/- The entrywise expansion of the Frobenius pairing is the double sum of
the products of the corresponding entries. -/
#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_eq_sum_entrywise_mul :
  ∀ {n : ℕ} (X Y : 𝕊^n),
    ⟪X, Y⟫_F =
      ∑ i : Fin n, ∑ j : Fin n,
        ((X : Matrix (Fin n) (Fin n) ℝ) i j) * ((Y : Matrix (Fin n) (Fin n) ℝ) i j))
