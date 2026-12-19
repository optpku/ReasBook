/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Matrix.Rayleigh

-- `ContinuousLinearMap.rayleighQuotient` in `Mathlib.Analysis.InnerProductSpace.Rayleigh`
-- is the real-valued Euclidean-space analogue of this complex coordinate quotient.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_9.lean
Chapter01 Definition 1.2.9 defines the matrix-side complex Rayleigh quotient by
`uᴴ A u / uᴴ u`. The quotient itself is unconditional. The reality laws assume
that the matrix is Hermitian, and companion results can impose a nonzero-vector condition. -/
#check (_root_.Matrix.rayleighQuotient :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) → ℂ)

#check (_root_.Matrix.rayleighQuotient_def :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ),
    Matrix.rayleighQuotient A u =
      dotProduct (star u) (A.mulVec u) / dotProduct (star u) u)

#check (_root_.Matrix.rayleighQuotient_im_eq_zero :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → ∀ (u : Fin n → ℂ),
    RCLike.im (Matrix.rayleighQuotient A u) = 0)

#check (_root_.Matrix.rayleighQuotient_eq_ofReal_re :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → ∀ (u : Fin n → ℂ),
    Matrix.rayleighQuotient A u = (Complex.re (Matrix.rayleighQuotient A u) : ℂ))
