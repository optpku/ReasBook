/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Matrix.Symmetric

open Matrix

/-!
The real vector space `𝕊^n` of symmetric `n × n` matrices is the submodule of matrices
self-adjoint for the identity bilinear form. Membership is equivalent to `Matrix.IsSymm X`,
or to the transpose equation `Xᵀ = X`.
-/

scoped[RealSymmetricMatrixSpace] notation:arg "𝕊^" n:arg =>
  selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)
open scoped RealSymmetricMatrixSpace

section

variable (n : ℕ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_4_1.lean
Definition 5.4.4.1: the vector space `𝕊^n` of real symmetric matrices is the submodule
of real square matrices self-adjoint for the identity bilinear form. -/
#check (_root_.selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :
  Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

#check (_root_.selfAdjointMatricesSubmodule_one_eq_symmetricMatrices :
  ∀ n : ℕ, selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) = symmetricMatrices n)

end

section

variable {n : ℕ}

namespace RealSymmetricMatrixSpace

/-- Membership in `𝕊^n` is exactly the equation `Xᵀ = X`. -/
theorem mem_iff_transpose_eq
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ 𝕊^n ↔ Xᵀ = X := by
  simpa [Matrix.IsSymm] using
    (mem_iff_isSymm :
      X ∈ 𝕊^n ↔ X.IsSymm)

/-- A point of `𝕊^n` is symmetric as an ambient real matrix. -/
theorem isSymm (X : 𝕊^n) :
    (X : Matrix (Fin n) (Fin n) ℝ).IsSymm :=
  mem_iff_isSymm.mp X.2

end RealSymmetricMatrixSpace

end

/-- The identity matrix is a canonical element of `𝕊^n`. -/
instance RealSymmetricMatrixSpace.instOne {n : ℕ} : One (𝕊^n) where
  one := ⟨1, by
    rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
    exact Matrix.isSymm_one⟩

/-- The numeral `1` on `𝕊^n` is the identity matrix. -/
instance RealSymmetricMatrixSpace.instOfNatOne {n : ℕ} : OfNat (𝕊^n) 1 where
  ofNat := One.one

noncomputable section

namespace RealSymmetricMatrixSpace

/-- Coercing the numeral `1` in `𝕊^n` to a real matrix gives the identity matrix. -/
@[simp] theorem coe_one
    {n : ℕ} :
    ((1 : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  rfl

/-- A real symmetric matrix in `𝕊^n` is Hermitian. -/
theorem isHermitian
    {n : ℕ} (X : 𝕊^n) :
    ((X : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
  (isSymm X).isHermitian_of_real

/-- The intrinsic eigenvalue list of a real symmetric matrix in `𝕊^n`. -/
abbrev eigenvalues
    {n : ℕ} (X : 𝕊^n) :
    Fin n → ℝ :=
  (isHermitian X).eigenvalues

/-- The determinant of a real symmetric matrix is the product of its intrinsic eigenvalues. -/
theorem det_eq_prod_eigenvalues
    {n : ℕ} (X : 𝕊^n) :
    ((X : Matrix (Fin n) (Fin n) ℝ)).det =
      ∏ i : Fin n, eigenvalues X i := by
  simpa using (isHermitian X).det_eq_prod_eigenvalues

end RealSymmetricMatrixSpace

end
