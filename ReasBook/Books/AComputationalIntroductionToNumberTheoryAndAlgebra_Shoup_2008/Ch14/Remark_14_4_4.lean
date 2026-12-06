/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.RowIndependence

/-!
# Injectivity of λ_A and linear independence of the rows (Remark 14.4.4)

Shoup, §14.2 "Matrices and linear maps": for a ring `R`, positive integers `m`, `n` and an
`m × n` matrix `A` over `R`, the linear map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA` is injective if
and only if the family of rows `{Row_i(A)}_{i=1}^m` is linearly independent.

Here `λ_A` is the canonical mathlib linear map `Matrix.vecMulLinear A`, and the row family
`{Row_i(A)}` is `Matrix.row A : m → (n → R)`. The reusable criterion lives in
`ReasLib/LinearAlgebra/Matrix/RowIndependence.lean`; the entries below are the source-facing
bridge, together with a kernel-form companion and canonical-reuse checks.
-/

public section

open Matrix

universe u

/- Remark 14.4.4. The linear map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA` corresponding to a matrix
`A` is injective if and only if the family of rows `{Row_i(A)}_{i=1}^m` of `A` is linearly
independent over `R`. -/
#check (Matrix.vecMulLinear_injective_iff : ∀ {m n : Type u} {R : Type u} [CommSemiring R]
  [Fintype m] (A : Matrix m n R),
  Function.Injective (Matrix.vecMulLinear A) ↔ LinearIndependent R A.row)

/- Remark 14.4.4 (2). Companion: injectivity of `λ_A` is equivalently the vanishing of its
kernel, `LinearMap.ker (Matrix.vecMulLinear A) = ⊥`. -/
#check (Matrix.vecMulLinear_injective_iff_ker_eq_bot : ∀ {m n : Type u} {R : Type u}
  [CommRing R] [Fintype m] (A : Matrix m n R),
  Function.Injective (Matrix.vecMulLinear A) ↔ LinearMap.ker (Matrix.vecMulLinear A) = ⊥)

-- Canonical reuse: the criterion is mathlib's `Matrix.vecMul_injective_iff`, stated for the raw
-- function `Matrix.vecMul`.
#check (Matrix.vecMul_injective_iff : ∀ {m n : Type u} {R : Type u} [CommSemiring R]
  [Fintype m] {M : Matrix m n R},
  Function.Injective M.vecMul ↔ LinearIndependent R M.row)

end
