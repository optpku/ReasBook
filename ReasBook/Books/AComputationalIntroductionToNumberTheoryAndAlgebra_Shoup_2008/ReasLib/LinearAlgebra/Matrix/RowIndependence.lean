/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Injectivity of `v ↦ vA` and linear independence of the rows

For a commutative semiring `R`, a finite index type `m` and an index type `n`, the `R`-linear map
`Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R`, `v ↦ v ᵥ* A` is injective if and only if the
family of rows `Matrix.row A : m → (n → R)` of `A` is linearly independent over `R`.

The criterion is stated through the linear-map object `Matrix.vecMulLinear A` itself, together
with the equivalent kernel form over a commutative ring `LinearMap.ker (Matrix.vecMulLinear A) = ⊥`.
-/

public section

namespace Matrix

universe u

variable {m n : Type u} {R : Type u} [CommSemiring R] [Fintype m]

/-- The linear map `Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R` sending a row vector `v` to the
product `v ᵥ* A` is injective if and only if the family of rows of `A` is linearly independent
over `R`. -/
theorem vecMulLinear_injective_iff (A : Matrix m n R) :
    Function.Injective (vecMulLinear A) ↔ LinearIndependent R A.row :=
  sorry

/-- The linear map `Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R` is injective if and only if its
kernel is trivial, `LinearMap.ker (Matrix.vecMulLinear A) = ⊥`. -/
theorem vecMulLinear_injective_iff_ker_eq_bot {S : Type u} [CommRing S] (A : Matrix m n S) :
    Function.Injective (vecMulLinear A) ↔ LinearMap.ker (vecMulLinear A) = ⊥ :=
  sorry

end Matrix

end
