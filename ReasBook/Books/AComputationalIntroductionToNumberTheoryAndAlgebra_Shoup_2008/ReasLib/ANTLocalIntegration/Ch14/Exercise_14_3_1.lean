/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# Exercise 14.3.1 (Shoup, §14.3)

Let `R` be a ring and `A : Matrix m n R` an `m × n` matrix. If `vA = 0` for every row vector
`v : m → R`, then `A = 0`. Row vectors are the function space `m → R`, the product `vA` is the
scoped mathlib notation `v ᵥ* A` (i.e. `Matrix.vecMul v A`), and the zero row vector
`0_R^{1×n}` is the zero function.

The general injectivity facts are owned by mathlib (`Matrix.ext_iff_vecMul`,
`Matrix.vecMul_injective`); the declarations below are the source-faithful ring-hypothesis
specialization and its reading through the linear map `λ_A`.
-/

public section

open Matrix

universe u

namespace Matrix

variable {m n : Type u} {R : Type u}

/-- Exercise 14.3.1 (1): for a ring `R` and an `m × n` matrix `A`, if every row vector `v`
satisfies `v ᵥ* A = 0`, then `A = 0`. -/
theorem vecMul_eq_zero_imp_eq_zero [Ring R] [Fintype m] (A : Matrix m n R)
    (h : ∀ v : m → R, v ᵥ* A = 0) : A = 0 :=
  sorry

/-- Exercise 14.3.1 (2): the linear-map form `λ_A` of Exercise 14.3.1 (1), stating that if
`λ_A = Matrix.vecMulLinear A` vanishes on every row vector, i.e.
`∀ v : m → R, Matrix.vecMulLinear A v = 0`, then `A = 0`, over a general ring `R`. -/
theorem vecMulLinearMap_eq_zero_imp_eq_zero [Ring R] [Fintype m] (A : Matrix m n R)
    (h : ∀ v : m → R, Matrix.vecMulLinear A v = 0) : A = 0 :=
  sorry

/-- Companion value rule for Exercise 14.3.1 (2): mathlib's ring-level linear map
`Matrix.vecMulLinear A` evaluated at a row vector `v` is the product `v ᵥ* A`. -/
theorem vecMulLinear_apply_eq_vecMul [Ring R] [Fintype m] (A : Matrix m n R) (v : m → R) :
    Matrix.vecMulLinear A v = v ᵥ* A :=
  rfl

end Matrix

end

-- Canonical reuse: the general injectivity of `v ↦ vA` and the linear map `λ_A`.
#check @Matrix.ext_iff_vecMul
#check @Matrix.vecMul_injective
#check @Matrix.vecMulLinearMap
#check @Matrix.vecMulLinearMap_apply
#check @Matrix.zero_vecMul (Fin 1) (Fin 1) (ZMod 2)
