/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# Remark 14.4.1: the map `v ↦ vA` is `R`-linear

Shoup, §14.2 "Matrices and linear maps": for positive integers `m`, `n` and an `m × n` matrix
`A` over `R`, the map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, sending a row vector to its right
product with `A`, is an `R`-linear map; this follows from additivity and scalar compatibility of
the matrix product (Theorem 14.2, parts (ii) and (iv)).

Row vectors `R^{1×m}` and `R^{1×n}` are represented by the function spaces `m → R` and `n → R`,
positive integers by finite index types with `[Fintype m]`, and the matrix `A` by
`Matrix m n R`. The source's `vA` is `v ᵥ* A`. The linearity assertion is exactly the type of the
canonical owner `Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R` (also named
`Matrix.vecMulLinearMap` in Definition 14.4.1).
-/

/-
Remark 14.4.1. For positive integers `m`, `n` and an `m × n` matrix `A` over a ring `R`, the map
`λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, sending a row vector to its product `v ᵥ* A` with `A` on the
right, is `R`-linear. This is immediate from additivity and scalar compatibility of `vecMul`
(Shoup Theorem 14.2, parts (ii) and (iv)).

The linearity assertion is exactly the type of the canonical mathlib owner
`Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R` (project name `Matrix.vecMulLinearMap A` from
Definition 14.4.1), with value rule `Matrix.vecMulLinear_apply` expressing the source formula
`v ↦ vA`. No new owner is introduced.
-/
#check @Matrix.vecMulLinear
#check @Matrix.vecMulLinear_apply
#check @Matrix.vecMulLinearMap
#check @Matrix.vecMulLinearMap_apply
