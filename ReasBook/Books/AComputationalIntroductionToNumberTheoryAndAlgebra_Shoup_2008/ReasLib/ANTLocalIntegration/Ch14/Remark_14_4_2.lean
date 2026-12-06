/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# Row combinations via the linear map of a matrix (Remark 14.4.2)

Shoup, §14.2 "Matrices and linear maps": for a ring `R`, an `m × n` matrix `A` over `R` and a
row vector `v = (c₁,…,cₘ) ∈ R^{1×m}`, the linear map `λ_A` corresponding to `A` (Definition
14.4.1) satisfies `λ_A(v) = vA = ∑ᵢ cᵢ · Rowᵢ(A)`: the product `vA` is the linear combination of
the rows of `A` whose coefficients are the entries of `v`.

Row vectors `R^{1×m}` are represented by the function space `m → R` (as in Definition 14.4.1),
so `cᵢ` is `v i` and `Rowᵢ(A)` is `Matrix.row A i`. The mathlib owner of the underlying sum is
`Matrix.vecMul_eq_sum`; the entries below are thin source-facing laws at the project owner
`Matrix.vecMulLinearMap`.
-/

public section

open Matrix

universe u

namespace Matrix

variable {m n : Type u} {R : Type u} [CommSemiring R]

/-- Remark 14.4.2. If `v = (c₁,…,cₘ) ∈ R^{1×m}` is a row vector, then the linear map `λ_A`
corresponding to an `m × n` matrix `A` satisfies
`λ_A(v) = vA = ∑ᵢ cᵢ · Rowᵢ(A)`, i.e. `vA` is the linear combination of the rows `A.row i` of
`A` with coefficients the entries `v i` of `v`. -/
theorem vecMulLinearMap_eq_sumRows [Fintype m] (A : Matrix m n R) (v : m → R) :
    vecMulLinearMap A v = ∑ i, v i • A.row i :=
  sorry

/-- Companion coordinate form of Remark 14.4.2: the `j`-th entry of `λ_A(v) = vA` is the sum
`∑ᵢ v i * A i j` of the entries of the rows of `A` weighted by the coefficients `v i`. -/
theorem vecMulLinearMap_eq_sumRows_apply [Fintype m]
    (A : Matrix m n R) (v : m → R) (j : n) :
    vecMulLinearMap A v j = ∑ i, v i * A i j :=
  sorry

end Matrix

end

-- Canonical reuse: the sum law underlying Remark 14.4.2 is mathlib's `Matrix.vecMul_eq_sum`,
-- phrased through the project owner `Matrix.vecMulLinearMap` of Definition 14.4.1.
#check @Matrix.vecMul_eq_sum
#check @Matrix.vecMulLinearMap_apply
#check @Matrix.row
#check @Matrix.vecMulLinearMap
